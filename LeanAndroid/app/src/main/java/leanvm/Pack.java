package leanvm;

import java.io.*;
import java.nio.*;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.*;

/**
 * IR 묶음 파일 (Lean 설치 없이 동작하기 위한 자체 형식).
 * 구성: 문자열표, 함수(IR.Decl) 목록 + 색인, 초기화 순서, export 대응표.
 * 함수 본문은 처음 호출될 때만 디코딩한다 (메모리 절약).
 */
public final class Pack {
    static final int MAGIC = 0x4C564D31; // "LVM1"

    // ======================== 쓰기 ========================
    static final class W {
        final ByteArrayOutputStream bo = new ByteArrayOutputStream();
        final HashMap<String, Integer> strs = new LinkedHashMap<>();
        void u(long v) { while ((v & ~0x7FL) != 0) { bo.write((int) ((v & 0x7F) | 0x80)); v >>>= 7; } bo.write((int) v); }
        void s(String x) { Integer i = strs.get(x); if (i == null) { i = strs.size(); strs.put(x, i); } u(i); }
        void b(boolean x) { bo.write(x ? 1 : 0); }
        void arg(int y) { u(y + 1); }
        void args(int[] ys) { u(ys.length); for (int y : ys) arg(y); }
        void ci(IR.CtorInfo i) { s(i.name); u(i.cidx); u(i.size); u(i.usize); u(i.ssize); }
        void param(IR.Param p) { u(p.x); b(p.borrow); u(p.ty); }
        void lit(Object v) {
            if (v instanceof Long l) { bo.write(0); u(l); }
            else if (v instanceof Obj.Big g) { bo.write(1); byte[] m = g.v.toByteArray(); u(m.length); bo.write(m, 0, m.length); }
            else { bo.write(2); byte[] m = ((Obj.Str) v).toString().getBytes(java.nio.charset.StandardCharsets.UTF_8); u(m.length); bo.write(m, 0, m.length); }
        }
        void expr(IR.Expr e) {
            if (e instanceof IR.ECtor c) { bo.write(0); ci(c.i); args(c.ys); }
            else if (e instanceof IR.EReset r) { bo.write(1); u(r.n); u(r.x); }
            else if (e instanceof IR.EReuse r) { bo.write(2); u(r.x); ci(r.i); b(r.upd); args(r.ys); }
            else if (e instanceof IR.EProj p) { bo.write(3); u(p.i); u(p.x); }
            else if (e instanceof IR.EUProj p) { bo.write(4); u(p.i); u(p.x); }
            else if (e instanceof IR.ESProj p) { bo.write(5); u(p.n); u(p.off); u(p.x); }
            else if (e instanceof IR.EFap f) { bo.write(6); s(f.c); args(f.ys); }
            else if (e instanceof IR.EPap f) { bo.write(7); s(f.c); args(f.ys); }
            else if (e instanceof IR.EAp f) { bo.write(8); u(f.x); args(f.ys); }
            else if (e instanceof IR.EBox b) { bo.write(9); u(b.ty); u(b.x); }
            else if (e instanceof IR.EUnbox b) { bo.write(10); u(b.x); }
            else if (e instanceof IR.ELit l) { bo.write(11); lit(l.v); }
            else if (e instanceof IR.EIsShared s) { bo.write(12); u(s.x); }
        }
        void body(IR.Body b) {
            while (true) {
                if (b instanceof IR.VDecl v) { bo.write(0); u(v.x); u(v.ty); expr(v.e); b = v.b; }
                else if (b instanceof IR.JDecl j) { bo.write(1); u(j.j); u(j.xs.length); for (IR.Param p : j.xs) param(p); body(j.v); b = j.b; }
                else if (b instanceof IR.Set s) { bo.write(2); u(s.x); u(s.i); arg(s.y); b = s.b; }
                else if (b instanceof IR.SetTag s) { bo.write(3); u(s.x); u(s.cidx); b = s.b; }
                else if (b instanceof IR.USet s) { bo.write(4); u(s.x); u(s.i); u(s.y); b = s.b; }
                else if (b instanceof IR.SSet s) { bo.write(5); u(s.x); u(s.i); u(s.off); u(s.y); u(s.ty); b = s.b; }
                else if (b instanceof IR.Inc s) { bo.write(6); u(s.x); u(s.n); b(s.c); b(s.persistent); b = s.b; }
                else if (b instanceof IR.Dec s) { bo.write(7); u(s.x); u(s.n); b(s.c); b(s.persistent); b = s.b; }
                else if (b instanceof IR.Del s) { bo.write(8); u(s.x); b = s.b; }
                else if (b instanceof IR.Case c) { bo.write(10); s(c.tid); u(c.x); u(c.xty); u(c.alts.length); for (IR.Alt a : c.alts) { if (a.info == null) bo.write(0); else { bo.write(1); ci(a.info); } body(a.b); } return; }
                else if (b instanceof IR.Ret r) { bo.write(11); arg(r.x); return; }
                else if (b instanceof IR.Jmp j) { bo.write(12); u(j.j); args(j.ys); return; }
                else { bo.write(13); return; }
            }
        }
        void decl(IR.Decl d) {
            u(d.params.length); for (IR.Param p : d.params) param(p); u(d.type);
            if (d.body == null) { bo.write(0); s(d.externC == null ? "" : d.externC); s(d.externKind == null ? "" : d.externKind); }
            else { bo.write(1); body(d.body); }
        }
    }

    /** Lean 설치에서 묶음 생성: 모든 IR + 초기화 목록(소스 순서) + export 표 */
    public static void build(Path lib, Path out, String... mods) throws Exception {
        Loader L = new Loader();
        L.searchPath.add(lib);
        for (String m : mods) L.load(m);
        L.loadIR();
        // 초기화 목록
        ArrayList<String[]> inits = new ArrayList<>();
        for (var e : L.modules.entrySet()) {
            for (String ext : new String[]{"Lean.regularInitAttr", "Lean.builtinInitAttr"}) {
                Obj.Arr es = Loader.extEntries(e.getValue(), ext);
                if (es == null) continue;
                List<String[]> mine = new ArrayList<>();
                for (int i = 0; i < es.size; i++) {
                    Obj.Ctor p = (Obj.Ctor) es.get(i);
                    String decl = Dump.name(p.get(0)), fn = Dump.name(p.get(1));
                    mine.add(new String[]{decl, fn.isEmpty() ? null : fn, e.getKey()});
                }
                Boot.sortBySource(e.getValue(), mine);
                inits.addAll(mine);
            }
        }
        HashMap<String, String> exp = new LinkedHashMap<>();
        for (Olean f : L.modules.values()) {
            Obj.Arr es = Loader.extEntries(f, "Lean.exportAttr");
            if (es == null) continue;
            for (int i = 0; i < es.size; i++) { Obj.Ctor p = (Obj.Ctor) es.get(i); exp.put(Dump.name(p.get(1)), Dump.name(p.get(0))); }
        }
        // 본문
        W w = new W();
        ArrayList<String> names = new ArrayList<>(L.irDecls.keySet());
        Collections.sort(names);
        long[] offs = new long[names.size()];
        for (int i = 0; i < names.size(); i++) { offs[i] = w.bo.size(); w.decl(L.irDecls.get(names.get(i))); }
        byte[] bodies = w.bo.toByteArray();
        // 머리: 문자열표, 이름-오프셋, init, export
        W h = new W();
        h.u(names.size());
        for (int i = 0; i < names.size(); i++) { h.s(names.get(i)); h.u(offs[i]); }
        h.u(inits.size());
        for (String[] t : inits) { h.s(t[0]); h.s(t[1] == null ? "" : t[1]); h.s(t[2]); }
        h.u(exp.size());
        for (var e : exp.entrySet()) { h.s(e.getKey()); h.s(e.getValue()); }
        byte[] head = h.bo.toByteArray();
        // 문자열표는 두 W 의 것을 합쳐야 하므로: 머리 W 에 본문 문자열을 먼저 넣는 대신 공용 표 사용
        try (DataOutputStream o = new DataOutputStream(new BufferedOutputStream(Files.newOutputStream(out)))) {
            o.writeInt(MAGIC);
            // 본문 문자열표
            writeStrs(o, w.strs.keySet());
            writeStrs(o, h.strs.keySet());
            o.writeInt(head.length); o.write(head);
            o.writeInt(bodies.length); o.write(bodies);
        }
        System.out.println("함수 " + names.size() + ", 초기화 " + inits.size() + ", export " + exp.size() + ", 크기 " + Files.size(out) / 1048576 + "MB");
    }
    static void writeStrs(DataOutputStream o, Collection<String> ss) throws IOException {
        o.writeInt(ss.size());
        for (String s : ss) { byte[] b = s.getBytes(java.nio.charset.StandardCharsets.UTF_8); o.writeInt(b.length); o.write(b); }
    }

    // ======================== 읽기 ========================
    public final String[] bstr;  // 본문 문자열표
    public final HashMap<String, Integer> offsets = new HashMap<>();
    public final List<String[]> inits = new ArrayList<>();
    public final HashMap<String, String> exports = new HashMap<>();
    final ByteBuffer bodies;

    public Pack(Path p) throws IOException {
        ByteBuffer all;
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.READ)) { all = ch.map(FileChannel.MapMode.READ_ONLY, 0, ch.size()); }
        all.order(ByteOrder.BIG_ENDIAN);
        if (all.getInt() != MAGIC) throw new IOException("leanvm 묶음 파일이 아닙니다: " + p);
        bstr = readStrs(all);
        String[] hstr = readStrs(all);
        int hl = all.getInt();
        ByteBuffer head = all.slice(); head.limit(hl);
        all.position(all.position() + hl);
        int bl = all.getInt();
        bodies = all.slice(); bodies.limit(bl);
        R r = new R(head, hstr);
        int n = (int) r.u();
        for (int i = 0; i < n; i++) { String nm = r.s(); offsets.put(nm, (int) r.u()); }
        n = (int) r.u();
        for (int i = 0; i < n; i++) { String d = r.s(), f = r.s(), m = r.s(); inits.add(new String[]{d, f.isEmpty() ? null : f, m}); }
        n = (int) r.u();
        for (int i = 0; i < n; i++) exports.put(r.s(), r.s());
    }
    static String[] readStrs(ByteBuffer b) {
        int n = b.getInt(); String[] r = new String[n];
        for (int i = 0; i < n; i++) { int l = b.getInt(); byte[] x = new byte[l]; b.get(x); r[i] = new String(x, java.nio.charset.StandardCharsets.UTF_8); }
        return r;
    }

    public IR.Decl load(String name) {
        Integer off = offsets.get(name);
        if (off == null) return null;
        ByteBuffer b = bodies.duplicate();
        b.position(off);
        R r = new R(b, bstr);
        IR.Decl d = new IR.Decl();
        d.name = name;
        d.params = new IR.Param[(int) r.u()];
        for (int i = 0; i < d.params.length; i++) d.params[i] = r.param();
        d.type = (int) r.u();
        if (r.b.get() == 0) { String c = r.s(), k = r.s(); d.externC = c.isEmpty() ? null : c; d.externKind = k.isEmpty() ? null : k; }
        else d.body = r.body();
        return d;
    }

    static final class R {
        final ByteBuffer b; final String[] strs;
        R(ByteBuffer b, String[] s) { this.b = b; strs = s; }
        long u() { long v = 0; int sh = 0; while (true) { int x = b.get() & 0xff; v |= (long) (x & 0x7f) << sh; if ((x & 0x80) == 0) return v; sh += 7; } }
        String s() { return strs[(int) u()]; }
        boolean bo() { return b.get() != 0; }
        int arg() { return (int) u() - 1; }
        int[] args() { int[] r = new int[(int) u()]; for (int i = 0; i < r.length; i++) r[i] = arg(); return r; }
        IR.CtorInfo ci() { IR.CtorInfo i = new IR.CtorInfo(); i.name = s(); i.cidx = (int) u(); i.size = (int) u(); i.usize = (int) u(); i.ssize = (int) u(); return i; }
        IR.Param param() { IR.Param p = new IR.Param(); p.x = (int) u(); p.borrow = bo(); p.ty = (int) u(); return p; }
        Object lit() {
            int k = b.get();
            if (k == 0) return Obj.box(u());
            int n = (int) u(); byte[] m = new byte[n]; b.get(m);
            if (k == 1) return new Obj.Big(new java.math.BigInteger(m));
            Obj.Str s = Obj.Str.of(new String(m, java.nio.charset.StandardCharsets.UTF_8)); s.rc = 0; return s;
        }
        IR.Expr expr() {
            int k = b.get();
            switch (k) {
                case 0: { IR.ECtor e = new IR.ECtor(); e.i = ci(); e.ys = args(); return e; }
                case 1: { IR.EReset e = new IR.EReset(); e.n = (int) u(); e.x = (int) u(); return e; }
                case 2: { IR.EReuse e = new IR.EReuse(); e.x = (int) u(); e.i = ci(); e.upd = bo(); e.ys = args(); return e; }
                case 3: { IR.EProj e = new IR.EProj(); e.i = (int) u(); e.x = (int) u(); return e; }
                case 4: { IR.EUProj e = new IR.EUProj(); e.i = (int) u(); e.x = (int) u(); return e; }
                case 5: { IR.ESProj e = new IR.ESProj(); e.n = (int) u(); e.off = (int) u(); e.x = (int) u(); return e; }
                case 6: { IR.EFap e = new IR.EFap(); e.c = s(); e.ys = args(); return e; }
                case 7: { IR.EPap e = new IR.EPap(); e.c = s(); e.ys = args(); return e; }
                case 8: { IR.EAp e = new IR.EAp(); e.x = (int) u(); e.ys = args(); return e; }
                case 9: { IR.EBox e = new IR.EBox(); e.ty = (int) u(); e.x = (int) u(); return e; }
                case 10: { IR.EUnbox e = new IR.EUnbox(); e.x = (int) u(); return e; }
                case 11: { IR.ELit e = new IR.ELit(); e.v = lit(); return e; }
                case 12: { IR.EIsShared e = new IR.EIsShared(); e.x = (int) u(); return e; }
            }
            throw new IllegalStateException("묶음 손상: expr " + k);
        }
        IR.Body body() {
            IR.Body first = null; IR.Body prev = null;
            while (true) {
                int k = b.get();
                IR.Body cur; boolean end = false;
                switch (k) {
                    case 0: { IR.VDecl v = new IR.VDecl(); v.x = (int) u(); v.ty = (int) u(); v.e = expr(); cur = v; break; }
                    case 1: { IR.JDecl j = new IR.JDecl(); j.j = (int) u(); j.xs = new IR.Param[(int) u()]; for (int i = 0; i < j.xs.length; i++) j.xs[i] = param(); j.v = body(); cur = j; break; }
                    case 2: { IR.Set s = new IR.Set(); s.x = (int) u(); s.i = (int) u(); s.y = arg(); cur = s; break; }
                    case 3: { IR.SetTag s = new IR.SetTag(); s.x = (int) u(); s.cidx = (int) u(); cur = s; break; }
                    case 4: { IR.USet s = new IR.USet(); s.x = (int) u(); s.i = (int) u(); s.y = (int) u(); cur = s; break; }
                    case 5: { IR.SSet s = new IR.SSet(); s.x = (int) u(); s.i = (int) u(); s.off = (int) u(); s.y = (int) u(); s.ty = (int) u(); cur = s; break; }
                    case 6: { IR.Inc s = new IR.Inc(); s.x = (int) u(); s.n = (int) u(); s.c = bo(); s.persistent = bo(); cur = s; break; }
                    case 7: { IR.Dec s = new IR.Dec(); s.x = (int) u(); s.n = (int) u(); s.c = bo(); s.persistent = bo(); cur = s; break; }
                    case 8: { IR.Del s = new IR.Del(); s.x = (int) u(); cur = s; break; }
                    case 10: {
                        IR.Case c = new IR.Case(); c.tid = s(); c.x = (int) u(); c.xty = (int) u(); c.alts = new IR.Alt[(int) u()];
                        for (int i = 0; i < c.alts.length; i++) { IR.Alt a = new IR.Alt(); if (b.get() == 1) a.info = ci(); a.b = body(); c.alts[i] = a; }
                        cur = c; end = true; break;
                    }
                    case 11: { IR.Ret r = new IR.Ret(); r.x = arg(); cur = r; end = true; break; }
                    case 12: { IR.Jmp j = new IR.Jmp(); j.j = (int) u(); j.ys = args(); cur = j; end = true; break; }
                    default: cur = new IR.Unreachable(); end = true;
                }
                if (first == null) first = cur; else link(prev, cur);
                prev = cur;
                if (end) return first;
            }
        }
        static void link(IR.Body p, IR.Body c) {
            if (p instanceof IR.VDecl v) v.b = c; else if (p instanceof IR.JDecl j) j.b = c; else if (p instanceof IR.Set s) s.b = c;
            else if (p instanceof IR.SetTag s) s.b = c; else if (p instanceof IR.USet s) s.b = c; else if (p instanceof IR.SSet s) s.b = c;
            else if (p instanceof IR.Inc s) s.b = c; else if (p instanceof IR.Dec s) s.b = c; else if (p instanceof IR.Del s) s.b = c;
        }
    }

    public static void main(String[] a) throws Exception {
        VM.runBig(() -> { try { build(Paths.get(a[0]), Paths.get(a[1]), Arrays.copyOfRange(a, 2, a.length)); } catch (Exception e) { throw new RuntimeException(e); } });
    }
}
