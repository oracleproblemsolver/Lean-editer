package leanvm;

import java.util.*;

/** Lean.IR 자료구조 (Lean 4.15) 와 olean 객체로부터의 디코더 */
public final class IR {
    // IRType: 0 float,1 u8,2 u16,3 u32,4 u64,5 usize,6 irrelevant,7 object,8 tobject,9 struct,10 union
    public static final int FLOAT = 0, U8 = 1, U16 = 2, U32 = 3, U64 = 4, USIZE = 5, IRR = 6, OBJ = 7, TOBJ = 8, STRUCT = 9, UNION = 10;
    public static boolean isObjType(int t) { return t == OBJ || t == TOBJ || t == IRR || t >= STRUCT; }

    public static final class CtorInfo {
        public String name; public int cidx, size, usize, ssize;
        public String toString() { return "ctor_" + cidx + (usize > 0 ? "." + usize : "") + (ssize > 0 ? "." + ssize : "") + "[" + name + "]"; }
    }
    public static final class Param { public int x; public boolean borrow; public int ty; }

    /** Arg: -1 = irrelevant, 그 외 변수 번호 */
    public static abstract class Expr { public int k; }
    public static final class ECtor extends Expr { { k = 0; } public CtorInfo i; public int[] ys; }
    public static final class EReset extends Expr { { k = 1; } public int n, x; }
    public static final class EReuse extends Expr { { k = 2; } public int x; public CtorInfo i; public boolean upd; public int[] ys; }
    public static final class EProj extends Expr { { k = 3; } public int i, x; }
    public static final class EUProj extends Expr { { k = 4; } public int i, x; }
    public static final class ESProj extends Expr { { k = 5; } public int n, off, x; }
    public static final class EFap extends Expr { { k = 6; } public String c; public int[] ys; public Object target; }
    public static final class EPap extends Expr { { k = 7; } public String c; public int[] ys; public Object target; }
    public static final class EAp extends Expr { { k = 8; } public int x; public int[] ys; }
    public static final class EBox extends Expr { { k = 9; } public int ty, x; }
    public static final class EUnbox extends Expr { { k = 10; } public int x; }
    public static final class ELit extends Expr { { k = 11; } public Object v; } // Long/Obj.Big(숫자) 또는 Obj.Str
    public static final class EIsShared extends Expr { { k = 12; } public int x; }

    public static abstract class Body { public int k; }
    public static final class VDecl extends Body { { k = 0; } public int x, ty; public Expr e; public Body b; }
    public static final class JDecl extends Body { { k = 1; } public int j; public Param[] xs; public Body v, b; }
    public static final class Set extends Body { { k = 2; } public int x, i, y; public Body b; }
    public static final class SetTag extends Body { { k = 3; } public int x, cidx; public Body b; }
    public static final class USet extends Body { { k = 4; } public int x, i, y; public Body b; }
    public static final class SSet extends Body { { k = 5; } public int x, i, off, y, ty; public Body b; }
    public static final class Inc extends Body { { k = 6; } public int x, n; public boolean c, persistent; public Body b; }
    public static final class Dec extends Body { { k = 7; } public int x, n; public boolean c, persistent; public Body b; }
    public static final class Del extends Body { { k = 8; } public int x; public Body b; }
    public static final class Case extends Body { { k = 10; } public String tid; public int x, xty; public Alt[] alts; }
    public static final class Ret extends Body { { k = 11; } public int x; }
    public static final class Jmp extends Body { { k = 12; } public int j; public int[] ys; }
    public static final class Unreachable extends Body { { k = 13; }}
    public static final class Alt { public CtorInfo info; /* null = default */ public Body b; }

    public static final class Decl {
        public String name; public Param[] params; public int type; public Body body; // body == null → extern
        public String externC;  // extern 일 때 C 함수 이름 (standard/adhoc)
        public String externKind;
        public int maxVar, maxJ;
        // 실행 시 한 번만 해석해 두는 값들
        public Prims.Fn nat; public Object constVal; public boolean extResolved; public Prims.Fn extFn; public int[] extIdx; public Decl extImpl;
        public String toString() { return name + "/" + params.length + (body == null ? " extern " + externC : ""); }
    }

    // ---------------- 디코더 ----------------
    static int nat(Object o) { return (int) (long) (Long) o; }
    static boolean bool(Obj.Ctor c, int off) { return c.sc != null && c.sc[off] != 0; }

    static int irType(Object o) { return o instanceof Long l ? (int) (long) l : ((Obj.Ctor) o).tag + 9 - 9 + (((Obj.Ctor) o).tag == 9 ? 0 : 0) ; }

    static CtorInfo ctorInfo(Object o) {
        Obj.Ctor c = (Obj.Ctor) o;
        CtorInfo i = new CtorInfo();
        i.name = Dump.name(c.get(0)); i.cidx = nat(c.get(1)); i.size = nat(c.get(2)); i.usize = nat(c.get(3)); i.ssize = nat(c.get(4));
        return i;
    }
    static int arg(Object o) { return o instanceof Long ? -1 : nat(((Obj.Ctor) o).get(0)); }
    static int[] args(Object o) { Obj.Arr a = (Obj.Arr) o; int[] r = new int[a.size]; for (int i = 0; i < a.size; i++) r[i] = arg(a.get(i)); return r; }
    static Param[] params(Object o) {
        Obj.Arr a = (Obj.Arr) o; Param[] r = new Param[a.size];
        for (int i = 0; i < a.size; i++) { Obj.Ctor c = (Obj.Ctor) a.get(i); Param p = new Param(); p.x = nat(c.get(0)); p.ty = type(c.get(1)); p.borrow = bool(c, 0); r[i] = p; }
        return r;
    }
    static int type(Object o) { if (o instanceof Long l) return (int) (long) l; return ((Obj.Ctor) o).tag == 0 ? STRUCT : UNION; }

    static Expr expr(Object o) {
        Obj.Ctor c = (Obj.Ctor) o;
        switch (c.tag) {
            case 0: { ECtor e = new ECtor(); e.i = ctorInfo(c.get(0)); e.ys = args(c.get(1)); return e; }
            case 1: { EReset e = new EReset(); e.n = nat(c.get(0)); e.x = nat(c.get(1)); return e; }
            case 2: { EReuse e = new EReuse(); e.x = nat(c.get(0)); e.i = ctorInfo(c.get(1)); e.ys = args(c.get(2)); e.upd = bool(c, 0); return e; }
            case 3: { EProj e = new EProj(); e.i = nat(c.get(0)); e.x = nat(c.get(1)); return e; }
            case 4: { EUProj e = new EUProj(); e.i = nat(c.get(0)); e.x = nat(c.get(1)); return e; }
            case 5: { ESProj e = new ESProj(); e.n = nat(c.get(0)); e.off = nat(c.get(1)); e.x = nat(c.get(2)); return e; }
            case 6: { EFap e = new EFap(); e.c = Dump.name(c.get(0)); e.ys = args(c.get(1)); return e; }
            case 7: { EPap e = new EPap(); e.c = Dump.name(c.get(0)); e.ys = args(c.get(1)); return e; }
            case 8: { EAp e = new EAp(); e.x = nat(c.get(0)); e.ys = args(c.get(1)); return e; }
            case 9: { EBox e = new EBox(); e.ty = type(c.get(0)); e.x = nat(c.get(1)); return e; }
            case 10: { EUnbox e = new EUnbox(); e.x = nat(c.get(0)); return e; }
            case 11: { ELit e = new ELit(); Obj.Ctor l = (Obj.Ctor) c.get(0); e.v = l.get(0); return e; }
            case 12: { EIsShared e = new EIsShared(); e.x = nat(c.get(0)); return e; }
        }
        throw new IllegalStateException("알 수 없는 IR Expr tag " + c.tag);
    }

    static Body body(Object o) {
        if (o instanceof Long l) { if (l == 13) return new Unreachable(); throw new IllegalStateException("FnBody scalar " + l); }
        Obj.Ctor c = (Obj.Ctor) o;
        switch (c.tag) {
            case 0: { VDecl b = new VDecl(); b.x = nat(c.get(0)); b.ty = type(c.get(1)); b.e = expr(c.get(2)); b.b = body(c.get(3)); return b; }
            case 1: { JDecl b = new JDecl(); b.j = nat(c.get(0)); b.xs = params(c.get(1)); b.v = body(c.get(2)); b.b = body(c.get(3)); return b; }
            case 2: { Set b = new Set(); b.x = nat(c.get(0)); b.i = nat(c.get(1)); b.y = arg(c.get(2)); b.b = body(c.get(3)); return b; }
            case 3: { SetTag b = new SetTag(); b.x = nat(c.get(0)); b.cidx = nat(c.get(1)); b.b = body(c.get(2)); return b; }
            case 4: { USet b = new USet(); b.x = nat(c.get(0)); b.i = nat(c.get(1)); b.y = nat(c.get(2)); b.b = body(c.get(3)); return b; }
            case 5: { SSet b = new SSet(); b.x = nat(c.get(0)); b.i = nat(c.get(1)); b.off = nat(c.get(2)); b.y = nat(c.get(3)); b.ty = type(c.get(4)); b.b = body(c.get(5)); return b; }
            case 6: { Inc b = new Inc(); b.x = nat(c.get(0)); b.n = nat(c.get(1)); b.c = bool(c, 0); b.persistent = bool(c, 1); b.b = body(c.get(2)); return b; }
            case 7: { Dec b = new Dec(); b.x = nat(c.get(0)); b.n = nat(c.get(1)); b.c = bool(c, 0); b.persistent = bool(c, 1); b.b = body(c.get(2)); return b; }
            case 8: { Del b = new Del(); b.x = nat(c.get(0)); b.b = body(c.get(1)); return b; }
            case 9: return body(c.get(1)); // mdata
            case 10: {
                Case b = new Case(); b.tid = Dump.name(c.get(0)); b.x = nat(c.get(1)); b.xty = type(c.get(2));
                Obj.Arr cs = (Obj.Arr) c.get(3); b.alts = new Alt[cs.size];
                for (int i = 0; i < cs.size; i++) {
                    Obj.Ctor a = (Obj.Ctor) cs.get(i); Alt alt = new Alt();
                    if (a.tag == 0) { alt.info = ctorInfo(a.get(0)); alt.b = body(a.get(1)); } else alt.b = body(a.get(0));
                    b.alts[i] = alt;
                }
                return b;
            }
            case 11: { Ret b = new Ret(); b.x = arg(c.get(0)); return b; }
            case 12: { Jmp b = new Jmp(); b.j = nat(c.get(0)); b.ys = args(c.get(1)); return b; }
        }
        throw new IllegalStateException("알 수 없는 FnBody tag " + c.tag);
    }

    public static Decl decl(Object o) {
        Obj.Ctor c = (Obj.Ctor) o;
        Decl d = new Decl();
        d.name = Dump.name(c.get(0));
        d.params = params(c.get(1));
        d.type = type(c.get(2));
        if (c.tag == 0) d.body = body(c.get(3));
        else {
            // ExternAttrData { arity? : Option Nat, entries : List ExternEntry }
            Obj.Ctor ead = (Obj.Ctor) c.get(3);
            Object l = ead.get(1);
            while (l instanceof Obj.Ctor cons) {
                Obj.Ctor ent = (Obj.Ctor) cons.get(0);
                String backend = Dump.name(ent.get(0));
                if (ent.tag == 0) { if (d.externC == null) { d.externKind = "adhoc"; d.externC = d.name; } }
                else if (backend.equals("c") || backend.equals("all")) {
                    d.externKind = ent.tag == 1 ? "inline" : ent.tag == 2 ? "standard" : "foreign";
                    d.externC = ent.get(1).toString();
                }
                l = cons.get(1);
            }
        }
        return d;
    }
}
