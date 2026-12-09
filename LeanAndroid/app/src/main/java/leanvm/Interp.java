package leanvm;

import java.math.BigInteger;
import java.util.*;

/** Lean IR 인터프리터. 명시적 RC(inc/dec) 의미를 그대로 따른다. */
public final class Interp {
    public final Map<String, IR.Decl> decls;
    public final Prims prims;
    /** 인자 없는 상수의 값 캐시 */
    final HashMap<String, Object> constCache = new HashMap<>();
    final HashSet<String> constInProgress = new HashSet<>();
    /** builtin_initialize 로 값이 정해지는 상수 → 초기화 함수 */
    public final HashMap<String, String> initFns = new HashMap<>();
    /** extern C 이름 → Lean 구현(@[export]) 이름 */
    public final Map<String, String> exportImpl;

    public Interp(Map<String, IR.Decl> decls, Map<String, String> exportImpl) {
        this.decls = decls; this.exportImpl = exportImpl; this.prims = new Prims(this);
        if (!(decls instanceof LazyDecls)) for (IR.Decl d : decls.values()) prepare(d);
    }

    /** 묶음 파일에서 필요할 때 함수를 읽어 오는 표 */
    public static final class LazyDecls extends HashMap<String, IR.Decl> {
        final Pack pack;
        public LazyDecls(Pack p) { pack = p; }
        @Override public IR.Decl get(Object k) {
            IR.Decl d = super.get(k);
            if (d == null && k instanceof String n) {
                d = pack.load(n);
                if (d != null) { prepare(d); super.put(n, d); }
            }
            return d;
        }
        @Override public boolean containsKey(Object k) { return super.containsKey(k) || pack.offsets.containsKey(k); }
    }

    public void addDecl(IR.Decl d) { prepare(d); decls.put(d.name, d); }

    static void prepare(IR.Decl d) {
        int[] mx = {0, 0};
        for (IR.Param p : d.params) mx[0] = Math.max(mx[0], p.x);
        if (d.body != null) scan(d.body, mx);
        d.maxVar = mx[0]; d.maxJ = mx[1];
    }
    private static void scan(IR.Body b, int[] mx) {
        while (b != null) {
            if (b instanceof IR.VDecl v) { mx[0] = Math.max(mx[0], v.x); b = v.b; }
            else if (b instanceof IR.JDecl j) { mx[1] = Math.max(mx[1], j.j); for (IR.Param p : j.xs) mx[0] = Math.max(mx[0], p.x); scan(j.v, mx); b = j.b; }
            else if (b instanceof IR.Case c) { for (IR.Alt a : c.alts) scan(a.b, mx); return; }
            else b = next(b);
        }
    }
    static IR.Body next(IR.Body b) {
        if (b instanceof IR.Set s) return s.b; if (b instanceof IR.SetTag s) return s.b; if (b instanceof IR.USet s) return s.b;
        if (b instanceof IR.SSet s) return s.b; if (b instanceof IR.Inc s) return s.b; if (b instanceof IR.Dec s) return s.b;
        if (b instanceof IR.Del s) return s.b; return null;
    }

    public IR.Decl decl(String n) {
        IR.Decl d = decls.get(n);
        if (d == null) throw new LeanError("IR 함수가 없습니다: " + n);
        if (d.nat == null && !NO_NATIVES) d.nat = Natives.MAP.get(n);
        return d;
    }

    // ---------------- 호출 ----------------
    public Object call(String name, Object... args) { return call(decl(name), args); }

    static final boolean NO_NATIVES = System.getenv("LEANVM_NONATIVE") != null;
    public Object call(IR.Decl d, Object[] args) {
        if (d.nat != null) return d.nat.apply(args);
        if (d.body == null) return callExtern(d, args);
        if (d.params.length == 0) return constant(d);
        return run(d, args);
    }

    public Object constant(IR.Decl d) {
        Object v = d.constVal;
        if (v != null) return v;
        v = constCache.get(d.name);
        if (v != null) { d.constVal = v; return v; }
        if (!constInProgress.add(d.name)) throw new LeanError("상수 초기화 순환: " + d.name);
        try {
            String initFn = initFns.get(d.name);
            if (initFn != null) {
                Obj.Ctor r = (Obj.Ctor) call(decl(initFn), new Object[]{Obj.box(0)});
                if (r.tag != 0) throw new LeanError("초기화 실패 " + d.name + ": " + ioErrorText(r.get(0)));
                v = r.get(0);
            } else v = run(d, new Object[0]);
            markPersistent(v);
            constCache.put(d.name, v);
            d.constVal = v;
            return v;
        } finally { constInProgress.remove(d.name); }
    }

    Object callExtern(IR.Decl d, Object[] args) {
        if (!d.extResolved) {
            String c = d.externC;
            String impl = c == null ? null : exportImpl.get(c);
            IR.Decl id = impl != null ? decls.get(impl) : null;
            if (id != null && id.body != null) d.extImpl = id;
            else {
                d.extFn = c == null ? null : prims.table.get(c);
                if (d.extFn == null) throw new LeanError("아직 구현되지 않은 기본 함수: " + c + " (" + d.name + ")");
                int n = 0;
                for (IR.Param p : d.params) if (p.ty != IR.IRR) n++;
                if (n != d.params.length) {
                    d.extIdx = new int[n];
                    int k = 0;
                    for (int i = 0; i < d.params.length; i++) if (d.params[i].ty != IR.IRR) d.extIdx[k++] = i;
                }
            }
            d.extResolved = true;
        }
        if (d.extImpl != null) return call(d.extImpl, args);
        if (d.extIdx == null) return d.extFn.apply(args);
        Object[] a = new Object[d.extIdx.length];
        for (int i = 0; i < a.length; i++) a[i] = args[d.extIdx[i]];
        return d.extFn.apply(a);
    }

    public static int depth = 0;

    /** Lean 의 heartbeat = 작은 객체 할당 수 */
    public static long heartbeats = 0;
    /** 전체 검사 시간 제한 (0 = 없음) */
    public static volatile long deadline = 0;
    public static final ArrayList<String> trace = new ArrayList<>();
    public static Throwable traced;

    public static final boolean DEBUG = System.getenv("LEANVM_DEBUG") != null;
    public static String[] cstack = new String[1 << 16];
    public static int csp = 0;
    public static String where() { StringBuilder sb = new StringBuilder(); for (int i = csp - 1; i >= Math.max(0, csp - 6); i--) sb.append(" < ").append(cstack[i]); return sb.toString(); }

    public static final java.util.HashMap<String,long[]> PROF = System.getenv("LEANVM_PROF") != null ? new java.util.HashMap<>() : null;
    Object run(IR.Decl d, Object[] args) {
        if (PROF != null) { long[] c = PROF.get(d.name); if (c == null) PROF.put(d.name, c = new long[1]); c[0]++; }
        if (csp < cstack.length) cstack[csp] = d.name;
        csp++;
        try { return run0(d, args); }
        catch (RuntimeException | StackOverflowError ex) {
            if (traced != ex) { traced = ex; trace.clear(); }
            if (trace.size() < 25) trace.add(d.name);
            throw ex;
        } finally { csp--; }
    }

    static Object arg(Object[] x, int y) { return y < 0 ? Obj.box(0) : x[y]; }

    Object run0(IR.Decl d, Object[] args) {
        Object[] x = new Object[d.maxVar + 1];
        for (int i = 0; i < d.params.length; i++) x[d.params[i].x] = args[i];
        IR.JDecl[] jps = d.maxJ >= 0 ? new IR.JDecl[d.maxJ + 1] : null;
        IR.Body b = d.body;
        while (true) {
            switch (b.k) {
                case 0: { IR.VDecl v = (IR.VDecl) b; x[v.x] = eval(v.e, v.ty, x); b = v.b; break; }
                case 10: {
                    IR.Case c = (IR.Case) b;
                    Object val = x[c.x];
                    int tag = val instanceof Obj o ? o.tag() : val instanceof Long l ? (int) (long) l : -1;
                    IR.Body nb = null;
                    for (IR.Alt a : c.alts) if (a.info == null || a.info.cidx == tag) { nb = a.b; break; }
                    if (nb == null) throw new LeanError("case 에서 맞는 갈래가 없습니다 (" + d.name + ", tag " + tag + ")");
                    b = nb; break;
                }
                case 11: { IR.Ret r = (IR.Ret) b; return arg(x, r.x); }
                case 1: { IR.JDecl j = (IR.JDecl) b; jps[j.j] = j; b = j.b; break; }
                case 12: {
                    IR.Jmp j = (IR.Jmp) b;
                    IR.JDecl jd = jps[j.j];
                    int n = j.ys.length;
                    if (n == 1) x[jd.xs[0].x] = arg(x, j.ys[0]);
                    else if (n > 1) {
                        Object[] vals = new Object[n];
                        for (int i = 0; i < n; i++) vals[i] = arg(x, j.ys[i]);
                        for (int i = 0; i < n; i++) x[jd.xs[i].x] = vals[i];
                    }
                    b = jd.v; break;
                }
                case 6: { IR.Inc s = (IR.Inc) b; inc(x[s.x], s.n); b = s.b; break; }
                case 7: { IR.Dec s = (IR.Dec) b; dec(x[s.x]); b = s.b; break; }
                case 2: { IR.Set s = (IR.Set) b; ((Obj.Ctor) x[s.x]).set(s.i, arg(x, s.y)); b = s.b; break; }
                case 3: { IR.SetTag s = (IR.SetTag) b; ((Obj.Ctor) x[s.x]).tag = s.cidx; b = s.b; break; }
                case 4: { IR.USet s = (IR.USet) b; Obj.Ctor o = (Obj.Ctor) x[s.x]; o.setU64(8 * (s.i - o.numObjs()), (Long) x[s.y]); b = s.b; break; }
                case 5: {
                    IR.SSet s = (IR.SSet) b;
                    Obj.Ctor o = (Obj.Ctor) x[s.x];
                    int off = 8 * (s.i - o.numObjs()) + s.off;
                    Object y = x[s.y];
                    switch (s.ty) {
                        case IR.U8: o.setU8(off, (int) (long) (Long) y); break;
                        case IR.U16: o.setU16(off, (int) (long) (Long) y); break;
                        case IR.U32: o.setU32(off, (int) (long) (Long) y); break;
                        case IR.U64: case IR.USIZE: o.setU64(off, (Long) y); break;
                        case IR.FLOAT: o.setU64(off, Double.doubleToRawLongBits((Double) y)); break;
                        default: throw new LeanError("sset 타입 " + s.ty);
                    }
                    b = s.b; break;
                }
                case 8: { b = ((IR.Del) b).b; break; }
                case 13: throw new LeanError("unreachable 코드에 도달했습니다: " + d.name);
                default: throw new LeanError("알 수 없는 IR 문장 " + b);
            }
        }
    }

    Object[] args(int[] ys, Object[] x) {
        Object[] a = new Object[ys.length];
        for (int i = 0; i < a.length; i++) a[i] = arg(x, ys[i]);
        return a;
    }

    Object eval(IR.Expr e, int ty, Object[] x) {
        switch (e.k) {
            case 6: {
                IR.EFap f = (IR.EFap) e;
                IR.Decl d = (IR.Decl) f.target;
                if (d == null) { d = decl(f.c); f.target = d; }
                if (d.nat != null) return d.nat.apply(args(f.ys, x));
                if (d.body == null) return callExtern(d, args(f.ys, x));
                if (d.params.length == 0) return constant(d);
                return run(d, args(f.ys, x));
            }
            case 3: {
                IR.EProj p = (IR.EProj) e;
                Object o = x[p.x];
                if (!(o instanceof Obj.Ctor oc) || p.i >= oc.objs.length) {
                    StringBuilder sb = new StringBuilder();
                    if (o instanceof Obj || o instanceof Long) Dump.show(sb, o, 3, 3); else sb.append(o);
                    throw new LeanError("proj[" + p.i + "] x_" + p.x + " 실패: " + (o == null ? "null" : o.getClass().getSimpleName()) + " " + sb);
                }
                return oc.get(p.i);
            }
            case 0: {
                IR.ECtor c = (IR.ECtor) e;
                IR.CtorInfo i = c.i;
                if ((++heartbeats & 0xFFFF) == 0 && deadline != 0 && System.currentTimeMillis() > deadline) { deadline = 0; throw new LeanError("시간 제한을 넘었습니다"); }
                if (i.size == 0 && i.usize == 0 && i.ssize == 0) return Obj.box(i.cidx);
                Object[] objs = new Object[i.size];
                for (int k = 0; k < c.ys.length; k++) objs[k] = arg(x, c.ys[k]);
                int scl = i.usize * 8 + i.ssize;
                return new Obj.Ctor(i.cidx, objs, scl > 0 ? new byte[scl] : null);
            }
            case 8: { IR.EAp a = (IR.EAp) e; return apply(x[a.x], args(a.ys, x)); }
            case 7: {
                heartbeats++;
                IR.EPap p = (IR.EPap) e;
                IR.Decl d = (IR.Decl) p.target;
                if (d == null) { d = decl(p.c); p.target = d; }
                return new Obj.Closure(d, d.params.length, args(p.ys, x));
            }
            case 9: { IR.EBox b = (IR.EBox) e; return box(b.ty, x[b.x]); }
            case 10: return unbox(ty, x[((IR.EUnbox) e).x]);
            case 11: {
                Object v = ((IR.ELit) e).v;
                if (v instanceof Obj.Str) return v;
                if (IR.isObjType(ty)) return v;
                if (ty == IR.FLOAT) return v instanceof Long n ? (double) n : ((Obj.Big) v).v.doubleValue();
                return v instanceof Long n ? n : ((Obj.Big) v).v.longValue();
            }
            case 1: {
                IR.EReset r = (IR.EReset) e;
                Object o = x[r.x];
                if (o instanceof Obj ob && ob.rc == 1) {
                    if (ob instanceof Obj.Ctor c) for (int i = 0; i < r.n; i++) dec(c.get(i));
                    return o;
                }
                dec(o);
                return Obj.box(0);
            }
            case 2: {
                IR.EReuse r = (IR.EReuse) e;
                Object o = x[r.x];
                IR.CtorInfo i = r.i;
                if (o instanceof Obj.Ctor c && c.objs.length == i.size && c.addrs == null) {
                    if (r.upd) c.tag = i.cidx;
                    for (int k = 0; k < r.ys.length; k++) c.objs[k] = arg(x, r.ys[k]);
                    return c;
                }
                Object[] objs = new Object[i.size];
                for (int k = 0; k < r.ys.length; k++) objs[k] = arg(x, r.ys[k]);
                int scl = i.usize * 8 + i.ssize;
                return new Obj.Ctor(i.cidx, objs, scl > 0 ? new byte[scl] : null);
            }
            case 4: { IR.EUProj u = (IR.EUProj) e; Obj.Ctor c = (Obj.Ctor) x[u.x]; return c.getU64(8 * (u.i - c.numObjs())); }
            case 5: {
                IR.ESProj s = (IR.ESProj) e;
                Obj.Ctor c = (Obj.Ctor) x[s.x];
                int off = 8 * (s.n - c.numObjs()) + s.off;
                switch (ty) {
                    case IR.U8: return (long) c.getU8(off);
                    case IR.U16: return (long) c.getU16(off);
                    case IR.U32: return (long) c.getU32(off) & 0xffffffffL;
                    case IR.U64: case IR.USIZE: return c.getU64(off);
                    case IR.FLOAT: return Double.longBitsToDouble(c.getU64(off));
                    default: throw new LeanError("sproj 타입 " + ty);
                }
            }
            case 12: { Object o = x[((IR.EIsShared) e).x]; return (o instanceof Obj ob && ob.rc == 1) ? 0L : 1L; }
        }
        throw new LeanError("알 수 없는 IR 식 " + e);
    }

    // ---------------- 박싱 ----------------
    public static Object box(int ty, Object v) {
        switch (ty) {
            case IR.U8: case IR.U16: case IR.U32: return Obj.box((Long) v);
            case IR.U64: case IR.USIZE: { Obj.Ctor c = new Obj.Ctor(0, new Object[0], new byte[8]); c.setU64(0, (Long) v); return c; }
            case IR.FLOAT: { Obj.Ctor c = new Obj.Ctor(0, new Object[0], new byte[8]); c.setU64(0, Double.doubleToRawLongBits((Double) v)); return c; }
            default: return v;
        }
    }
    public static Object unbox(int ty, Object v) {
        switch (ty) {
            case IR.U8: case IR.U16: case IR.U32: return v instanceof Long ? v : (long) ((Obj) v).tag(); // enum 등
            case IR.U64: case IR.USIZE: return v instanceof Long ? v : ((Obj.Ctor) v).getU64(0);
            case IR.FLOAT: return Double.longBitsToDouble(((Obj.Ctor) v).getU64(0));
            default: return v;
        }
    }

    // ---------------- 클로저 적용 ----------------
    public Object apply(Object f, Object... args) {
        while (true) {
            if (!(f instanceof Obj.Closure)) {
                if (f instanceof Long) return Obj.box(0);   // 지워진 값(타입/증명)은 인자를 흡수
                throw new LeanError("함수가 아닌 값을 적용했습니다: " + f);
            }
            Obj.Closure c = (Obj.Closure) f;
            int have = c.fixed.length, need = c.arity - have;
            if (args.length < need) {
                Object[] fx = Arrays.copyOf(c.fixed, have + args.length);
                System.arraycopy(args, 0, fx, have, args.length);
                // 고정 인자 소유권: 공유된 클로저면 inc 후 c 의 참조만 내리고, 독점이면 그대로 옮긴다 (해제 시 자식 dec 없음)
                if (c.rc != 1) { for (Object o : c.fixed) inc(o, 1); if (c.rc > 1) c.rc--; }
                return new Obj.Closure(c.fn, c.arity, fx);
            }
            Object[] full = new Object[c.arity];
            System.arraycopy(c.fixed, 0, full, 0, have);
            System.arraycopy(args, 0, full, have, need);
            if (c.rc != 1) { for (Object o : c.fixed) inc(o, 1); if (c.rc > 1) c.rc--; }
            Object r = callFn(c.fn, full);
            if (args.length == need) return r;
            f = r;
            args = Arrays.copyOfRange(args, need, args.length);
        }
    }

    Object callFn(Object fn, Object[] args) {
        if (fn instanceof IR.Decl d) return call(d, args);
        if (fn instanceof Prims.Fn p) return p.apply(args);
        throw new LeanError("호출할 수 없는 함수 " + fn);
    }

    // ---------------- RC ----------------
    public static void inc(Object o, int n) {
        if (o instanceof Obj ob && ob.rc > 0) ob.rc += n;
    }
    public static void inc(Object o) { inc(o, 1); }

    public static void dec(Object o) {
        if (!(o instanceof Obj ob) || ob.rc <= 0) return;
        if (--ob.rc > 0) return;
        // 해제: 자식들의 참조를 내린다 (반복적으로)
        ArrayDeque<Object> work = null;
        Object cur = ob;
        while (true) {
            if (cur instanceof Obj.Ctor c) {
                for (Object ch : c.objs) if (ch instanceof Obj co && co.rc > 0 && --co.rc == 0) { if (work == null) work = new ArrayDeque<>(); work.push(co); }
            } else if (cur instanceof Obj.Arr a) {
                for (int i = 0; i < a.size; i++) { Object ch = a.data[i]; if (ch instanceof Obj co && co.rc > 0 && --co.rc == 0) { if (work == null) work = new ArrayDeque<>(); work.push(co); } }
            } else if (cur instanceof Obj.Closure cl) {
                for (Object ch : cl.fixed) if (ch instanceof Obj co && co.rc > 0 && --co.rc == 0) { if (work == null) work = new ArrayDeque<>(); work.push(co); }
            }
            if (work == null || work.isEmpty()) return;
            cur = work.pop();
        }
    }

    /** 객체 그래프 전체를 영구(rc=0)로 */
    public static void markPersistent(Object o) {
        if (!(o instanceof Obj ob) || ob.rc == 0) return;
        ArrayDeque<Obj> work = new ArrayDeque<>();
        ob.rc = 0; work.push(ob);
        while (!work.isEmpty()) {
            Obj cur = work.pop();
            Object[] ch = cur instanceof Obj.Ctor c ? c.objs : cur instanceof Obj.Arr a ? a.data : cur instanceof Obj.Closure cl ? cl.fixed : null;
            if (cur instanceof Obj.Ref r) ch = new Object[]{r.value};
            if (cur instanceof Obj.Thunk t) ch = new Object[]{t.value, t.closure};
            if (cur instanceof Obj.Task t) ch = new Object[]{t.value};
            if (ch == null) continue;
            for (Object x : ch) if (x instanceof Obj co && co.rc != 0) { co.rc = 0; work.push(co); }
        }
    }

    public String ioErrorText(Object e) {
        try { return call("IO.Error.toString", e).toString(); } catch (RuntimeException ex) { return "<" + ex.getMessage() + ">"; }
    }

    public static final class LeanError extends RuntimeException {
        public LeanError(String m) { super(m); }
    }
}
