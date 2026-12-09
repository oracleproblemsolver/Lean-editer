package leanvm;

import java.math.BigInteger;
import java.util.*;
import static leanvm.ExprOps.*;

/**
 * Lean 4.15 커널 (src/kernel/type_checker.cpp, environment.cpp, inductive.cpp, quot.cpp, level.cpp, local_ctx.cpp,
 * equiv_manager.cpp) 의 Java 이식. Lean 런타임 객체(Expr/Level/Name/ConstantInfo)를 그대로 다룬다.
 */
public final class Kernel {
    final Interp I;

    Kernel(Interp I) { this.I = I; }

    // =====================================================================
    // Lean 쪽 함수 호출 도우미
    // =====================================================================
    Object exp(String c, Object... a) {
        String impl = I.exportImpl.get(c);
        if (impl == null) throw new Interp.LeanError("export 없음: " + c);
        for (Object o : a) Interp.inc(o);
        return I.call(impl, a);
    }
    Object lean(String fn, Object... a) { for (Object o : a) Interp.inc(o); return I.call(fn, a); }

    // ---- Name ----
    final HashMap<String, Object> nameCache = new HashMap<>();
    Object nm(String dotted) {
        Object r = nameCache.get(dotted);
        if (r != null) return r;
        r = Obj.box(0);
        for (String p : dotted.split("\\.")) r = lean("Lean.Name.str._override", r, Obj.Str.of(p));
        Interp.markPersistent(r);
        nameCache.put(dotted, r);
        return r;
    }
    Object nameNum(Object p, long i) { return lean("Lean.Name.num._override", p, Obj.box(i)); }
    Object nameStr(Object p, String s) { return lean("Lean.Name.str._override", p, Obj.Str.of(s)); }
    static boolean nameEq(Object a, Object b) { return RT.nameEq(a, b); }
    static String nameStr(Object n) { return Dump.name(n); }

    /** 이름 키 */
    static final class NK {
        final Object n; final int h;
        NK(Object n) { this.n = n; this.h = (int) nameHash(n); }
        public boolean equals(Object o) { return o instanceof NK k && RT.nameEq(k.n, n); }
        public int hashCode() { return h; }
    }
    /** 식 키 (구조적 동등성, binder info 무시: C++ operator==) */
    static final class EK {
        final Object e; final int h;
        EK(Object e) { this.e = e; this.h = (int) hash(e); }
        public boolean equals(Object o) { return o instanceof EK k && (k.e == e || exprEq(k.e, e, false)); }
        public int hashCode() { return h; }
    }
    static final class EK2 {
        final Object a, b; final int h;
        EK2(Object a, Object b) { this.a = a; this.b = b; h = (int) (hash(a) * 31 + hash(b)); }
        public boolean equals(Object o) { return o instanceof EK2 k && (k.a == a || exprEq(k.a, a, false)) && (k.b == b || exprEq(k.b, b, false)); }
        public int hashCode() { return h; }
    }

    // ---- List ----
    static Object cons(Object h, Object t) { Interp.inc(h); Interp.inc(t); return new Obj.Ctor(1, new Object[]{h, t}, null); }
    /** 새 생성자 객체의 필드 참조를 센다 */
    static Obj.Ctor rc(Obj.Ctor c) { for (Object o : c.objs) Interp.inc(o); return c; }
    static Object list(List<?> xs) { Object r = Obj.box(0); for (int i = xs.size() - 1; i >= 0; i--) r = cons(xs.get(i), r); return r; }
    static ArrayList<Object> toList(Object l) { ArrayList<Object> r = new ArrayList<>(); while (l instanceof Obj.Ctor c) { r.add(c.get(0)); l = c.get(1); } return r; }
    static int length(Object l) { int n = 0; while (l instanceof Obj.Ctor c) { n++; l = c.get(1); } return n; }
    static Object some(Object v) { Interp.inc(v); return new Obj.Ctor(1, new Object[]{v}, null); }

    // =====================================================================
    // Level (kernel/level.cpp)
    // =====================================================================
    Object lzero;
    Object levelZero() { if (lzero == null) { lzero = I.call("Lean.levelZero"); } return lzero; }
    Object mkLevelParam(Object n) { return lean("Lean.Level.param._override", n); }
    static int lkind(Object l) { return l instanceof Long v ? (int) (long) v : ((Obj.Ctor) l).tag; }
    static Object lget(Object l, int i) { return ((Obj.Ctor) l).get(i); }
    static boolean isZero(Object l) { return lkind(l) == LZERO; }
    static boolean lEq(Object a, Object b) { return levelEq(a, b); }

    static boolean isExplicit(Object l) {
        while (true) { int k = lkind(l); if (k == LZERO) return true; if (k != LSUCC) return false; l = lget(l, 0); }
    }
    static Object offBase(Object l) { while (lkind(l) == LSUCC) l = lget(l, 0); return l; }
    static int offK(Object l) { int k = 0; while (lkind(l) == LSUCC) { l = lget(l, 0); k++; } return k; }

    static Object mkMax(Object l1, Object l2) {
        if (isExplicit(l1) && isExplicit(l2)) return levelDepth(l1) >= levelDepth(l2) ? l1 : l2;
        if (lEq(l1, l2)) return l1;
        if (isZero(l1)) return l2;
        if (isZero(l2)) return l1;
        if (lkind(l2) == LMAX && (lEq(lget(l2, 0), l1) || lEq(lget(l2, 1), l1))) return l2;
        if (lkind(l1) == LMAX && (lEq(lget(l1, 0), l2) || lEq(lget(l1, 1), l2))) return l1;
        Object b1 = offBase(l1), b2 = offBase(l2);
        if (lEq(b1, b2)) return offK(l1) > offK(l2) ? l1 : l2;
        return mkLevelMax(LMAX, l1, l2);
    }
    static Object mkIMax(Object l1, Object l2) {
        if (isNotZero(l2)) return mkMax(l1, l2);
        if (isZero(l2)) return l2;
        if (isZero(l1)) return l2;
        if (lEq(l1, l2)) return l1;
        return mkLevelMax(LIMAX, l1, l2);
    }
    static boolean isNotZero(Object l) {
        switch (lkind(l)) {
            case LSUCC: return true;
            case LMAX: return isNotZero(lget(l, 0)) || isNotZero(lget(l, 1));
            case LIMAX: return isNotZero(lget(l, 1));
            default: return false;
        }
    }
    Object mkSucc(Object l, int k) { while (k-- > 0) l = mkLevelSucc(l); return l; }
    Object updateSucc(Object l, Object a) { return lget(l, 0) == a ? l : mkLevelSucc(a); }
    Object updateMax(Object l, Object a, Object b) {
        if (lget(l, 0) == a && lget(l, 1) == b) return l;
        return lkind(l) == LMAX ? mkMax(a, b) : mkIMax(a, b);
    }
    Object instantiateLevel(Object l, List<Object> ps, List<Object> ls) {
        if (!levelHasParam(l)) return l;
        switch (lkind(l)) {
            case LPARAM: {
                Object id = lget(l, 0);
                for (int i = 0; i < ps.size() && i < ls.size(); i++) if (nameEq(ps.get(i), id)) return ls.get(i);
                return l;
            }
            case LSUCC: return updateSucc(l, instantiateLevel(lget(l, 0), ps, ls));
            case LMAX: case LIMAX: return updateMax(l, instantiateLevel(lget(l, 0), ps, ls), instantiateLevel(lget(l, 1), ps, ls));
            default: return l;
        }
    }
    static boolean isNormLt(Object a, Object b) {
        if (a == b) return false;
        Object l1 = offBase(a), l2 = offBase(b);
        if (!lEq(l1, l2)) {
            int k1 = lkind(l1), k2 = lkind(l2);
            if (k1 != k2) return k1 < k2;
            switch (k1) {
                case LPARAM: case LMVAR: return nameCmp(lget(l1, 0), lget(l2, 0)) < 0;
                case LMAX: case LIMAX:
                    if (!lEq(lget(l1, 0), lget(l2, 0))) return isNormLt(lget(l1, 0), lget(l2, 0));
                    return isNormLt(lget(l1, 1), lget(l2, 1));
            }
            return false;
        }
        return offK(a) < offK(b);
    }
    static void pushMaxArgs(Object l, ArrayList<Object> r) {
        if (lkind(l) == LMAX) { pushMaxArgs(lget(l, 0), r); pushMaxArgs(lget(l, 1), r); } else r.add(l);
    }
    Object mkMaxList(ArrayList<Object> args) {
        int n = args.size();
        if (n == 1) return args.get(0);
        Object r = mkMax(args.get(n - 2), args.get(n - 1));
        for (int i = n - 2; i > 0; ) { --i; r = mkMax(args.get(i), r); }
        return r;
    }
    Object normalize(Object l) {
        Object r = offBase(l); int k = offK(l);
        switch (lkind(r)) {
            case LZERO: case LPARAM: case LMVAR: return l;
            case LIMAX: { Object a = normalize(lget(r, 0)), b = normalize(lget(r, 1)); return mkSucc(mkIMax(a, b), k); }
            case LMAX: {
                ArrayList<Object> todo = new ArrayList<>(), args = new ArrayList<>();
                pushMaxArgs(r, todo);
                for (Object a : todo) pushMaxArgs(normalize(a), args);
                args.sort((x, y) -> isNormLt(x, y) ? -1 : isNormLt(y, x) ? 1 : 0);
                ArrayList<Object> rargs = new ArrayList<>();
                int i = 0;
                if (isExplicit(args.get(i))) {
                    while (i + 1 < args.size() && isExplicit(args.get(i + 1))) i++;
                    int kk = offK(args.get(i));
                    int j = i + 1;
                    for (; j < args.size(); j++) if (offK(args.get(j)) >= kk) break;
                    if (j < args.size()) i++;
                }
                rargs.add(args.get(i));
                Object pb = offBase(args.get(i)); int pk = offK(args.get(i));
                i++;
                for (; i < args.size(); i++) {
                    Object cb = offBase(args.get(i)); int ck = offK(args.get(i));
                    if (lEq(pb, cb)) {
                        if (pk < ck) { pk = ck; rargs.remove(rargs.size() - 1); rargs.add(args.get(i)); }
                    } else { pb = cb; pk = ck; rargs.add(args.get(i)); }
                }
                for (int q = 0; q < rargs.size(); q++) rargs.set(q, mkSucc(rargs.get(q), k));
                return mkMaxList(rargs);
            }
        }
        return l;
    }
    boolean isEquivalent(Object a, Object b) { return lEq(a, b) || lEq(normalize(a), normalize(b)); }
    boolean isGeq(Object l1, Object l2) { return isGeqCore(normalize(l1), normalize(l2)); }
    boolean isGeqCore(Object l1, Object l2) {
        if (lEq(l1, l2) || isZero(l2)) return true;
        if (lkind(l2) == LMAX) return isGeq(l1, lget(l2, 0)) && isGeq(l1, lget(l2, 1));
        if (lkind(l1) == LMAX && (isGeq(lget(l1, 0), l2) || isGeq(lget(l1, 1), l2))) return true;
        if (lkind(l2) == LIMAX) return isGeq(l1, lget(l2, 0)) && isGeq(l1, lget(l2, 1));
        if (lkind(l1) == LIMAX) return isGeq(lget(l1, 1), l2);
        Object b1 = offBase(l1), b2 = offBase(l2); int k1 = offK(l1), k2 = offK(l2);
        if (lEq(b1, b2) || isZero(b2)) return k1 >= k2;
        if (k1 == k2 && k1 > 0) return isGeq(b1, b2);
        return false;
    }
    static Object getUndefParam(Object l, List<Object> ps) {
        if (!levelHasParam(l)) return null;
        switch (lkind(l)) {
            case LPARAM: { Object id = lget(l, 0); for (Object p : ps) if (nameEq(p, id)) return null; return id; }
            case LSUCC: return getUndefParam(lget(l, 0), ps);
            case LMAX: case LIMAX: { Object r = getUndefParam(lget(l, 0), ps); return r != null ? r : getUndefParam(lget(l, 1), ps); }
        }
        return null;
    }
    static String levelStr(Object l) {
        if (isExplicit(l)) return String.valueOf(offK(l));
        switch (lkind(l)) {
            case LPARAM: return nameStr(lget(l, 0));
            case LMVAR: return "?" + nameStr(lget(l, 0));
            case LSUCC: return "succ " + levelStr(lget(l, 0));
            case LMAX: return "max " + levelStr(lget(l, 0)) + " " + levelStr(lget(l, 1));
            case LIMAX: return "imax " + levelStr(lget(l, 0)) + " " + levelStr(lget(l, 1));
        }
        return "?";
    }

    // =====================================================================
    // Expr 도우미
    // =====================================================================
    Object mkConstN(String n, Object ls) { return mkConst(nm(n), ls); }
    Object mkProp() { return mkSort(levelZero()); }
    static Object appFn(Object e) { return get(e, 0); }
    static Object appArg(Object e) { return get(e, 1); }
    static Object getAppFn(Object e) { while (kind(e) == APP) e = get(e, 0); return e; }
    static int getAppNumArgs(Object e) { int n = 0; while (kind(e) == APP) { e = get(e, 0); n++; } return n; }
    static ArrayList<Object> getAppArgs(Object e) { ArrayList<Object> r = new ArrayList<>(); while (kind(e) == APP) { r.add(get(e, 1)); e = get(e, 0); } Collections.reverse(r); return r; }
    static Object mkAppN(Object f, List<Object> args) { for (Object a : args) f = mkApp(f, a); return f; }
    static Object mkAppN(Object f, List<Object> args, int from, int n) { for (int i = 0; i < n; i++) f = mkApp(f, args.get(from + i)); return f; }
    static boolean isConstOf(Object e, Object n) { return kind(e) == CONST && nameEq(get(e, 0), n); }
    static Object constName(Object e) { return get(e, 0); }
    static Object constLevels(Object e) { return get(e, 1); }
    static Object bName(Object e) { return get(e, 0); }
    static Object bDom(Object e) { return get(e, 1); }
    static Object bBody(Object e) { return get(e, 2); }
    static Object sortLevel(Object e) { return get(e, 0); }
    static boolean isNatLit(Object e) { return kind(e) == LIT && ((Obj.Ctor) get(e, 0)).tag == 0; }
    static boolean isStrLit(Object e) { return kind(e) == LIT && ((Obj.Ctor) get(e, 0)).tag == 1; }
    static Object litVal(Object e) { return ((Obj.Ctor) get(e, 0)).get(0); }
    static Object inst1(Object body, Object v) { return instantiate(body, new Object[]{v}, 0, 1, false); }
    static Object instRev(Object e, List<Object> s) { return instantiate(e, s.toArray(), 0, s.size(), true); }
    static Object instRev(Object e, List<Object> s, int from, int n) { return instantiate(e, s.toArray(), from, from + n, true); }
    Object mkNatLit(Object n) { return mkLit(new Obj.Ctor(0, new Object[]{n}, null)); }

    Object instantiateLParams(Object e, List<Object> ps, List<Object> ls) {
        if (!hasLevelParam(e)) return e;
        return replace(e, (m, off) -> {
            if (!hasLevelParam(m)) return m;
            if (kind(m) == CONST) {
                ArrayList<Object> nl = new ArrayList<>(); boolean ch = false;
                for (Object l : toList(constLevels(m))) { Object x = instantiateLevel(l, ps, ls); ch |= x != l; nl.add(x); }
                return ch ? mkConst(constName(m), list(nl)) : m;
            }
            if (kind(m) == SORT) { Object l = instantiateLevel(sortLevel(m), ps, ls); return l == sortLevel(m) ? m : mkSort(l); }
            return null;
        });
    }

    /** kernel/expr.cpp infer_implicit (strict) */
    static Object inferImplicit(Object t, int nparams, boolean strict) {
        if (nparams == 0 || kind(t) != PI) return t;
        Object nb = inferImplicit(bBody(t), nparams - 1, strict);
        int bi = binderInfo(t);
        if (bi != 0) return mkBinding(PI, bName(t), bDom(t), nb, bi);
        if (hasLooseBVarsInDomain(nb, 0, strict)) return mkBinding(PI, bName(t), bDom(t), nb, 1);
        return mkBinding(PI, bName(t), bDom(t), nb, bi);
    }
    static boolean hasLooseBVarsInDomain(Object b, int vidx, boolean strict) {
        if (kind(b) == PI) {
            if (hasLooseBVar(bDom(b), vidx)) {
                if (binderInfo(b) == 0) return true;
                else if (hasLooseBVarsInDomain(bBody(b), 0, strict)) return true;
            }
            return hasLooseBVarsInDomain(bBody(b), vidx + 1, strict);
        } else if (!strict) return hasLooseBVar(b, vidx);
        return false;
    }

    // =====================================================================
    // ConstantInfo 접근 (Lean 4.15 레이아웃)
    // =====================================================================
    static final int CI_AXIOM = 0, CI_DEFN = 1, CI_THM = 2, CI_OPAQUE = 3, CI_QUOT = 4, CI_INDUCT = 5, CI_CTOR = 6, CI_REC = 7;
    static int ciKind(Object ci) { return ((Obj.Ctor) ci).tag; }
    static Obj.Ctor ciVal(Object ci) { return (Obj.Ctor) ((Obj.Ctor) ci).get(0); }
    static Obj.Ctor ciCV(Object ci) { return (Obj.Ctor) ciVal(ci).get(0); }
    static Object ciName(Object ci) { return ciCV(ci).get(0); }
    static Object ciLParams(Object ci) { return ciCV(ci).get(1); }
    static Object ciType(Object ci) { return ciCV(ci).get(2); }
    static boolean ciHasValue(Object ci) { int k = ciKind(ci); return k == CI_DEFN || k == CI_THM; }
    static Object ciValue(Object ci) { return ciVal(ci).get(1); }
    /** hints: opaque=0, abbrev=1, regular=2(height) */
    static Object ciHints(Object ci) { return ciKind(ci) == CI_DEFN ? ciVal(ci).get(2) : Obj.box(0); }
    static int hintKind(Object h) { return h instanceof Long l ? (int) (long) l : ((Obj.Ctor) h).tag; }
    static long hintHeight(Object h) { return h instanceof Obj.Ctor c ? (c.getU32(0) & 0xffffffffL) : 0; }
    static int defnSafety(Object ci) { return ciVal(ci).getU8(0); } // unsafe 0, safe 1, partial 2
    static boolean ciIsUnsafe(Object ci) {
        Obj.Ctor v = ciVal(ci);
        switch (ciKind(ci)) {
            case CI_AXIOM: return v.getU8(0) != 0;
            case CI_DEFN: return v.getU8(0) == 0;
            case CI_THM: case CI_QUOT: return false;
            case CI_OPAQUE: return v.getU8(0) != 0;
            case CI_INDUCT: return v.getU8(1) != 0;
            case CI_CTOR: return v.getU8(0) != 0;
            case CI_REC: return v.getU8(1) != 0;
        }
        return false;
    }
    // InductiveVal: cv, numParams, numIndices, all, ctors, numNested ; sc isRec, isUnsafe, isReflexive
    static int indNParams(Object ci) { return Prims.idx(ciVal(ci).get(1)); }
    static int indNIndices(Object ci) { return Prims.idx(ciVal(ci).get(2)); }
    static Object indAll(Object ci) { return ciVal(ci).get(3); }
    static Object indCtors(Object ci) { return ciVal(ci).get(4); }
    static int indNNested(Object ci) { return Prims.idx(ciVal(ci).get(5)); }
    static boolean indIsRec(Object ci) { return ciVal(ci).getU8(0) != 0; }
    static boolean indIsReflexive(Object ci) { return ciVal(ci).getU8(2) != 0; }
    // ConstructorVal: cv, induct, cidx, numParams, numFields ; sc isUnsafe
    static Object ctorInduct(Object ci) { return ciVal(ci).get(1); }
    static int ctorCidx(Object ci) { return Prims.idx(ciVal(ci).get(2)); }
    static int ctorNParams(Object ci) { return Prims.idx(ciVal(ci).get(3)); }
    static int ctorNFields(Object ci) { return Prims.idx(ciVal(ci).get(4)); }
    // RecursorVal: cv, all, numParams, numIndices, numMotives, numMinors, rules ; sc k, isUnsafe
    static Object recAll(Object ci) { return ciVal(ci).get(1); }
    static int recNParams(Object ci) { return Prims.idx(ciVal(ci).get(2)); }
    static int recNIndices(Object ci) { return Prims.idx(ciVal(ci).get(3)); }
    static int recNMotives(Object ci) { return Prims.idx(ciVal(ci).get(4)); }
    static int recNMinors(Object ci) { return Prims.idx(ciVal(ci).get(5)); }
    static Object recRules(Object ci) { return ciVal(ci).get(6); }
    static boolean recK(Object ci) { return ciVal(ci).getU8(0) != 0; }
    static int recMajorIdx(Object ci) { return recNParams(ci) + recNMotives(ci) + recNMinors(ci) + recNIndices(ci); }
    static Object recMajorInduct(Object ci) {
        int n = recMajorIdx(ci);
        Object t = ciType(ci);
        for (int i = 0; i < n; i++) t = bBody(t);
        return constName(getAppFn(bDom(t)));
    }

    // =====================================================================
    // 커널 예외
    // =====================================================================
    static final class KEx extends RuntimeException {
        final Object payload; // Lean KernelException 값
        KEx(Object p, String msg) { super(msg); payload = p; }
    }
    KEx kex(Object env, String msg) { return new KEx(new Obj.Ctor(12, new Object[]{Obj.Str.of(msg)}, null), msg); }
    KEx kexObj(int tag, String msg, Object... fields) { for (Object f : fields) Interp.inc(f); return new KEx(new Obj.Ctor(tag, fields, null), msg); }

    // =====================================================================
    // 환경
    // =====================================================================
    final class Env {
        Object env;
        final HashMap<NK, Object> cache = new HashMap<>();
        Env(Object env) { this.env = env; }
        Object find(Object n) {
            NK k = new NK(n);
            if (cache.containsKey(k)) return cache.get(k);
            Object r = exp("lean_environment_find", env, n);
            Object ci = r instanceof Obj.Ctor some ? some.get(0) : null;
            cache.put(k, ci);
            return ci;
        }
        Object get(Object n) {
            Object ci = find(n);
            if (ci == null) throw kexObj(0, "unknown constant '" + nameStr(n) + "'", env, n);
            return ci;
        }
        void addCore(Object ci) {
            env = exp("lean_environment_add", env, ci);
            cache.remove(new NK(ciName(ci)));
        }
        boolean quotInit() { return (Long) Interp.unbox(IR.U8, exp("lean_environment_quot_init", env)) != 0; }
        void markQuotInit() { env = exp("lean_environment_mark_quot_init", env); }
        void checkName(Object n) { if (find(n) != null) throw kexObj(1, "already declared '" + nameStr(n) + "'", env, n); }
        Env copy() { Env e = new Env(env); return e; }
    }

    // =====================================================================
    // 지역 문맥 (base: Lean LocalContext, 추가분: Java)
    // =====================================================================
    static final class LDecl {
        final Object fvarId, userName, type, value; final int bi; final int idx;
        LDecl(Object id, Object un, Object t, Object v, int bi, int idx) { fvarId = id; userName = un; type = t; value = v; this.bi = bi; this.idx = idx; }
    }
    final class LCtx {
        final Object base; // Lean LocalContext 또는 null
        final HashMap<NK, LDecl> map = new HashMap<>();
        final ArrayList<LDecl> order = new ArrayList<>();
        LCtx(Object base) { this.base = base; }
        int mark() { return order.size(); }
        void reset(int m) { while (order.size() > m) { LDecl d = order.remove(order.size() - 1); map.remove(new NK(d.fvarId)); } }
        LDecl find(Object fvarId) {
            LDecl d = map.get(new NK(fvarId));
            if (d != null || base == null) return d;
            Object r = exp("lean_local_ctx_find", base, fvarId);
            if (!(r instanceof Obj.Ctor some)) return null;
            Obj.Ctor ld = (Obj.Ctor) some.get(0);
            if (ld.tag == 0) return new LDecl(ld.get(1), ld.get(2), ld.get(3), null, ld.getU8(0), Prims.idx(ld.get(0)));
            return new LDecl(ld.get(1), ld.get(2), ld.get(3), ld.get(4), 0, Prims.idx(ld.get(0)));
        }
        Object mkLocalDecl(NGen g, Object userName, Object type, int bi) {
            Object id = g.next();
            LDecl d = new LDecl(id, userName, type, null, bi, order.size());
            map.put(new NK(id), d); order.add(d);
            return mkFVar(id);
        }
        Object mkLetDecl(NGen g, Object userName, Object type, Object value) {
            Object id = g.next();
            LDecl d = new LDecl(id, userName, type, value, 0, order.size());
            map.put(new NK(id), d); order.add(d);
            return mkFVar(id);
        }
        LDecl getDecl(Object fvar) {
            LDecl d = find(get(fvar, 0));
            if (d == null) throw new KEx(new Obj.Ctor(12, new Object[]{Obj.Str.of("unknown free variable: " + nameStr(get(fvar, 0)))}, null), "unknown free variable");
            return d;
        }
        Object mkBinding(boolean lambda, List<Object> fvars, Object b, boolean removeDeadLet) {
            int n = fvars.size();
            Obj.Arr arr = new Obj.Arr(fvars.toArray(), n);
            Object r = abstractCore(b, n, arr);
            for (int i = n - 1; i >= 0; i--) {
                LDecl d = getDecl(fvars.get(i));
                Obj.Arr pre = new Obj.Arr(fvars.toArray(), i);
                if (d.value != null) {
                    if (!removeDeadLet || hasLooseBVar(r, 0)) {
                        r = mkLet(d.userName, abstractCore(d.type, i, pre), abstractCore(d.value, i, pre), r, false);
                    } else r = lowerLooseBVars(r, 1, 1);
                } else {
                    r = ExprOps.mkBinding(lambda ? LAM : PI, d.userName, abstractCore(d.type, i, pre), r, d.bi);
                }
            }
            return r;
        }
        Object mkPi(List<Object> fvars, Object b) { return mkBinding(false, fvars, b, false); }
        Object mkLambda(List<Object> fvars, Object b) { return mkBinding(true, fvars, b, false); }
        /** 오류 메시지용 Lean LocalContext */
        Object toLean() {
            Object l = base != null ? base : exp("lean_mk_empty_local_ctx", Obj.box(0));
            for (LDecl d : order) {
                if (d.value == null) l = exp("lean_local_ctx_mk_local_decl", l, d.fvarId, d.userName, d.type, (long) d.bi);
                else l = exp("lean_local_ctx_mk_let_decl", l, d.fvarId, d.userName, d.type, d.value, 0L);
            }
            return l;
        }
    }

    final class NGen {
        final Object prefix; long next = 0;
        NGen(String p) { prefix = nm(p); }
        Object next() { return nameNum(prefix, next++); }
    }

    // =====================================================================
    // 동치 관리자 (union-find)
    // =====================================================================
    static final class EquivManager {
        final ArrayList<int[]> nodes = new ArrayList<>(); // {parent, rank}
        final HashMap<EK, Integer> toNode = new HashMap<>();
        boolean useHash;
        int mkNode() { int r = nodes.size(); nodes.add(new int[]{r, 0}); return r; }
        int find(int n) { while (true) { int p = nodes.get(n)[0]; if (p == n) return p; n = p; } }
        void merge(int a, int b) {
            int r1 = find(a), r2 = find(b);
            if (r1 == r2) return;
            int[] x = nodes.get(r1), y = nodes.get(r2);
            if (x[1] < y[1]) x[0] = r2; else if (x[1] > y[1]) y[0] = r1; else { y[0] = r1; x[1]++; }
        }
        int toNode(Object e) { EK k = new EK(e); Integer r = toNode.get(k); if (r != null) return r; int n = mkNode(); toNode.put(k, n); return n; }
        boolean isEquivCore(Object a, Object b) {
            if (a == b) return true;
            if (useHash && hash(a) != hash(b)) return false;
            if (kind(a) == BVAR && kind(b) == BVAR) return Nat.eq(get(a, 0), get(b, 0));
            int r1 = find(toNode(a)), r2 = find(toNode(b));
            if (r1 == r2) return true;
            if (kind(a) != kind(b)) return false;
            boolean res = false;
            switch (kind(a)) {
                case CONST: res = nameEq(constName(a), constName(b)) && levelsEq(constLevels(a), constLevels(b)); break;
                case MVAR: case FVAR: res = nameEq(get(a, 0), get(b, 0)); break;
                case APP: res = isEquivCore(get(a, 0), get(b, 0)) && isEquivCore(get(a, 1), get(b, 1)); break;
                case LAM: case PI: res = isEquivCore(bDom(a), bDom(b)) && isEquivCore(bBody(a), bBody(b)); break;
                case SORT: res = levelEq(get(a, 0), get(b, 0)); break;
                case LIT: res = ExprOps.litEq(get(a, 0), get(b, 0)); break;
                case MDATA: res = isEquivCore(get(a, 1), get(b, 1)); break;
                case PROJ: res = isEquivCore(get(a, 2), get(b, 2)) && Nat.eq(get(a, 1), get(b, 1)); break;
                case LET: res = isEquivCore(get(a, 1), get(b, 1)) && isEquivCore(get(a, 2), get(b, 2)) && isEquivCore(get(a, 3), get(b, 3)); break;
            }
            if (res) merge(r1, r2);
            return res;
        }
        boolean isEquiv(Object a, Object b, boolean uh) { boolean s = useHash; useHash = uh; try { return isEquivCore(a, b); } finally { useHash = s; } }
        void addEquiv(Object a, Object b) { merge(toNode(a), toNode(b)); }
    }

    // =====================================================================
    // 타입 검사기
    // =====================================================================
    static final int SAFE_UNSAFE = 0, SAFE_SAFE = 1, SAFE_PARTIAL = 2;
    static final int L_FALSE = 0, L_TRUE = 1, L_UNDEF = 2;

    final class TC {
        final Env env;
        final LCtx lctx;
        final NGen ngen = new NGen("_kernel_fresh");
        final int safety;
        List<Object> lparams; // null = 검사 안 함
        final HashMap<EK, Object>[] inferCache = new HashMap[]{new HashMap<>(), new HashMap<>()};
        final HashMap<EK, Object> whnfCoreCache = new HashMap<>(), whnfCache = new HashMap<>();
        final HashSet<EK2> failure = new HashSet<>();
        final EquivManager eqv = new EquivManager();
        long steps = 0;

        TC(Env env, LCtx lctx, int safety) { this.env = env; this.lctx = lctx; this.safety = safety; }

        void checkSystem() {
            if ((++steps & 4095) == 0) {
                long d = TypeCheckerDeadline.get();
                if (d != 0 && System.currentTimeMillis() > d) throw new KEx(Obj.box(13), "(kernel) deterministic timeout");
            }
        }

        KEx funExpected(Object e) { return kexObj(5, "function expected", env.env, lctx.toLean(), e); }
        KEx typeExpected(Object e) { return kexObj(6, "type expected", env.env, lctx.toLean(), e); }
        KEx invalidProj(Object e) { return kexObj(10, "invalid projection", env.env, lctx.toLean(), e); }

        Object ensureSortCore(Object e, Object s) {
            if (kind(e) == SORT) return e;
            Object n = whnf(e);
            if (kind(n) == SORT) return n;
            throw typeExpected(s);
        }
        Object ensurePiCore(Object e, Object s) {
            if (kind(e) == PI) return e;
            Object n = whnf(e);
            if (kind(n) == PI) return n;
            throw funExpected(s);
        }
        Object ensureSort(Object e, Object s) { return ensureSortCore(e, s); }
        Object ensureType(Object e) { return ensureSort(infer(e), e); }

        void checkLevel(Object l) {
            if (lparams != null) {
                Object n2 = getUndefParam(l, lparams);
                if (n2 != null) throw kex(env.env, "invalid reference to undefined universe level parameter '" + nameStr(n2) + "'");
            }
        }
        Object inferFVar(Object e) {
            LDecl d = lctx.find(get(e, 0));
            if (d != null) return d.type;
            throw kex(env.env, "unknown free variable");
        }
        Object inferConstant(Object e, boolean inferOnly) {
            Object info = env.get(constName(e));
            List<Object> ps = toList(ciLParams(info)), ls = toList(constLevels(e));
            if (ps.size() != ls.size())
                throw kex(env.env, "incorrect number of universe levels parameters for '" + nameStr(constName(e)) + "', #" + ps.size() + " expected, #" + ls.size() + " provided");
            if (!inferOnly) {
                if (ciIsUnsafe(info) && safety != SAFE_UNSAFE)
                    throw kex(env.env, "invalid declaration, it uses unsafe declaration '" + nameStr(constName(e)) + "'");
                if (ciKind(info) == CI_DEFN && defnSafety(info) == SAFE_PARTIAL && safety == SAFE_SAFE)
                    throw kex(env.env, "invalid declaration, safe declaration must not contain partial declaration '" + nameStr(constName(e)) + "'");
                for (Object l : ls) checkLevel(l);
            }
            return instantiateTypeLParams(info, ls);
        }
        Object instantiateTypeLParams(Object info, List<Object> ls) {
            List<Object> ps = toList(ciLParams(info));
            if (ps.size() != ls.size()) throw new Interp.LeanError("#universes mismatch at instantiateTypeLevelParams");
            if (ls.isEmpty() || !hasLevelParam(ciType(info))) return ciType(info);
            return instantiateLParams(ciType(info), ps, ls);
        }
        Object instantiateValueLParams(Object info, List<Object> ls) {
            List<Object> ps = toList(ciLParams(info));
            Object v = ciValue(info);
            if (ls.isEmpty() || !hasLevelParam(v)) return v;
            return instantiateLParams(v, ps, ls);
        }
        Object inferLambda(Object e0, boolean inferOnly) {
            int m = lctx.mark();
            try {
                ArrayList<Object> fvars = new ArrayList<>();
                Object e = e0;
                while (kind(e) == LAM) {
                    Object d = instRev(bDom(e), fvars);
                    Object fv = lctx.mkLocalDecl(ngen, bName(e), d, binderInfo(e));
                    fvars.add(fv);
                    if (!inferOnly) ensureSortCore(inferTypeCore(d, inferOnly), d);
                    e = bBody(e);
                }
                Object r = inferTypeCore(instRev(e, fvars), inferOnly);
                r = cheapBetaReduce(r);
                return lctx.mkPi(fvars, r);
            } finally { lctx.reset(m); }
        }
        Object inferPi(Object e0, boolean inferOnly) {
            int m = lctx.mark();
            try {
                ArrayList<Object> fvars = new ArrayList<>(), us = new ArrayList<>();
                Object e = e0;
                while (kind(e) == PI) {
                    Object d = instRev(bDom(e), fvars);
                    Object t1 = ensureSortCore(inferTypeCore(d, inferOnly), d);
                    us.add(sortLevel(t1));
                    fvars.add(lctx.mkLocalDecl(ngen, bName(e), d, binderInfo(e)));
                    e = bBody(e);
                }
                e = instRev(e, fvars);
                Object s = ensureSortCore(inferTypeCore(e, inferOnly), e);
                Object r = sortLevel(s);
                for (int i = fvars.size() - 1; i >= 0; i--) r = mkIMax(us.get(i), r);
                return mkSort(r);
            } finally { lctx.reset(m); }
        }
        Object inferApp(Object e, boolean inferOnly) {
            if (!inferOnly) {
                Object fType = ensurePiCore(inferTypeCore(appFn(e), inferOnly), e);
                Object aType = inferTypeCore(appArg(e), inferOnly);
                Object dType = bDom(fType);
                if (!isDefEq(aType, dType)) throw kexObj(9, "application type mismatch", env.env, lctx.toLean(), e, fType, aType);
                return inst1(bBody(fType), appArg(e));
            }
            ArrayList<Object> args = getAppArgs(e);
            Object f = getAppFn(e);
            Object fType = inferTypeCore(f, true);
            int j = 0, n = args.size();
            for (int i = 0; i < n; i++) {
                if (kind(fType) == PI) fType = bBody(fType);
                else {
                    fType = instRev(fType, args, j, i - j);
                    fType = ensurePiCore(fType, e);
                    fType = bBody(fType);
                    j = i;
                }
            }
            return instRev(fType, args, j, n - j);
        }
        void markUsed(int n, List<Object> fvars, Object b, boolean[] used) {
            if (!hasFVar(b)) return;
            Set<Object> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            ArrayDeque<Object> st = new ArrayDeque<>(); st.push(b);
            while (!st.isEmpty()) {
                Object x = st.pop();
                if (!hasFVar(x) || !seen.add(x)) continue;
                if (kind(x) == FVAR) {
                    for (int i = 0; i < n; i++) if (nameEq(get(fvars.get(i), 0), get(x, 0))) { used[i] = true; break; }
                    continue;
                }
                pushKids(x, st);
            }
        }
        Object inferLet(Object e0, boolean inferOnly) {
            int m = lctx.mark();
            try {
                ArrayList<Object> fvars = new ArrayList<>(), vals = new ArrayList<>();
                Object e = e0;
                while (kind(e) == LET) {
                    Object type = instRev(get(e, 1), fvars), val = instRev(get(e, 2), fvars);
                    Object fv = lctx.mkLetDecl(ngen, get(e, 0), type, val);
                    fvars.add(fv); vals.add(val);
                    if (!inferOnly) {
                        ensureSortCore(inferTypeCore(type, inferOnly), type);
                        Object vt = inferTypeCore(val, inferOnly);
                        if (!isDefEq(vt, type)) throw kexObj(7, "let type mismatch", env.env, lctx.toLean(), get(e, 0), vt, type);
                    }
                    e = get(e, 3);
                }
                Object r = inferTypeCore(instRev(e, fvars), inferOnly);
                r = cheapBetaReduce(r);
                boolean[] used = new boolean[fvars.size()];
                markUsed(fvars.size(), fvars, r, used);
                for (int i = fvars.size() - 1; i >= 0; i--) if (used[i]) markUsed(i, fvars, vals.get(i), used);
                ArrayList<Object> uf = new ArrayList<>();
                for (int i = 0; i < fvars.size(); i++) if (used[i]) uf.add(fvars.get(i));
                return lctx.mkPi(uf, r);
            } finally { lctx.reset(m); }
        }
        Object inferProj(Object e, boolean inferOnly) {
            Object type = whnf(inferTypeCore(get(e, 2), inferOnly));
            if (!(get(e, 1) instanceof Long)) throw invalidProj(e);
            int idx = (int) (long) (Long) get(e, 1);
            ArrayList<Object> args = getAppArgs(type);
            Object Ic = getAppFn(type);
            if (kind(Ic) != CONST) throw invalidProj(e);
            Object In = constName(Ic);
            if (!nameEq(In, get(e, 0))) throw invalidProj(e);
            Object Iinfo = env.get(In);
            if (ciKind(Iinfo) != CI_INDUCT) throw invalidProj(e);
            if (length(indCtors(Iinfo)) != 1 || args.size() != indNParams(Iinfo) + indNIndices(Iinfo)) throw invalidProj(e);
            Object cinfo = env.get(((Obj.Ctor) indCtors(Iinfo)).get(0));
            Object r = instantiateTypeLParams(cinfo, toList(constLevels(Ic)));
            for (int i = 0; i < indNParams(Iinfo); i++) {
                r = whnf(r);
                if (kind(r) != PI) throw invalidProj(e);
                r = inst1(bBody(r), args.get(i));
            }
            boolean isPropType = isProp(type);
            for (int i = 0; i < idx; i++) {
                r = whnf(r);
                if (kind(r) != PI) throw invalidProj(e);
                if (hasLooseBVars(bBody(r))) {
                    if (isPropType && !isProp(bDom(r))) throw invalidProj(e);
                    r = inst1(bBody(r), mkProj(In, Obj.box(i), get(e, 2)));
                } else r = bBody(r);
            }
            r = whnf(r);
            if (kind(r) != PI) throw invalidProj(e);
            r = bDom(r);
            if (isPropType && !isProp(r)) throw invalidProj(e);
            return r;
        }
        Object litType(Object e) { return isNatLit(e) ? mkConstN("Nat", Obj.box(0)) : mkConstN("String", Obj.box(0)); }

        Object inferTypeCore(Object e, boolean inferOnly) {
            if (kind(e) == BVAR) throw kex(env.env, "type checker does not support loose bound variables, replace them with free variables before invoking it");
            checkSystem();
            HashMap<EK, Object> cache = inferCache[inferOnly ? 1 : 0];
            EK key = new EK(e);
            Object c = cache.get(key);
            if (c != null) return c;
            Object r;
            switch (kind(e)) {
                case LIT: r = litType(e); break;
                case MDATA: r = inferTypeCore(get(e, 1), inferOnly); break;
                case PROJ: r = inferProj(e, inferOnly); break;
                case FVAR: r = inferFVar(e); break;
                case MVAR: throw kex(env.env, "kernel type checker does not support meta variables");
                case SORT: if (!inferOnly) checkLevel(sortLevel(e)); r = mkSort(mkLevelSucc(sortLevel(e))); break;
                case CONST: r = inferConstant(e, inferOnly); break;
                case LAM: r = inferLambda(e, inferOnly); break;
                case PI: r = inferPi(e, inferOnly); break;
                case APP: r = inferApp(e, inferOnly); break;
                case LET: r = inferLet(e, inferOnly); break;
                default: throw new IllegalStateException();
            }
            cache.put(key, r);
            return r;
        }
        Object infer(Object e) { return inferTypeCore(e, true); }
        Object check(Object e, List<Object> lps) { List<Object> s = lparams; lparams = lps; try { return inferTypeCore(e, false); } finally { lparams = s; } }
        boolean isProp(Object e) { return exprEq(whnf(infer(e)), mkProp(), false); }

        // ---------- 축약 ----------
        Object reduceRecursor(Object e, boolean cheapRec, boolean cheapProj) {
            if (env.quotInit()) { Object r = quotReduceRec(e); if (r != null) return r; }
            return inductiveReduceRec(e, cheapRec, cheapProj);
        }
        Object quotReduceRec(Object e) {
            Object fn = getAppFn(e);
            if (kind(fn) != CONST) return null;
            int mkPos, argPos;
            if (nameEq(constName(fn), nm("Quot.lift"))) { mkPos = 5; argPos = 3; }
            else if (nameEq(constName(fn), nm("Quot.ind"))) { mkPos = 4; argPos = 3; }
            else return null;
            ArrayList<Object> args = getAppArgs(e);
            if (args.size() <= mkPos) return null;
            Object mk = whnf(args.get(mkPos));
            Object mkFn = getAppFn(mk);
            if (kind(mkFn) != CONST || !nameEq(constName(mkFn), nm("Quot.mk")) || getAppNumArgs(mk) != 3) return null;
            Object r = mkApp(args.get(argPos), appArg(mk));
            int elimArity = mkPos + 1;
            if (args.size() > elimArity) r = mkAppN(r, args, elimArity, args.size() - elimArity);
            return r;
        }
        Object rw(Object e, boolean cheapRec, boolean cheapProj) { return cheapRec ? whnfCore(e, cheapRec, cheapProj) : whnf(e); }
        Object inductiveReduceRec(Object e, boolean cheapRec, boolean cheapProj) {
            Object recFn = getAppFn(e);
            if (kind(recFn) != CONST) return null;
            Object recInfo = env.find(constName(recFn));
            if (recInfo == null || ciKind(recInfo) != CI_REC) return null;
            ArrayList<Object> recArgs = getAppArgs(e);
            int majorIdx = recMajorIdx(recInfo);
            if (majorIdx >= recArgs.size()) return null;
            Object major = recArgs.get(majorIdx);
            if (recK(recInfo)) major = toCnstrWhenK(recInfo, major, cheapRec, cheapProj);
            major = rw(major, cheapRec, cheapProj);
            if (isNatLit(major)) major = natLitToConstructor(major);
            else if (isStrLit(major)) major = stringLitToConstructor(major);
            else major = toCnstrWhenStructure(recMajorInduct(recInfo), major, cheapRec, cheapProj);
            Object rule = getRecRuleFor(recInfo, major);
            if (rule == null) return null;
            ArrayList<Object> majorArgs = getAppArgs(major);
            int nfields = Prims.idx(((Obj.Ctor) rule).get(1));
            if (nfields > majorArgs.size()) return null;
            if (length(constLevels(recFn)) != length(ciLParams(recInfo))) return null;
            Object rhs = instantiateLParams(((Obj.Ctor) rule).get(2), toList(ciLParams(recInfo)), toList(constLevels(recFn)));
            rhs = mkAppN(rhs, recArgs, 0, recNParams(recInfo) + recNMotives(recInfo) + recNMinors(recInfo));
            int np = majorArgs.size() - nfields;
            rhs = mkAppN(rhs, majorArgs, np, nfields);
            if (recArgs.size() > majorIdx + 1) rhs = mkAppN(rhs, recArgs, majorIdx + 1, recArgs.size() - majorIdx - 1);
            return rhs;
        }
        Object getRecRuleFor(Object recInfo, Object major) {
            Object fn = getAppFn(major);
            if (kind(fn) != CONST) return null;
            for (Object rule : toList(recRules(recInfo))) if (nameEq(((Obj.Ctor) rule).get(0), constName(fn))) return rule;
            return null;
        }
        Object toCnstrWhenK(Object rval, Object e, boolean cr, boolean cp) {
            Object appType = rw(infer(e), cr, cp);
            Object I0 = getAppFn(appType);
            if (kind(I0) != CONST || !nameEq(constName(I0), recMajorInduct(rval))) return e;
            if (hasExprMVar(appType)) {
                ArrayList<Object> as = getAppArgs(appType);
                for (int i = recNParams(rval); i < as.size(); i++) if (hasExprMVar(as.get(i))) return e;
            }
            Object nc = mkNullaryCnstr(appType, recNParams(rval));
            if (nc == null) return e;
            Object nt = infer(nc);
            if (!isDefEq(appType, nt)) return e;
            return nc;
        }
        Object mkNullaryCnstr(Object type, int nparams) {
            ArrayList<Object> args = getAppArgs(type);
            Object d = getAppFn(type);
            if (kind(d) != CONST) return null;
            Object cn = firstCnstr(constName(d));
            if (cn == null) return null;
            return mkAppN(mkConst(cn, constLevels(d)), args, 0, Math.min(nparams, args.size()));
        }
        Object firstCnstr(Object dn) {
            Object info = env.get(dn);
            if (ciKind(info) != CI_INDUCT) return null;
            Object cs = indCtors(info);
            return cs instanceof Obj.Ctor c ? c.get(0) : null;
        }
        Object toCnstrWhenStructure(Object inductName, Object e, boolean cr, boolean cp) {
            if (!isStructureLike(env, inductName) || isConstructorApp(e)) return e;
            Object eType = rw(infer(e), cr, cp);
            if (!isConstOf(getAppFn(eType), inductName)) return e;
            if (exprEq(rw(infer(eType), cr, cp), mkProp(), false)) return e;
            return expandEtaStruct(eType, e);
        }
        boolean isConstructorApp(Object e) {
            Object fn = getAppFn(e);
            if (kind(fn) != CONST) return false;
            Object info = env.find(constName(fn));
            return info != null && ciKind(info) == CI_CTOR;
        }
        Object expandEtaStruct(Object eType, Object e) {
            ArrayList<Object> args = getAppArgs(eType);
            Object Ic = getAppFn(eType);
            if (kind(Ic) != CONST) return e;
            Object cn = firstCnstr(constName(Ic));
            if (cn == null) return e;
            Object cval = env.get(cn);
            Object result = mkAppN(mkConst(cn, constLevels(Ic)), args, 0, Math.min(ctorNParams(cval), args.size()));
            for (int i = 0; i < ctorNFields(cval); i++) result = mkApp(result, mkProj(constName(Ic), Obj.box(i), e));
            return result;
        }
        Object natLitToConstructor(Object e) {
            Object v = litVal(e);
            if (Nat.eq(v, 0L)) return mkConstN("Nat.zero", Obj.box(0));
            return mkApp(mkConstN("Nat.succ", Obj.box(0)), mkNatLit(Nat.sub(v, 1L)));
        }
        Object stringLitToConstructor(Object e) {
            String s = litVal(e).toString();
            Object charT = mkConstN("Char", Obj.box(0));
            Object lz = list(List.of(levelZero()));
            Object nil = mkApp(mkConstN("List.nil", lz), charT), consC = mkApp(mkConstN("List.cons", lz), charT), ofNat = mkConstN("Char.ofNat", Obj.box(0));
            int[] cps = s.codePoints().toArray();
            Object r = nil;
            for (int i = cps.length - 1; i >= 0; i--) r = mkApp(mkApp(consC, mkApp(ofNat, mkNatLit(Obj.box(cps[i])))), r);
            return mkApp(mkConstN("String.mk", Obj.box(0)), r);
        }

        Object whnfFVar(Object e, boolean cr, boolean cp) {
            LDecl d = lctx.find(get(e, 0));
            if (d != null && d.value != null) return whnfCore(d.value, cr, cp);
            return e;
        }
        Object reduceProjCore(Object c, int idx) {
            if (isStrLit(c)) c = stringLitToConstructor(c);
            ArrayList<Object> args = getAppArgs(c);
            Object mk = getAppFn(c);
            if (kind(mk) != CONST) return null;
            Object info = env.find(constName(mk));
            if (info == null || ciKind(info) != CI_CTOR) return null;
            int np = ctorNParams(info);
            return np + idx < args.size() ? args.get(np + idx) : null;
        }
        Object reduceProj(Object e, boolean cr, boolean cp) {
            if (!(get(e, 1) instanceof Long)) return null;
            int idx = (int) (long) (Long) get(e, 1);
            Object c = cp ? whnfCore(get(e, 2), cr, cp) : whnf(get(e, 2));
            return reduceProjCore(c, idx);
        }
        boolean isLetFVar(Object e) { LDecl d = lctx.find(get(e, 0)); return d != null && d.value != null; }

        Object whnfCore(Object e) { return whnfCore(e, false, false); }
        Object whnfCore(Object e, boolean cr, boolean cp) {
            checkSystem();
            switch (kind(e)) {
                case BVAR: case SORT: case MVAR: case PI: case CONST: case LAM: case LIT: return e;
                case MDATA: return whnfCore(get(e, 1), cr, cp);
                case FVAR: if (!isLetFVar(e)) return e; break;
            }
            EK key = new EK(e);
            Object c = whnfCoreCache.get(key);
            if (c != null) return c;
            Object r;
            switch (kind(e)) {
                case FVAR: return whnfFVar(e, cr, cp);
                case PROJ: { Object m = reduceProj(e, cr, cp); r = m != null ? whnfCore(m, cr, cp) : e; break; }
                case APP: {
                    ArrayList<Object> rev = new ArrayList<>();
                    Object f0 = e; while (kind(f0) == APP) { rev.add(get(f0, 1)); f0 = get(f0, 0); }
                    Object f = whnfCore(f0, cr, cp);
                    int n = rev.size();
                    if (kind(f) == LAM) {
                        int m = 1;
                        while (kind(bBody(f)) == LAM && m < n) { f = bBody(f); m++; }
                        // instantiate(binding_body(f), m, args.data() + (n - m)) : rev args 의 끝 m 개
                        Object[] sub = new Object[m];
                        for (int i = 0; i < m; i++) sub[i] = rev.get(n - m + i);
                        Object body = instantiate(bBody(f), sub, 0, m, false);
                        Object app = body;
                        for (int i = n - m - 1; i >= 0; i--) app = mkApp(app, rev.get(i));
                        r = whnfCore(app, cr, cp);
                    } else if (f == f0) {
                        Object rr = reduceRecursor(e, cr, cp);
                        if (rr != null) return whnfCore(rr, cr, cp);
                        return e;
                    } else {
                        Object app = f;
                        for (int i = n - 1; i >= 0; i--) app = mkApp(app, rev.get(i));
                        r = whnfCore(app, cr, cp);
                    }
                    break;
                }
                case LET: r = whnfCore(inst1(get(e, 3), get(e, 2)), cr, cp); break;
                default: return e;
            }
            if (!cr && !cp) whnfCoreCache.put(key, r);
            return r;
        }
        Object isDelta(Object e) {
            Object f = getAppFn(e);
            if (kind(f) == CONST) {
                Object info = env.find(constName(f));
                if (info != null && ciHasValue(info)) return info;
            }
            return null;
        }
        Object unfoldDefinitionCore(Object e) {
            if (kind(e) == CONST) {
                Object d = isDelta(e);
                if (d != null && length(constLevels(e)) == length(ciLParams(d))) return instantiateValueLParams(d, toList(constLevels(e)));
            }
            return null;
        }
        Object unfoldDefinition(Object e) {
            if (kind(e) == APP) {
                Object f = unfoldDefinitionCore(getAppFn(e));
                if (f == null) return null;
                return mkAppN(f, getAppArgs(e));
            }
            return unfoldDefinitionCore(e);
        }
        Object reduceNative(Object e) {
            if (kind(e) != APP) return null;
            Object arg = appArg(e);
            if (kind(arg) != CONST) return null;
            Object fn = appFn(e);
            boolean isBool = isConstOf(fn, nm("Lean.reduceBool")), isNat = isConstOf(fn, nm("Lean.reduceNat"));
            if (!isBool && !isNat) return null;
            Object v = evalNative(env.env, constName(arg));
            if (isBool) {
                if (!(v instanceof Long)) throw kex(env.env, "type checker failure, unexpected result value for 'Lean.reduceBool'");
                return mkConstN((Long) v == 0 ? "Bool.false" : "Bool.true", Obj.box(0));
            }
            if (v instanceof Long || v instanceof Obj.Big) return mkNatLit(v);
            throw kex(env.env, "type checker failure, unexpected result value for 'Lean.reduceNat'");
        }
        boolean isNatLitExt(Object e) { return isConstOf(e, nm("Nat.zero")) || isNatLit(e); }
        Object natVal(Object e) { return isConstOf(e, nm("Nat.zero")) ? Obj.box(0) : litVal(e); }
        Object reduceBinNatOp(String op, Object e) {
            Object a1 = whnf(appArg(appFn(e)));
            if (!isNatLitExt(a1)) return null;
            Object a2 = whnf(appArg(e));
            if (!isNatLitExt(a2)) return null;
            Object v1 = natVal(a1), v2 = natVal(a2), r;
            BigInteger b1 = Nat.big(v1), b2 = Nat.big(v2);
            switch (op) {
                case "add": r = Nat.add(v1, v2); break;
                case "sub": r = Nat.sub(v1, v2); break;
                case "mul": r = Nat.mul(v1, v2); break;
                case "div": r = Nat.div(v1, v2); break;
                case "mod": r = Nat.mod(v1, v2); break;
                case "gcd": r = Nat.of(b1.gcd(b2)); break;
                case "land": r = Nat.of(b1.and(b2)); break;
                case "lor": r = Nat.of(b1.or(b2)); break;
                case "xor": r = Nat.of(b1.xor(b2)); break;
                case "shiftLeft": if (b2.bitLength() > 31) return null; r = Nat.of(b1.shiftLeft(b2.intValue())); break;
                case "shiftRight": r = b2.bitLength() > 31 ? Obj.box(0) : Nat.of(b1.shiftRight(b2.intValue())); break;
                case "beq": return mkConstN(b1.equals(b2) ? "Bool.true" : "Bool.false", Obj.box(0));
                case "ble": return mkConstN(b1.compareTo(b2) <= 0 ? "Bool.true" : "Bool.false", Obj.box(0));
                default: return null;
            }
            return mkNatLit(r);
        }
        Object reducePow(Object e) {
            Object a1 = whnf(appArg(appFn(e)));
            Object a2 = whnf(appArg(e));
            if (!isNatLitExt(a2)) return null;
            Object v1 = natVal(a1), v2 = natVal(a2);   // C++ 와 동일: arg1 검사 없음
            if (Nat.cmp(v2, (long) (1 << 24)) > 0) return null;
            return mkNatLit(Nat.of(Nat.big(v1).pow(Nat.big(v2).intValue())));
        }
        static final String[] BIN = {"add", "sub", "mul", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor", "shiftLeft", "shiftRight"};
        Object reduceNat(Object e) {
            if (hasFVar(e)) return null;
            int nargs = getAppNumArgs(e);
            if (nargs == 1) {
                Object f = appFn(e);
                if (isConstOf(f, nm("Nat.succ")) && length(constLevels(f)) == 0) {
                    Object a = whnf(appArg(e));
                    if (!isNatLitExt(a)) return null;
                    return mkNatLit(Nat.add(natVal(a), 1L));
                }
            } else if (nargs == 2) {
                Object f = appFn(appFn(e));
                if (kind(f) != CONST || length(constLevels(f)) != 0) return null;
                Object n = constName(f);
                if (nameEq(n, nm("Nat.pow"))) return reducePow(e);
                for (String op : BIN) if (nameEq(n, nm("Nat." + op))) return reduceBinNatOp(op, e);
            }
            return null;
        }
        Object whnf(Object e) {
            switch (kind(e)) {
                case BVAR: case SORT: case MVAR: case PI: case LIT: return e;
                case MDATA: return whnf(get(e, 1));
                case FVAR: if (!isLetFVar(e)) return e; break;
            }
            EK key = new EK(e);
            Object c = whnfCache.get(key);
            if (c != null) return c;
            Object t = e;
            while (true) {
                Object t1 = whnfCore(t);
                Object v = reduceNative(t1);
                if (v != null) { whnfCache.put(key, v); return v; }
                v = reduceNat(t1);
                if (v != null) { whnfCache.put(key, v); return v; }
                Object nt = unfoldDefinition(t1);
                if (nt != null) t = nt;
                else { whnfCache.put(key, t1); return t1; }
            }
        }

        // ---------- 정의상 동등성 ----------
        boolean isDefEqBinding(Object t, Object s) {
            int m = lctx.mark();
            try {
                int k = kind(t);
                ArrayList<Object> subst = new ArrayList<>();
                do {
                    Object varSType = null;
                    if (!exprEq(bDom(t), bDom(s), false)) {
                        varSType = instRev(bDom(s), subst);
                        Object varTType = instRev(bDom(t), subst);
                        if (!isDefEq(varTType, varSType)) return false;
                    }
                    if (hasLooseBVars(bBody(t)) || hasLooseBVars(bBody(s))) {
                        if (varSType == null) varSType = instRev(bDom(s), subst);
                        subst.add(lctx.mkLocalDecl(ngen, bName(s), varSType, binderInfo(s)));
                    } else subst.add(mkConstN("dontcare", Obj.box(0)));
                    t = bBody(t); s = bBody(s);
                } while (kind(t) == k && kind(s) == k);
                return isDefEq(instRev(t, subst), instRev(s, subst));
            } finally { lctx.reset(m); }
        }
        boolean isDefEqLevel(Object a, Object b) { return isEquivalent(a, b); }
        boolean isDefEqLevels(Object a, Object b) {
            while (a instanceof Obj.Ctor x && b instanceof Obj.Ctor y) { if (!isDefEqLevel(x.get(0), y.get(0))) return false; a = x.get(1); b = y.get(1); }
            return a instanceof Long && b instanceof Long;
        }
        int quickIsDefEq(Object t, Object s, boolean useHash) {
            if (eqv.isEquiv(t, s, useHash)) return L_TRUE;
            if (kind(t) == kind(s)) {
                switch (kind(t)) {
                    case LAM: case PI: return isDefEqBinding(t, s) ? L_TRUE : L_FALSE;
                    case SORT: return isDefEqLevel(sortLevel(t), sortLevel(s)) ? L_TRUE : L_FALSE;
                    case MDATA: return isDefEq(get(t, 1), get(s, 1)) ? L_TRUE : L_FALSE;
                    case LIT: return ExprOps.litEq(get(t, 0), get(s, 0)) ? L_TRUE : L_FALSE;
                }
            }
            return L_UNDEF;
        }
        boolean isDefEqArgs(Object t, Object s) {
            while (kind(t) == APP && kind(s) == APP) {
                if (!isDefEq(appArg(t), appArg(s))) return false;
                t = appFn(t); s = appFn(s);
            }
            return kind(t) != APP && kind(s) != APP;
        }
        boolean tryEtaExpansionCore(Object t, Object s) {
            if (kind(t) == LAM && kind(s) != LAM) {
                Object sType = whnf(infer(s));
                if (kind(sType) != PI) return false;
                Object newS = ExprOps.mkBinding(LAM, bName(sType), bDom(sType), mkApp(s, mkBVar(0)), binderInfo(sType));
                return isDefEq(t, newS);
            }
            return false;
        }
        boolean tryEtaExpansion(Object t, Object s) { return tryEtaExpansionCore(t, s) || tryEtaExpansionCore(s, t); }
        boolean tryEtaStructCore(Object t, Object s) {
            Object f = getAppFn(s);
            if (kind(f) != CONST) return false;
            Object finfo = env.find(constName(f));
            if (finfo == null || ciKind(finfo) != CI_CTOR) return false;
            if (getAppNumArgs(s) != ctorNParams(finfo) + ctorNFields(finfo)) return false;
            if (!isStructureLike(env, ctorInduct(finfo))) return false;
            if (!isDefEq(infer(t), infer(s))) return false;
            ArrayList<Object> sArgs = getAppArgs(s);
            for (int i = ctorNParams(finfo); i < sArgs.size(); i++) {
                Object proj = mkProj(ctorInduct(finfo), Obj.box(i - ctorNParams(finfo)), t);
                if (!isDefEq(proj, sArgs.get(i))) return false;
            }
            return true;
        }
        boolean tryEtaStruct(Object t, Object s) { return tryEtaStructCore(t, s) || tryEtaStructCore(s, t); }
        boolean isDefEqApp(Object t, Object s) {
            if (kind(t) == APP && kind(s) == APP) {
                ArrayList<Object> ta = getAppArgs(t), sa = getAppArgs(s);
                if (isDefEq(getAppFn(t), getAppFn(s)) && ta.size() == sa.size()) {
                    int i = 0;
                    for (; i < ta.size(); i++) if (!isDefEq(ta.get(i), sa.get(i))) break;
                    if (i == ta.size()) return true;
                }
            }
            return false;
        }
        int isDefEqProofIrrel(Object t, Object s) {
            Object tType = infer(t);
            if (!isProp(tType)) return L_UNDEF;
            Object sType = infer(s);
            return isDefEq(tType, sType) ? L_TRUE : L_FALSE;
        }
        boolean failedBefore(Object t, Object s) {
            long ht = hash(t), hs = hash(s);
            if (ht < hs) return failure.contains(new EK2(t, s));
            if (ht > hs) return failure.contains(new EK2(s, t));
            return failure.contains(new EK2(t, s)) || failure.contains(new EK2(s, t));
        }
        void cacheFailure(Object t, Object s) { if (hash(t) <= hash(s)) failure.add(new EK2(t, s)); else failure.add(new EK2(s, t)); }
        Object tryUnfoldProjApp(Object e) {
            Object f = getAppFn(e);
            if (kind(f) == PROJ) { Object n = whnfCore(e); return !exprEq(n, e, false) ? n : null; }
            return null;
        }
        static final int CONTINUE = 0, DEF_UNKNOWN = 1, DEF_EQUAL = 2, DEF_DIFF = 3;
        int compareHints(Object h1, Object h2) {
            int k1 = hintKind(h1), k2 = hintKind(h2);
            if (k1 == k2) {
                if (k1 == 2) { long a = hintHeight(h1), b = hintHeight(h2); return a == b ? 0 : a > b ? -1 : 1; }
                return 0;
            }
            if (k1 == 0) return 1;
            if (k2 == 0) return -1;
            if (k1 == 1) return -1;
            if (k2 == 1) return 1;
            return 0;
        }
        Object[] tn = new Object[2];
        int lazyDeltaReductionStep() {
            Object t = tn[0], s = tn[1];
            Object dt = isDelta(t), ds = isDelta(s);
            if (dt == null && ds == null) return DEF_UNKNOWN;
            else if (dt != null && ds == null) {
                Object sn = tryUnfoldProjApp(s);
                if (sn != null) s = sn; else t = whnfCore(unfoldDefinition(t), false, true);
            } else if (dt == null) {
                Object tnn = tryUnfoldProjApp(t);
                if (tnn != null) t = tnn; else s = whnfCore(unfoldDefinition(s), false, true);
            } else {
                int c = compareHints(ciHints(dt), ciHints(ds));
                if (c < 0) t = whnfCore(unfoldDefinition(t), false, true);
                else if (c > 0) s = whnfCore(unfoldDefinition(s), false, true);
                else {
                    if (kind(t) == APP && kind(s) == APP && nameEq(ciName(dt), ciName(ds)) && hintKind(ciHints(dt)) == 2) {
                        if (!failedBefore(t, s)) {
                            if (isDefEqLevels(constLevels(getAppFn(t)), constLevels(getAppFn(s))) && isDefEqArgs(t, s)) { tn[0] = t; tn[1] = s; return DEF_EQUAL; }
                            cacheFailure(t, s);
                        }
                    }
                    t = whnfCore(unfoldDefinition(t), false, true);
                    s = whnfCore(unfoldDefinition(s), false, true);
                }
            }
            tn[0] = t; tn[1] = s;
            switch (quickIsDefEq(t, s, true)) {
                case L_TRUE: return DEF_EQUAL;
                case L_FALSE: return DEF_DIFF;
                default: return CONTINUE;
            }
        }
        boolean isNatZero(Object t) { return isConstOf(t, nm("Nat.zero")) || (isNatLit(t) && Nat.eq(litVal(t), 0L)); }
        Object isNatSucc(Object t) {
            if (isNatLit(t)) { Object v = litVal(t); if (!Nat.eq(v, 0L)) return mkNatLit(Nat.sub(v, 1L)); }
            if (isConstOf(getAppFn(t), nm("Nat.succ")) && getAppNumArgs(t) == 1) return appArg(t);
            return null;
        }
        int isDefEqOffset(Object t, Object s) {
            if (isNatZero(t) && isNatZero(s)) return L_TRUE;
            Object pt = isNatSucc(t), ps = isNatSucc(s);
            if (pt != null && ps != null) return isDefEqCore(pt, ps) ? L_TRUE : L_FALSE;
            return L_UNDEF;
        }
        int lazyDeltaReduction(Object[] ts) {
            while (true) {
                Object t = ts[0], s = ts[1];
                int r = isDefEqOffset(t, s);
                if (r != L_UNDEF) return r;
                if (!hasFVar(t) && !hasFVar(s)) {
                    Object tv = reduceNat(t);
                    if (tv != null) return isDefEqCore(tv, s) ? L_TRUE : L_FALSE;
                    Object sv = reduceNat(s);
                    if (sv != null) return isDefEqCore(t, sv) ? L_TRUE : L_FALSE;
                }
                Object tv = reduceNative(t);
                if (tv != null) return isDefEqCore(tv, s) ? L_TRUE : L_FALSE;
                Object sv = reduceNative(s);
                if (sv != null) return isDefEqCore(t, sv) ? L_TRUE : L_FALSE;
                Object[] save = tn; tn = ts;
                int st;
                try { st = lazyDeltaReductionStep(); } finally { tn = save; }
                switch (st) {
                    case DEF_UNKNOWN: return L_UNDEF;
                    case DEF_EQUAL: return L_TRUE;
                    case DEF_DIFF: return L_FALSE;
                }
            }
        }
        boolean lazyDeltaProjReduction(Object[] ts, Object idx) {
            while (true) {
                Object[] save = tn; tn = ts;
                int st;
                try { st = lazyDeltaReductionStep(); } finally { tn = save; }
                switch (st) {
                    case CONTINUE: break;
                    case DEF_EQUAL: return true;
                    default:
                        if (idx instanceof Long li) {
                            Object t = reduceProjCore(ts[0], (int) (long) li);
                            if (t != null) { Object s = reduceProjCore(ts[1], (int) (long) li); if (s != null) return isDefEqCore(t, s); }
                        }
                        return isDefEqCore(ts[0], ts[1]);
                }
            }
        }
        int tryStringLitExpansionCore(Object t, Object s) {
            if (isStrLit(t) && kind(s) == APP && isConstOf(appFn(s), nm("String.mk"))) return isDefEqCore(stringLitToConstructor(t), s) ? L_TRUE : L_FALSE;
            return L_UNDEF;
        }
        int tryStringLitExpansion(Object t, Object s) { int r = tryStringLitExpansionCore(t, s); if (r != L_UNDEF) return r; return tryStringLitExpansionCore(s, t); }
        boolean isDefEqUnitLike(Object t, Object s) {
            Object tType = whnf(infer(t));
            Object I0 = getAppFn(tType);
            if (kind(I0) != CONST || !isStructureLike(env, constName(I0))) return false;
            Object cn = ((Obj.Ctor) indCtors(env.get(constName(I0)))).get(0);
            if (ctorNFields(env.get(cn)) != 0) return false;
            return isDefEqCore(tType, infer(s));
        }
        boolean isDefEqCore(Object t, Object s) {
            checkSystem();
            int r = quickIsDefEq(t, s, true);
            if (r != L_UNDEF) return r == L_TRUE;
            if (!hasFVar(t) && isConstOf(s, nm("Bool.true"))) {
                if (isConstOf(whnf(t), nm("Bool.true"))) return true;
            }
            Object tn0 = whnfCore(t, false, true), sn0 = whnfCore(s, false, true);
            if (tn0 != t || sn0 != s) {
                r = quickIsDefEq(tn0, sn0, true);
                if (r != L_UNDEF) return r == L_TRUE;
            }
            r = isDefEqProofIrrel(tn0, sn0);
            if (r != L_UNDEF) return r == L_TRUE;
            Object[] ts = {tn0, sn0};
            r = lazyDeltaReduction(ts);
            if (r != L_UNDEF) return r == L_TRUE;
            Object tN = ts[0], sN = ts[1];
            if (kind(tN) == CONST && kind(sN) == CONST && nameEq(constName(tN), constName(sN)) && isDefEqLevels(constLevels(tN), constLevels(sN))) return true;
            if (kind(tN) == FVAR && kind(sN) == FVAR && nameEq(get(tN, 0), get(sN, 0))) return true;
            if (kind(tN) == PROJ && kind(sN) == PROJ && Nat.eq(get(tN, 1), get(sN, 1))) {
                Object[] cs = {get(tN, 2), get(sN, 2)};
                if (lazyDeltaProjReduction(cs, get(tN, 1))) return true;
            }
            Object tnn = whnfCore(tN), snn = whnfCore(sN);
            if (tnn != tN || snn != sN) return isDefEqCore(tnn, snn);
            if (isDefEqApp(tN, sN)) return true;
            if (tryEtaExpansion(tN, sN)) return true;
            if (tryEtaStruct(tN, sN)) return true;
            r = tryStringLitExpansion(tN, sN);
            if (r != L_UNDEF) return r == L_TRUE;
            return isDefEqUnitLike(tN, sN);
        }
        boolean isDefEq(Object t, Object s) {
            boolean r = isDefEqCore(t, s);
            if (r) eqv.addEquiv(t, s);
            return r;
        }
    }

    static void pushKids(Object x, ArrayDeque<Object> st) {
        switch (kind(x)) {
            case APP: st.push(get(x, 1)); st.push(get(x, 0)); break;
            case LAM: case PI: st.push(get(x, 2)); st.push(get(x, 1)); break;
            case LET: st.push(get(x, 3)); st.push(get(x, 2)); st.push(get(x, 1)); break;
            case MDATA: st.push(get(x, 1)); break;
            case PROJ: st.push(get(x, 2)); break;
        }
    }

    static Object cheapBetaReduce(Object e) {
        if (kind(e) != APP) return e;
        Object fn = getAppFn(e);
        if (kind(fn) != LAM) return e;
        ArrayList<Object> args = getAppArgs(e);
        int i = 0;
        while (kind(fn) == LAM && i < args.size()) { i++; fn = bBody(fn); }
        if (!hasLooseBVars(fn)) return mkAppN(fn, args, i, args.size() - i);
        if (kind(fn) == BVAR) {
            int k = (int) (long) (Long) get(fn, 0);
            return mkAppN(args.get(i - k - 1), args, i, args.size() - i);
        }
        return e;
    }

    boolean isStructureLike(Env env, Object n) {
        Object info = env.get(n);
        if (ciKind(info) != CI_INDUCT) return false;
        return length(indCtors(info)) == 1 && indNIndices(info) == 0 && !indIsRec(info);
    }

    /** Lean.reduceBool/reduceNat 용 상수 평가 */
    Object evalNative(Object env, Object n) {
        Object r = I.prims.table.get("lean_eval_const").apply(new Object[]{env, Obj.box(0), n});
        Obj.Ctor c = (Obj.Ctor) r;
        if (c.tag == 0) throw kex(env, "failed to evaluate '" + nameStr(n) + "': " + c.get(0));
        Object v = c.get(0);
        return v;
    }

    static final class TypeCheckerDeadline {
        static final ThreadLocal<long[]> T = ThreadLocal.withInitial(() -> new long[]{0});
        static long get() { return T.get()[0]; }
    }

    // =====================================================================
    // 선언 추가 (environment.cpp)
    // =====================================================================
    static boolean hasMetavar(Object e) { return hasMVar(e); }
    void checkNoMetavarNoFVar(Env env, Object n, Object e) {
        if (hasMetavar(e)) throw kexObj(3, "declaration has metavariables '" + nameStr(n) + "'", env.env, n, e);
        if (hasFVar(e)) throw kexObj(4, "declaration has free variables '" + nameStr(n) + "'", env.env, n, e);
    }
    void checkDuplicatedUnivParams(Env env, Object ls) {
        ArrayList<Object> l = toList(ls);
        for (int i = 0; i < l.size(); i++) for (int j = i + 1; j < l.size(); j++)
            if (nameEq(l.get(i), l.get(j))) throw kex(env.env, "failed to add declaration to environment, duplicate universe level parameter: '" + nameStr(l.get(i)) + "'");
    }
    /** v: ConstantVal */
    void checkConstantVal(Env env, Obj.Ctor cv, TC tc) {
        env.checkName(cv.get(0));
        checkDuplicatedUnivParams(env, cv.get(1));
        checkNoMetavarNoFVar(env, cv.get(0), cv.get(2));
        Object sort = tc.check(cv.get(2), toList(cv.get(1)));
        tc.ensureSort(sort, cv.get(2));
    }
    Object mkCI(int kind, Object val) { Interp.inc(val); return new Obj.Ctor(kind, new Object[]{val}, null); }

    Object addDecl(Object envObj, Object decl, boolean check) {
        Env env = new Env(envObj);
        Obj.Ctor d = decl instanceof Obj.Ctor c ? c : null;
        int k = decl instanceof Long l ? (int) (long) l : d.tag;
        switch (k) {
            case 0: { // axiomDecl
                Obj.Ctor v = (Obj.Ctor) d.get(0);
                if (check) checkConstantVal(env, (Obj.Ctor) v.get(0), new TC(env, new LCtx(null), v.getU8(0) != 0 ? SAFE_UNSAFE : SAFE_SAFE));
                env.addCore(mkCI(CI_AXIOM, v));
                return env.env;
            }
            case 1: { // defnDecl
                Obj.Ctor v = (Obj.Ctor) d.get(0);
                Obj.Ctor cv = (Obj.Ctor) v.get(0);
                int safety = v.getU8(0);
                if (safety == SAFE_UNSAFE) {
                    if (check) checkConstantVal(env, cv, new TC(env, new LCtx(null), SAFE_UNSAFE));
                    env.addCore(mkCI(CI_DEFN, v));
                    if (check) {
                        TC tc = new TC(env, new LCtx(null), SAFE_UNSAFE);
                        checkNoMetavarNoFVar(env, cv.get(0), v.get(1));
                        Object vt = tc.check(v.get(1), toList(cv.get(1)));
                        if (!tc.isDefEq(vt, cv.get(2))) throw kexObj(2, "declaration type mismatch", env.env, decl, vt);
                    }
                    return env.env;
                }
                if (check) {
                    TC tc = new TC(env, new LCtx(null), safety);
                    checkConstantVal(env, cv, tc);
                    checkNoMetavarNoFVar(env, cv.get(0), v.get(1));
                    Object vt = tc.check(v.get(1), toList(cv.get(1)));
                    if (!tc.isDefEq(vt, cv.get(2))) throw kexObj(2, "declaration type mismatch", env.env, decl, vt);
                }
                env.addCore(mkCI(CI_DEFN, v));
                return env.env;
            }
            case 2: { // thmDecl
                Obj.Ctor v = (Obj.Ctor) d.get(0);
                Obj.Ctor cv = (Obj.Ctor) v.get(0);
                if (check) {
                    TC tc = new TC(env, new LCtx(null), SAFE_SAFE);
                    Object type = cv.get(2), val = v.get(1);
                    if (!tc.isProp(type)) throw kexObj(11, "theorem type is not Prop", env.env, cv.get(0), type);
                    checkConstantVal(env, cv, tc);
                    checkNoMetavarNoFVar(env, cv.get(0), val);
                    Object vt = tc.check(val, toList(cv.get(1)));
                    if (!tc.isDefEq(vt, type)) throw kexObj(2, "declaration type mismatch", env.env, decl, vt);
                }
                env.addCore(mkCI(CI_THM, v));
                return env.env;
            }
            case 3: { // opaqueDecl
                Obj.Ctor v = (Obj.Ctor) d.get(0);
                Obj.Ctor cv = (Obj.Ctor) v.get(0);
                if (check) {
                    TC tc = new TC(env, new LCtx(null), SAFE_SAFE);
                    checkConstantVal(env, cv, tc);
                    Object vt = tc.check(v.get(1), toList(cv.get(1)));
                    if (!tc.isDefEq(vt, cv.get(2))) throw kexObj(2, "declaration type mismatch", env.env, decl, vt);
                }
                env.addCore(mkCI(CI_OPAQUE, v));
                return env.env;
            }
            case 4: return addQuot(env);
            case 5: { // mutualDefnDecl
                ArrayList<Object> vs = toList(d.get(0));
                if (vs.isEmpty()) throw kex(env.env, "invalid empty mutual definition");
                int safety = ((Obj.Ctor) vs.get(0)).getU8(0);
                if (safety == SAFE_SAFE) throw kex(env.env, "invalid mutual definition, declaration is not tagged as unsafe/partial");
                if (check) {
                    TC tc = new TC(env, new LCtx(null), safety);
                    for (Object vo : vs) {
                        Obj.Ctor v = (Obj.Ctor) vo;
                        if (v.getU8(0) != safety) throw kex(env.env, "invalid mutual definition, declarations must have the same safety annotation");
                        checkConstantVal(env, (Obj.Ctor) v.get(0), tc);
                    }
                }
                for (Object vo : vs) env.addCore(mkCI(CI_DEFN, vo));
                if (check) {
                    TC tc = new TC(env, new LCtx(null), safety);
                    for (Object vo : vs) {
                        Obj.Ctor v = (Obj.Ctor) vo; Obj.Ctor cv = (Obj.Ctor) v.get(0);
                        checkNoMetavarNoFVar(env, cv.get(0), v.get(1));
                        Object vt = tc.check(v.get(1), toList(cv.get(1)));
                        if (!tc.isDefEq(vt, cv.get(2))) throw kexObj(2, "declaration type mismatch", env.env, decl, vt);
                    }
                }
                return env.env;
            }
            case 6: return new Inductive(this).addInductive(env, d);
        }
        throw kex(env.env, "unknown declaration kind");
    }

    // ---------- Quot ----------
    Object addQuot(Env env0) {
        if (env0.quotInit()) return env0.env;
        Env env = env0.copy();
        checkEqType(env);
        Object uName = nm("u");
        LCtx lctx = new LCtx(null);
        NGen g = new NGen("_kernel_fresh");
        Object u = mkLevelParam(uName);
        Object sortU = mkSort(u);
        Object alpha = lctx.mkLocalDecl(g, nm("α"), sortU, 1);
        Object r = lctx.mkLocalDecl(g, nm("r"), arrow(alpha, arrow(alpha, mkProp())), 0);
        env.addCore(mkCI(CI_QUOT, mkQuotVal("Quot", List.of(uName), lctx.mkPi(List.of(alpha, r), sortU), 0)));
        Object quotR = mkApp(mkApp(mkConstN("Quot", list(List.of(u))), alpha), r);
        Object a = lctx.mkLocalDecl(g, nm("a"), alpha, 0);
        env.addCore(mkCI(CI_QUOT, mkQuotVal("Quot.mk", List.of(uName), lctx.mkPi(List.of(alpha, r, a), quotR), 1)));
        lctx = new LCtx(null);
        alpha = lctx.mkLocalDecl(g, nm("α"), sortU, 1);
        r = lctx.mkLocalDecl(g, nm("r"), arrow(alpha, arrow(alpha, mkProp())), 1);
        quotR = mkApp(mkApp(mkConstN("Quot", list(List.of(u))), alpha), r);
        a = lctx.mkLocalDecl(g, nm("a"), alpha, 0);
        Object vName = nm("v");
        Object v = mkLevelParam(vName);
        Object sortV = mkSort(v);
        Object beta = lctx.mkLocalDecl(g, nm("β"), sortV, 1);
        Object f = lctx.mkLocalDecl(g, nm("f"), arrow(alpha, beta), 0);
        Object b = lctx.mkLocalDecl(g, nm("b"), alpha, 0);
        Object rab = mkApp(mkApp(r, a), b);
        Object faEq = mkApp(mkApp(mkApp(mkConstN("Eq", list(List.of(v))), beta), mkApp(f, a)), mkApp(f, b));
        Object sanity = lctx.mkPi(List.of(a, b), arrow(rab, faEq));
        env.addCore(mkCI(CI_QUOT, mkQuotVal("Quot.lift", List.of(uName, vName), lctx.mkPi(List.of(alpha, r, beta, f), arrow(sanity, arrow(quotR, beta))), 2)));
        beta = lctx.mkLocalDecl(g, nm("β"), arrow(quotR, mkProp()), 1);
        Object quotMkA = mkApp(mkApp(mkApp(mkConstN("Quot.mk", list(List.of(u))), alpha), r), a);
        Object allQuot = lctx.mkPi(List.of(a), mkApp(beta, quotMkA));
        Object q = lctx.mkLocalDecl(g, nm("q"), quotR, 0);
        Object betaQ = mkApp(beta, q);
        env.addCore(mkCI(CI_QUOT, mkQuotVal("Quot.ind", List.of(uName), lctx.mkPi(List.of(alpha, r, beta), ExprOps.mkBinding(PI, nm("mk"), allQuot, lctx.mkPi(List.of(q), betaQ), 0)), 3)));
        env.markQuotInit();
        return env.env;
    }
    Object arrow(Object a, Object b) { return ExprOps.mkBinding(PI, nm("a"), a, b, 0); }
    Object mkQuotVal(String n, List<Object> lps, Object type, int k) { return exp("lean_mk_quot_val", nm(n), list(lps), type, (long) k); }
    void checkEqType(Env env) {
        Object eq = env.get(nm("Eq"));
        if (ciKind(eq) != CI_INDUCT) throw kex(env.env, "failed to initialize quot module, environment does not have 'Eq' type");
        if (length(ciLParams(eq)) != 1) throw kex(env.env, "failed to initialize quot module, unexpected number of universe params at 'Eq' type");
        if (length(indCtors(eq)) != 1) throw kex(env.env, "failed to initialize quot module, unexpected number of constructors for 'Eq' type");
    }

    // =====================================================================
    // 설치
    // =====================================================================
    Object catching(Object env, java.util.function.Supplier<Object> f) {
        try {
            Object r = f.get(); Interp.inc(r);
            return new Obj.Ctor(1, new Object[]{r}, null);
        } catch (KEx ex) {
            return new Obj.Ctor(0, new Object[]{ex.payload}, null);
        } catch (StackOverflowError so) {
            return new Obj.Ctor(0, new Object[]{Obj.box(15)}, null);
        }
    }

    static void install(Prims P) {
        Kernel K = new Kernel(P.I);
        P.def("lean_add_decl", a -> { // env, maxHeartbeat(usize), decl, cancelTk?
            return K.catching(a[0], () -> K.addDecl(a[0], a[2], true));
        });
        P.def("lean_add_decl_without_checking", a -> K.catching(a[0], () -> K.addDecl(a[0], a[1], false)));
        P.def("lean_kernel_is_def_eq", a -> K.catching(a[0], () -> {
            TC tc = K.new TC(K.new Env(a[0]), K.new LCtx(a[1]), SAFE_SAFE);
            return Obj.box(tc.isDefEq(a[2], a[3]) ? 1 : 0);
        }));
        P.def("lean_kernel_whnf", a -> K.catching(a[0], () -> K.new TC(K.new Env(a[0]), K.new LCtx(a[1]), SAFE_SAFE).whnf(a[2])));
        P.def("lean_kernel_check", a -> K.catching(a[0], () -> {
            TC tc = K.new TC(K.new Env(a[0]), K.new LCtx(a[1]), SAFE_SAFE);
            return tc.check(a[2], null);
        }));
        Constructions.install(P, K);
        Eval.install(P, K);
    }
}
