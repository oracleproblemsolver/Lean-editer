package leanvm;

import java.util.*;

/** Lean.Expr / Level / Name 위의 C++ 커널 유틸리티 이식 (kernel/instantiate.cpp, abstract.cpp, expr.cpp, expr_lt.cpp, replace_fn.cpp, for_each_fn.cpp) */
public final class ExprOps {
    // Expr 종류 (= 생성자 tag)
    public static final int BVAR = 0, FVAR = 1, MVAR = 2, SORT = 3, CONST = 4, APP = 5, LAM = 6, PI = 7, LET = 8, LIT = 9, MDATA = 10, PROJ = 11;
    // Level 종류
    public static final int LZERO = 0, LSUCC = 1, LMAX = 2, LIMAX = 3, LPARAM = 4, LMVAR = 5;

    static Interp I;

    public static int kind(Object e) { return ((Obj.Ctor) e).tag; }
    public static long data(Object e) { return ((Obj.Ctor) e).getU64(0); }
    public static long hash(Object e) { return data(e) & 0xffffffffL; }
    public static int depth(Object e) { return (int) ((data(e) >>> 32) & 255); }
    public static int looseBVarRange(Object e) { return (int) (data(e) >>> 44); }
    public static boolean hasLooseBVars(Object e) { return looseBVarRange(e) > 0; }
    public static boolean hasFVar(Object e) { return ((data(e) >>> 40) & 1) != 0; }
    public static boolean hasExprMVar(Object e) { return ((data(e) >>> 41) & 1) != 0; }
    public static boolean hasLevelMVar(Object e) { return ((data(e) >>> 42) & 1) != 0; }
    public static boolean hasLevelParam(Object e) { return ((data(e) >>> 43) & 1) != 0; }
    public static boolean hasMVar(Object e) { return ((data(e) >>> 41) & 3) != 0; }
    public static Object get(Object e, int i) { return ((Obj.Ctor) e).get(i); }
    public static int binderInfo(Object e) { return ((Obj.Ctor) e).getU8(8); }
    public static boolean letNonDep(Object e) { return ((Obj.Ctor) e).getU8(8) != 0; }

    // ---------- 해시 ----------
    static long mix(long h, long k) { return RT.mixHash(h, k); }
    public static long nameHash(Object n) { return n instanceof Long ? 1723L : ((Obj.Ctor) n).getU64(0); }
    public static long levelData(Object l) { return l instanceof Long ? levelZeroData() : ((Obj.Ctor) l).getU64(0); }
    static long lzd = -1;
    static long levelZeroData() { return 2221L; }
    public static long levelHash(Object l) { return levelData(l) & 0xffffffffL; }
    public static int levelDepth(Object l) { return (int) (levelData(l) >>> 40); }
    public static boolean levelHasMVar(Object l) { return ((levelData(l) >>> 32) & 1) != 0; }
    public static boolean levelHasParam(Object l) { return ((levelData(l) >>> 33) & 1) != 0; }
    static long natHash(Object n) { return n instanceof Long l ? l : ((Obj.Big) n).v.longValue(); }
    static long levelsHash(Object ls) {
        long h = 7;
        while (ls instanceof Obj.Ctor c) { h = mix(h, levelHash(c.get(0))); ls = c.get(1); }
        return h;
    }
    static long litHash(Object l) {
        Obj.Ctor c = (Obj.Ctor) l;
        if (c.tag == 0) return natHash(c.get(0));
        Obj.Str s = (Obj.Str) c.get(0); return RT.hashBytes(s.bytes, s.size, 11);
    }

    static long mkData(long h, long lbr, long depth, boolean fv, boolean emv, boolean lmv, boolean lp) {
        if (depth > 255) depth = 255;
        if (lbr > (1 << 20) - 1) throw new Interp.LeanError("bound variable index is too big");
        return (h & 0xffffffffL) + (depth << 32) + ((fv ? 1L : 0) << 40) + ((emv ? 1L : 0) << 41) + ((lmv ? 1L : 0) << 42) + ((lp ? 1L : 0) << 43) + (lbr << 44);
    }
    static Obj.Ctor node(int tag, Object[] objs, long data, int extra) {
        for (Object o : objs) Interp.inc(o);   // 새 참조는 반드시 센다
        Obj.Ctor c = new Obj.Ctor(tag, objs, new byte[8 + extra]);
        c.setU64(0, data);
        return c;
    }

    // ---------- 생성자 ----------
    public static Object mkBVar(Object idx) {
        long i = natHash(idx);
        return node(BVAR, new Object[]{idx}, mkData(mix(7, i), i + 1, 0, false, false, false, false), 0);
    }
    public static Object mkBVar(long i) { return mkBVar(Obj.box(i)); }
    public static Object mkSort(Object l) {
        return node(SORT, new Object[]{l}, mkData(mix(11, levelHash(l)), 0, 0, false, false, levelHasMVar(l), levelHasParam(l)), 0);
    }
    public static Object mkConst(Object n, Object ls) {
        boolean mv = false, p = false;
        for (Object x = ls; x instanceof Obj.Ctor c; x = c.get(1)) { mv |= levelHasMVar(c.get(0)); p |= levelHasParam(c.get(0)); }
        return node(CONST, new Object[]{n, ls}, mkData(mix(5, mix(nameHash(n), levelsHash(ls))), 0, 0, false, false, mv, p), 0);
    }
    public static Object mkApp(Object f, Object a) {
        long fd = data(f), ad = data(a);
        long depth = Math.max((fd >>> 32) & 255, (ad >>> 32) & 255) + 1;
        if (depth > 255) depth = 255;
        long lbr = Math.max(fd >>> 44, ad >>> 44);
        long h = mix(fd, ad);
        long d = ((fd | ad) & (15L << 40)) | (h & 0xffffffffL) | (depth << 32) | (lbr << 44);
        return node(APP, new Object[]{f, a}, d, 0);
    }
    public static Object mkBinding(int k, Object n, Object t, Object b, int bi) {
        long td = data(t), bd = data(b);
        long d = Math.max((td >>> 32) & 255, (bd >>> 32) & 255) + 1;
        long lbr = Math.max(td >>> 44, Math.max(0, (bd >>> 44) - 1));
        long or = td | bd;
        Obj.Ctor c = node(k, new Object[]{n, t, b}, mkData(mix(d, mix(td & 0xffffffffL, bd & 0xffffffffL)), lbr, d, ((or >>> 40) & 1) != 0, ((or >>> 41) & 1) != 0, ((or >>> 42) & 1) != 0, ((or >>> 43) & 1) != 0), 1);
        c.setU8(8, bi);
        return c;
    }
    public static Object mkLet(Object n, Object t, Object v, Object b, boolean nonDep) {
        long td = data(t), vd = data(v), bd = data(b);
        long d = Math.max(Math.max((td >>> 32) & 255, (vd >>> 32) & 255), (bd >>> 32) & 255) + 1;
        long lbr = Math.max(Math.max(td >>> 44, vd >>> 44), Math.max(0, (bd >>> 44) - 1));
        long or = td | vd | bd;
        Obj.Ctor c = node(LET, new Object[]{n, t, v, b}, mkData(mix(d, mix(td & 0xffffffffL, mix(vd & 0xffffffffL, bd & 0xffffffffL))), lbr, d, ((or >>> 40) & 1) != 0, ((or >>> 41) & 1) != 0, ((or >>> 42) & 1) != 0, ((or >>> 43) & 1) != 0), 1);
        c.setU8(8, nonDep ? 1 : 0);
        return c;
    }
    public static Object mkLit(Object l) { return node(LIT, new Object[]{l}, mkData(mix(3, litHash(l)), 0, 0, false, false, false, false), 0); }
    public static Object mkMData(Object m, Object e) {
        long ed = data(e); long d = ((ed >>> 32) & 255) + 1;
        return node(MDATA, new Object[]{m, e}, mkData(mix(d, ed & 0xffffffffL), ed >>> 44, d, ((ed >>> 40) & 1) != 0, ((ed >>> 41) & 1) != 0, ((ed >>> 42) & 1) != 0, ((ed >>> 43) & 1) != 0), 0);
    }
    public static Object mkProj(Object s, Object i, Object e) {
        long ed = data(e); long d = ((ed >>> 32) & 255) + 1;
        return node(PROJ, new Object[]{s, i, e}, mkData(mix(d, mix(nameHash(s), mix(natHash(i), ed & 0xffffffffL))), ed >>> 44, d, ((ed >>> 40) & 1) != 0, ((ed >>> 41) & 1) != 0, ((ed >>> 42) & 1) != 0, ((ed >>> 43) & 1) != 0), 0);
    }
    public static Object mkFVar(Object id) { return I.call("Lean.Expr.fvar._override", id); }
    public static Object mkMVar(Object id) { return I.call("Lean.Expr.mvar._override", id); }

    /** 같은 구조, 새 자식들로 */
    public static Object rebuild(Object e, Object[] kids) {
        Obj.Ctor c = (Obj.Ctor) e;
        switch (c.tag) {
            case APP: return mkApp(kids[0], kids[1]);
            case LAM: case PI: return mkBinding(c.tag, c.get(0), kids[0], kids[1], binderInfo(e));
            case LET: return mkLet(c.get(0), kids[0], kids[1], kids[2], letNonDep(e));
            case MDATA: return mkMData(c.get(0), kids[0]);
            case PROJ: return mkProj(c.get(0), c.get(1), kids[0]);
        }
        throw new IllegalStateException();
    }

    // ---------- Level 생성자 ----------
    public static Object mkLevelSucc(Object u) {
        long ud = levelData(u);
        long h = mix(2243, ud & 0xffffffffL);
        long d = (ud >>> 40) + 1;
        Interp.inc(u);
        Obj.Ctor c = new Obj.Ctor(LSUCC, new Object[]{u}, new byte[8]);
        c.setU64(0, (h & 0xffffffffL) + (((ud >>> 32) & 1) << 32) + (((ud >>> 33) & 1) << 33) + (d << 40));
        return c;
    }
    public static Object mkLevelMax(int k, Object u, Object v) {
        long ud = levelData(u), vd = levelData(v);
        long h = mix(k == LMAX ? 2251 : 2267, mix(ud & 0xffffffffL, vd & 0xffffffffL));
        long d = Math.max(ud >>> 40, vd >>> 40) + 1;
        Interp.inc(u); Interp.inc(v);
        Obj.Ctor c = new Obj.Ctor(k, new Object[]{u, v}, new byte[8]);
        c.setU64(0, (h & 0xffffffffL) + ((((ud | vd) >>> 32) & 1) << 32) + ((((ud | vd) >>> 33) & 1) << 33) + (d << 40));
        return c;
    }

    // ---------- replace (offset 포함) ----------
    public interface OffsetFn { Object apply(Object e, int offset); } // null = 계속 내려감

    public static Object replace(Object e, OffsetFn f) {
        return new Object() {
            final HashMap<Key, Object> cache = new HashMap<>();
            Object go(Object e, int off) {
                Obj.Ctor c = (Obj.Ctor) e;
                boolean cacheable = c.tag >= APP && c.tag != LIT;
                Key k = null;
                if (cacheable) { k = new Key(e, off); Object r = cache.get(k); if (r != null) return r; }
                Object r = f.apply(e, off);
                if (r == null) {
                    switch (c.tag) {
                        case APP: { Object a = go(c.get(0), off), b = go(c.get(1), off); r = (a == c.get(0) && b == c.get(1)) ? e : mkApp(a, b); break; }
                        case LAM: case PI: { Object a = go(c.get(1), off), b = go(c.get(2), off + 1); r = (a == c.get(1) && b == c.get(2)) ? e : mkBinding(c.tag, c.get(0), a, b, binderInfo(e)); break; }
                        case LET: { Object a = go(c.get(1), off), b = go(c.get(2), off), d = go(c.get(3), off + 1); r = (a == c.get(1) && b == c.get(2) && d == c.get(3)) ? e : mkLet(c.get(0), a, b, d, letNonDep(e)); break; }
                        case MDATA: { Object a = go(c.get(1), off); r = a == c.get(1) ? e : mkMData(c.get(0), a); break; }
                        case PROJ: { Object a = go(c.get(2), off); r = a == c.get(2) ? e : mkProj(c.get(0), c.get(1), a); break; }
                        default: r = e;
                    }
                }
                if (cacheable) cache.put(k, r);
                return r;
            }
        }.go(e, 0);
    }
    static final class Key {
        final Object o; final int off;
        Key(Object o, int off) { this.o = o; this.off = off; }
        public boolean equals(Object x) { return x instanceof Key k && k.o == o && k.off == off; }
        public int hashCode() { return System.identityHashCode(o) * 31 + off; }
    }

    // ---------- instantiate / abstract ----------
    public static Object liftLooseBVars(Object e, int s, int d) {
        if (d == 0 || s >= looseBVarRange(e)) return e;
        return replace(e, (m, off) -> {
            int s1 = s + off;
            if (s1 >= looseBVarRange(m)) return m;
            if (kind(m) == BVAR) { long i = natHash(get(m, 0)); if (i >= s1) return mkBVar(i + d); return m; }
            return null;
        });
    }
    public static Object lowerLooseBVars(Object e, int s, int d) {
        if (d == 0 || s >= looseBVarRange(e)) return e;
        return replace(e, (m, off) -> {
            int s1 = s + off;
            if (s1 >= looseBVarRange(m)) return m;
            if (kind(m) == BVAR) { long i = natHash(get(m, 0)); if (i >= s1) return mkBVar(i - d); return m; }
            return null;
        });
    }
    /** subst[begin..end) 로 instantiate. rev=true 면 instantiate_rev */
    public static Object instantiate(Object a, Object[] subst, int begin, int end, boolean rev) {
        int n = end - begin;
        if (!hasLooseBVars(a) || n == 0) return a;
        return replace(a, (m, off) -> {
            if (off >= looseBVarRange(m)) return m;
            if (kind(m) == BVAR) {
                Object vo = get(m, 0);
                if (!(vo instanceof Long)) return mkBVar(Nat.sub(vo, Obj.box(n)));
                long vidx = (Long) vo;
                if (vidx >= off) {
                    if (vidx < off + n) {
                        int k = (int) (vidx - off);
                        Object v = rev ? subst[begin + n - k - 1] : subst[begin + k];
                        return liftLooseBVars(v, 0, off);
                    }
                    return mkBVar(vidx - n);
                }
                return m;
            }
            return null;
        });
    }
    /** 커널식 instantiate(e, s, n, subst): s 이상 bvar 치환 */
    public static Object instantiateFrom(Object a, int s, Object[] subst) {
        int n = subst.length;
        if (s >= looseBVarRange(a) || n == 0) return a;
        return replace(a, (m, off) -> {
            int s1 = s + off;
            if (s1 >= looseBVarRange(m)) return m;
            if (kind(m) == BVAR) {
                long vidx = natHash(get(m, 0));
                if (vidx >= s1) {
                    if (vidx < s1 + n) return liftLooseBVars(subst[(int) (vidx - s1)], 0, off);
                    return mkBVar(vidx - n);
                }
            }
            return null;
        });
    }
    public static Object abstractCore(Object e, int n, Obj.Arr subst) {
        if (!hasFVar(e) && !hasMVar(e)) return e;
        return replace(e, (m, off) -> {
            if (!hasFVar(m) && !hasMVar(m)) return m;
            int k = kind(m);
            if (k == FVAR || k == MVAR) {
                Object id = get(m, 0);
                for (int i = n - 1; i >= 0; i--) {
                    Object v = subst.get(i);
                    if (kind(v) == k && RT.nameEq(get(v, 0), id)) return mkBVar(off + n - i - 1);
                }
                return m;
            }
            return null;
        });
    }
    public static boolean hasLooseBVar(Object e, int i) {
        if (!hasLooseBVars(e)) return false;
        boolean[] found = {false};
        HashSet<Key> seen = new HashSet<>();
        new Object() {
            void go(Object e, int off) {
                if (found[0]) return;
                int ni = i + off;
                if (ni >= looseBVarRange(e)) return;
                Obj.Ctor c = (Obj.Ctor) e;
                if (c.tag >= APP && !seen.add(new Key(e, off))) return;
                switch (c.tag) {
                    case BVAR: if (natHash(c.get(0)) == ni) found[0] = true; return;
                    case APP: go(c.get(0), off); go(c.get(1), off); return;
                    case LAM: case PI: go(c.get(1), off); go(c.get(2), off + 1); return;
                    case LET: go(c.get(1), off); go(c.get(2), off); go(c.get(3), off + 1); return;
                    case MDATA: go(c.get(1), off); return;
                    case PROJ: go(c.get(2), off); return;
                }
            }
        }.go(e, 0);
        return found[0];
    }

    // ---------- 동등성 ----------
    public static boolean levelEq(Object a, Object b) {
        while (true) {
            if (a == b) return true;
            if (a instanceof Long || b instanceof Long) return a instanceof Long && b instanceof Long && ((Long) a).equals(b);
            Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
            if (x.getU64(0) != y.getU64(0) || x.tag != y.tag) return false;
            switch (x.tag) {
                case LSUCC: a = x.get(0); b = y.get(0); continue;
                case LMAX: case LIMAX: if (!levelEq(x.get(0), y.get(0))) return false; a = x.get(1); b = y.get(1); continue;
                case LPARAM: case LMVAR: return RT.nameEq(x.get(0), y.get(0));
                default: return true;
            }
        }
    }
    public static boolean levelsEq(Object a, Object b) {
        while (a instanceof Obj.Ctor x && b instanceof Obj.Ctor y) { if (!levelEq(x.get(0), y.get(0))) return false; a = x.get(1); b = y.get(1); }
        return a instanceof Long && b instanceof Long;
    }
    static boolean litEq(Object a, Object b) {
        Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
        if (x.tag != y.tag) return false;
        if (x.tag == 0) return Nat.eq(x.get(0), y.get(0));
        return ((Obj.Str) x.get(0)).toString().equals(((Obj.Str) y.get(0)).toString());
    }
    public static boolean exprEq(Object a, Object b, boolean bi) { return new EqFn(bi).eq(a, b); }
    static final class EqFn {
        final boolean bi; HashSet<Key> cache;
        EqFn(boolean bi) { this.bi = bi; }
        boolean eq(Object a, Object b) {
            while (true) {
                if (a == b) return true;
                Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
                if (x.getU64(0) != y.getU64(0) && hash(a) != hash(b)) return false;
                if (x.tag != y.tag) return false;
                switch (x.tag) {
                    case BVAR: return Nat.eq(x.get(0), y.get(0));
                    case FVAR: case MVAR: return RT.nameEq(x.get(0), y.get(0));
                    case SORT: return levelEq(x.get(0), y.get(0));
                    case CONST: return RT.nameEq(x.get(0), y.get(0)) && levelsEq(x.get(1), y.get(1));
                    case LIT: return litEq(x.get(0), y.get(0));
                }
                if (depth(a) > 10) {
                    if (cache == null) cache = new HashSet<>();
                    if (!cache.add(new Key(a, System.identityHashCode(b)))) return true;
                }
                switch (x.tag) {
                    case APP: if (!eq(x.get(1), y.get(1))) return false; a = x.get(0); b = y.get(0); continue;
                    case LAM: case PI:
                        if (!eq(x.get(1), y.get(1))) return false;
                        if (bi && binderInfo(a) != binderInfo(b)) return false;
                        a = x.get(2); b = y.get(2); continue;
                    case LET: if (!eq(x.get(1), y.get(1)) || !eq(x.get(2), y.get(2))) return false; if (bi && letNonDep(a) != letNonDep(b)) return false; a = x.get(3); b = y.get(3); continue;
                    case MDATA: if (!deepEq(x.get(0), y.get(0))) return false; a = x.get(1); b = y.get(1); continue;
                    case PROJ: if (!RT.nameEq(x.get(0), y.get(0)) || !Nat.eq(x.get(1), y.get(1))) return false; a = x.get(2); b = y.get(2); continue;
                }
                return false;
            }
        }
    }
    /** 임의 Lean 값의 구조적 동등성 */
    public static boolean deepEq(Object a, Object b) {
        if (a == b) return true;
        if (a instanceof Long || b instanceof Long) return a.equals(b);
        if (a instanceof Obj.Str x && b instanceof Obj.Str y) return x.size == y.size && Compat.eqRange(x.bytes, 0, x.size, y.bytes, 0, y.size);
        if (a instanceof Obj.Big x && b instanceof Obj.Big y) return x.v.equals(y.v);
        if (a instanceof Obj.Ctor x && b instanceof Obj.Ctor y) {
            if (x.tag != y.tag || x.numObjs() != y.numObjs()) return false;
            if (!Arrays.equals(x.sc, y.sc)) return false;
            for (int i = 0; i < x.numObjs(); i++) if (!deepEq(x.get(i), y.get(i))) return false;
            return true;
        }
        if (a instanceof Obj.Arr x && b instanceof Obj.Arr y) {
            if (x.size != y.size) return false;
            for (int i = 0; i < x.size; i++) if (!deepEq(x.get(i), y.get(i))) return false;
            return true;
        }
        return false;
    }

    // ---------- 순서 ----------
    public static int nameCmp(Object a, Object b) {
        ArrayList<Obj.Ctor> la = new ArrayList<>(), lb = new ArrayList<>();
        for (Object x = a; x instanceof Obj.Ctor c; x = c.get(0)) la.add(c);
        for (Object x = b; x instanceof Obj.Ctor c; x = c.get(0)) lb.add(c);
        Collections.reverse(la); Collections.reverse(lb);
        for (int i = 0; i < la.size() && i < lb.size(); i++) {
            Obj.Ctor x = la.get(i), y = lb.get(i);
            if (x.tag != y.tag) return x.tag == 1 ? 1 : -1;
            int c = x.tag == 1 ? cmpStr((Obj.Str) x.get(1), (Obj.Str) y.get(1)) : Nat.cmp(x.get(1), y.get(1));
            if (c != 0) return c;
        }
        return Integer.compare(la.size(), lb.size());
    }
    static int cmpStr(Obj.Str x, Obj.Str y) { return Compat.cmpUnsigned(x.bytes, 0, x.size, y.bytes, 0, y.size); }
    public static boolean levelLt(Object a, Object b, boolean useHash) {
        if (a == b) return false;
        int da = levelDepth(a), db = levelDepth(b);
        if (da != db) return da < db;
        int ka = a instanceof Long ? 0 : ((Obj.Ctor) a).tag, kb = b instanceof Long ? 0 : ((Obj.Ctor) b).tag;
        if (ka != kb) return ka < kb;
        if (useHash) { long ha = levelHash(a), hb = levelHash(b); if (ha != hb) return ha < hb; }
        if (levelEq(a, b)) return false;
        Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
        switch (ka) {
            case LPARAM: case LMVAR: return nameCmp(x.get(0), y.get(0)) < 0;
            case LMAX: case LIMAX: return !levelEq(x.get(0), y.get(0)) ? levelLt(x.get(0), y.get(0), useHash) : levelLt(x.get(1), y.get(1), useHash);
            case LSUCC: return levelLt(x.get(0), y.get(0), useHash);
        }
        return false;
    }
    static boolean levelsLt(Object as, Object bs, boolean useHash) {
        while (true) {
            if (as instanceof Long) return !(bs instanceof Long);
            if (bs instanceof Long) return false;
            Obj.Ctor x = (Obj.Ctor) as, y = (Obj.Ctor) bs;
            if (levelEq(x.get(0), y.get(0))) { as = x.get(1); bs = y.get(1); continue; }
            return levelLt(x.get(0), y.get(0), useHash);
        }
    }
    public static boolean exprLt(Object a, Object b, boolean useHash) {
        if (a == b) return false;
        int ka = kind(a), kb = kind(b);
        if (ka != kb) return ka < kb;
        if (useHash) { long ha = hash(a), hb = hash(b); if (ha != hb) return ha < hb; }
        if (exprEq(a, b, false)) return false;
        Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
        switch (ka) {
            case LIT: { Obj.Ctor la = (Obj.Ctor) x.get(0), lb = (Obj.Ctor) y.get(0);
                if (la.tag != lb.tag) return la.tag < lb.tag;
                return la.tag == 0 ? Nat.cmp(la.get(0), lb.get(0)) < 0 : cmpStr((Obj.Str) la.get(0), (Obj.Str) lb.get(0)) < 0; }
            case BVAR: return Nat.cmp(x.get(0), y.get(0)) < 0;
            case MDATA: if (!exprEq(x.get(1), y.get(1), false)) return exprLt(x.get(1), y.get(1), useHash); return false;
            case PROJ: if (!exprEq(x.get(2), y.get(2), false)) return exprLt(x.get(2), y.get(2), useHash);
                if (!RT.nameEq(x.get(0), y.get(0))) return nameCmp(x.get(0), y.get(0)) < 0; return Nat.cmp(x.get(1), y.get(1)) < 0;
            case CONST: if (!RT.nameEq(x.get(0), y.get(0))) return nameCmp(x.get(0), y.get(0)) < 0; return levelsLt(x.get(1), y.get(1), useHash);
            case APP: if (!exprEq(x.get(0), y.get(0), false)) return exprLt(x.get(0), y.get(0), useHash); return exprLt(x.get(1), y.get(1), useHash);
            case LAM: case PI: if (!exprEq(x.get(1), y.get(1), false)) return exprLt(x.get(1), y.get(1), useHash); return exprLt(x.get(2), y.get(2), useHash);
            case LET: if (!exprEq(x.get(1), y.get(1), false)) return exprLt(x.get(1), y.get(1), useHash);
                if (!exprEq(x.get(2), y.get(2), false)) return exprLt(x.get(2), y.get(2), useHash); return exprLt(x.get(3), y.get(3), useHash);
            case SORT: return levelLt(x.get(0), y.get(0), useHash);
            case FVAR: case MVAR: return nameCmp(x.get(0), y.get(0)) < 0;
        }
        return false;
    }

    // ---------- Lean 쪽 콜백을 쓰는 replace / find ----------
    public static Object replaceUser(Object f, Object e) {
        IdentityHashMap<Object, Object> cache = new IdentityHashMap<>();
        return new Object() {
            Object go(Object e) {
                Object r = cache.get(e);
                if (r != null) return r;
                Interp.inc(f); Interp.inc(e);
                Object o = I.apply(f, e);
                if (o instanceof Obj.Ctor some) r = some.get(0);
                else {
                    Obj.Ctor c = (Obj.Ctor) e;
                    switch (c.tag) {
                        case APP: { Object a = go(c.get(0)), b = go(c.get(1)); r = (a == c.get(0) && b == c.get(1)) ? e : mkApp(a, b); break; }
                        case LAM: case PI: { Object a = go(c.get(1)), b = go(c.get(2)); r = (a == c.get(1) && b == c.get(2)) ? e : mkBinding(c.tag, c.get(0), a, b, binderInfo(e)); break; }
                        case LET: { Object a = go(c.get(1)), b = go(c.get(2)), d = go(c.get(3)); r = (a == c.get(1) && b == c.get(2) && d == c.get(3)) ? e : mkLet(c.get(0), a, b, d, letNonDep(e)); break; }
                        case MDATA: { Object a = go(c.get(1)); r = a == c.get(1) ? e : mkMData(c.get(0), a); break; }
                        case PROJ: { Object a = go(c.get(2)); r = a == c.get(2) ? e : mkProj(c.get(0), c.get(1), a); break; }
                        default: r = e;
                    }
                }
                cache.put(e, r);
                return r;
            }
        }.go(e);
    }
    public static Object find(Object p, Object e, boolean ext) {
        Object[] found = {null};
        Set<Object> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        new Object() {
            boolean call(Object x) {
                Interp.inc(p); Interp.inc(x);
                Object r = I.apply(p, x);
                long v = (Long) Interp.unbox(IR.U8, r);
                if (!ext) { if (v != 0) { found[0] = x; return false; } return true; }
                if (v == 0) { found[0] = x; return false; }
                return v == 1;
            }
            void applyFn(Object e) { if (kind(e) == APP) { applyFn(get(e, 0)); go(get(e, 1)); } else go(e); }
            void go(Object e) {
                if (found[0] != null) return;
                int k = kind(e);
                if (k == CONST || k == BVAR || k == SORT) { call(e); return; }
                if (!seen.add(e)) return;
                if (!call(e)) return;
                Obj.Ctor c = (Obj.Ctor) e;
                switch (k) {
                    case MDATA: go(c.get(1)); return;
                    case PROJ: go(c.get(2)); return;
                    case APP: if (!ext) go(c.get(0)); else applyFn(c.get(0)); go(c.get(1)); return;
                    case LAM: case PI: go(c.get(1)); go(c.get(2)); return;
                    case LET: go(c.get(1)); go(c.get(2)); go(c.get(3)); return;
                }
            }
        }.go(e);
        if (found[0] == null) return Obj.box(0);
        Interp.inc(found[0]);
        return new Obj.Ctor(1, new Object[]{found[0]}, null);
    }

    /** 디버깅용 간단 출력 */
    public static String show(Object e, int depth) {
        if (depth <= 0) return "…";
        Obj.Ctor c = (Obj.Ctor) e;
        switch (c.tag) {
            case BVAR: return "#" + c.get(0);
            case FVAR: return "fv";
            case MVAR: return "?m";
            case SORT: return "Sort";
            case CONST: return Dump.name(c.get(0));
            case APP: { StringBuilder sb = new StringBuilder("("); Object f = e; ArrayList<Object> as = new ArrayList<>(); while (kind(f) == APP) { as.add(get(f, 1)); f = get(f, 0); } sb.append(show(f, depth - 1)); for (int i = as.size() - 1; i >= 0; i--) sb.append(' ').append(show(as.get(i), depth - 1)); return sb.append(')').toString(); }
            case LAM: return "(fun " + Dump.name(c.get(0)) + " => " + show(c.get(2), depth - 1) + ")";
            case PI: return "(Π " + Dump.name(c.get(0)) + ", " + show(c.get(2), depth - 1) + ")";
            case LET: return "(let " + Dump.name(c.get(0)) + " := " + show(c.get(2), depth - 1) + "; " + show(c.get(3), depth - 1) + ")";
            case LIT: return String.valueOf(((Obj.Ctor) c.get(0)).get(0));
            case MDATA: return show(c.get(1), depth);
            case PROJ: return show(c.get(2), depth - 1) + "." + c.get(1);
        }
        return "?";
    }

    static Object[] arr(Object a) { Obj.Arr ar = (Obj.Arr) a; ar.forceAll(); return ar.data; }

    /** 반환값 참조를 센다 (입력을 그대로 돌려주는 경우 포함) */
    static Object ret(Object o) { Interp.inc(o); return o; }

    static void install(Prims P) {
        I = P.I;
        P.def("lean_expr_data", a -> data(a[0]));
        P.def("lean_expr_hash", a -> hash(a[0]));
        P.def("lean_expr_eqv", a -> Prims.bool(exprEq(a[0], a[1], false)));
        P.def("lean_expr_equal", a -> Prims.bool(exprEq(a[0], a[1], true)));
        P.def("lean_expr_lt", a -> Prims.bool(exprLt(a[0], a[1], false)));
        P.def("lean_expr_quick_lt", a -> Prims.bool(exprLt(a[0], a[1], true)));
        P.def("lean_level_eq", a -> Prims.bool(levelEq(a[0], a[1])));
        P.def("lean_expr_has_loose_bvar", a -> Prims.bool(a[1] instanceof Long l && hasLooseBVar(a[0], (int) (long) l)));
        P.def("lean_expr_instantiate1", a -> ret(instantiate(a[0], new Object[]{a[1]}, 0, 1, false)));
        P.def("lean_expr_instantiate", a -> { Obj.Arr s = (Obj.Arr) a[1]; return ret(instantiate(a[0], arr(s), 0, s.size, false)); });
        P.def("lean_expr_instantiate_rev", a -> { Obj.Arr s = (Obj.Arr) a[1]; return ret(instantiate(a[0], arr(s), 0, s.size, true)); });
        P.def("lean_expr_instantiate_range", a -> { Obj.Arr s = (Obj.Arr) a[3]; return ret(instantiate(a[0], arr(s), Prims.idx(a[1]), Prims.idx(a[2]), false)); });
        P.def("lean_expr_instantiate_rev_range", a -> { Obj.Arr s = (Obj.Arr) a[3]; return ret(instantiate(a[0], arr(s), Prims.idx(a[1]), Prims.idx(a[2]), true)); });
        P.def("lean_expr_abstract", a -> { Obj.Arr s = (Obj.Arr) a[1]; return ret(abstractCore(a[0], s.size, s)); });
        P.def("lean_expr_abstract_range", a -> { Obj.Arr s = (Obj.Arr) a[2]; return ret(abstractCore(a[0], Math.min(Prims.idx(a[1]), s.size), s)); });
        P.def("lean_expr_lift_loose_bvars", a -> ret((a[1] instanceof Long s && a[2] instanceof Long d) ? liftLooseBVars(a[0], (int) (long) s, (int) (long) d) : a[0]));
        P.def("lean_expr_lower_loose_bvars", a -> ret((a[1] instanceof Long s && a[2] instanceof Long d && s >= d) ? lowerLooseBVars(a[0], (int) (long) s, (int) (long) d) : a[0]));
        P.def("lean_replace_expr", a -> ret(replaceUser(a[0], a[1])));
        P.def("lean_find_expr", a -> find(a[0], a[1], false));
        P.def("lean_find_ext_expr", a -> find(a[0], a[1], true));
        P.def("lean_expr_dbg_to_string", a -> Obj.Str.of("<expr>"));
    }
}
