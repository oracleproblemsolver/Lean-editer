package leanvm;

import java.util.*;
import static leanvm.ExprOps.*;

/** kernel/instantiate_mvars.cpp 이식 */
final class MVarOps {
    final Interp I;
    Object mctx;
    final IdentityHashMap<Object, Object> lcache = new IdentityHashMap<>(), cache = new IdentityHashMap<>();
    final HashSet<String> normalized = new HashSet<>();
    final ArrayList<Object> saved = new ArrayList<>();

    MVarOps(Interp I, Object mctx) { this.I = I; this.mctx = mctx; }

    Object exp(String c, Object... a) {
        String impl = I.exportImpl.get(c);
        if (impl == null) throw new Interp.LeanError("export 없음 " + c);
        return I.call(impl, a);
    }
    Object getL(Object mid) { Interp.inc(mctx); Interp.inc(mid); return exp("lean_get_lmvar_assignment", mctx, mid); }
    void assignL(Object mid, Object v) { Interp.inc(mid); Interp.inc(v); mctx = exp("lean_assign_lmvar", mctx, mid, v); }
    Object getE(Object mid) { Interp.inc(mctx); Interp.inc(mid); return exp("lean_get_mvar_assignment", mctx, mid); }
    Object getD(Object mid) { Interp.inc(mctx); Interp.inc(mid); return exp("lean_get_delayed_mvar_assignment", mctx, mid); }
    void assignE(Object mid, Object v) { Interp.inc(mid); Interp.inc(v); mctx = exp("lean_assign_mvar", mctx, mid, v); }

    Object level(Object l) {
        if (!levelHasMVar(l)) return l;
        Object c = lcache.get(l); if (c != null) return c;
        Obj.Ctor x = (Obj.Ctor) l; Object r;
        switch (x.tag) {
            case LSUCC: { Object a = level(x.get(0)); r = a == x.get(0) ? l : mkLevelSucc(a); break; }
            case LMAX: case LIMAX: { Object a = level(x.get(0)), b = level(x.get(1)); r = (a == x.get(0) && b == x.get(1)) ? l : (x.tag == LMAX ? Kernel.mkMax(a, b) : Kernel.mkIMax(a, b)); break; }
            case LMVAR: {
                Object o = getL(x.get(0));
                if (!(o instanceof Obj.Ctor some)) return l;
                Object a = some.get(0);
                if (!levelHasMVar(a)) return a;
                Object an = level(a);
                if (an != a) { saved.add(a); assignL(x.get(0), an); }
                return an;
            }
            default: return l;
        }
        lcache.put(l, r);
        return r;
    }
    Object levels(Object ls) {
        ArrayList<Object> v = new ArrayList<>(); boolean ch = false;
        for (Object x = ls; x instanceof Obj.Ctor c; x = c.get(1)) { Object n = level(c.get(0)); ch |= n != c.get(0); v.add(n); }
        if (!ch) return ls;
        Object r = Obj.box(0);
        for (int i = v.size() - 1; i >= 0; i--) { Interp.inc(v.get(i)); r = new Obj.Ctor(1, new Object[]{v.get(i), r}, null); }
        return r;
    }

    String key(Object n) { return Dump.name(n); }

    Object assignment(Object mid) {
        Object o = getE(mid);
        if (!(o instanceof Obj.Ctor some)) return null;
        Object a = some.get(0);
        String k = key(mid);
        if (!hasMVar(a) || normalized.contains(k)) return a;
        normalized.add(k);
        Object an = visit(a);
        if (an != a) { saved.add(a); assignE(mid, an); }
        return an;
    }

    static Object revApp(Object f, ArrayList<Object> revArgs, int n) {
        Object r = f;
        for (int i = n - 1; i >= 0; i--) r = mkApp(r, revArgs.get(i));
        return r;
    }

    /** kernel apply_beta(f, num_rev_args, rev_args, preserve_data, zeta) */
    static Object applyBeta(Object f, ArrayList<Object> rev, boolean preserveData, boolean zeta) {
        if (rev.isEmpty()) return f;
        return betaRec(f, 0, rev, preserveData, zeta);
    }
    static Object betaRec(Object e, int i, ArrayList<Object> rev, boolean pd, boolean zeta) {
        int n = rev.size();
        int k = kind(e);
        if (k == LAM) {
            if (i + 1 < n) return betaRec(get(e, 2), i + 1, rev, pd, zeta);
            return instantiate(get(e, 2), rev.toArray(), 0, n, false);
        } else if (k == LET && zeta && i < n) {
            return betaRec(instantiate(get(e, 3), new Object[]{get(e, 2)}, 0, 1, false), i, rev, pd, zeta);
        } else if (k == MDATA && !pd) {
            return betaRec(get(e, 1), i, rev, pd, zeta);
        }
        int m = n - i;
        Object[] tail = rev.subList(m, n).toArray();
        Object b = instantiate(e, tail, 0, i, false);
        ArrayList<Object> r2 = new ArrayList<>(rev.subList(0, m));
        return revApp(b, r2, m);
    }

    Object visitArgs(Object e, ArrayList<Object> args) {
        Object cur = e;
        while (kind(cur) == APP) { args.add(visit(get(cur, 1))); cur = get(cur, 0); }
        return cur;
    }

    Object visitApp(Object e) {
        Object f = e; while (kind(f) == APP) f = get(f, 0);
        if (kind(f) != MVAR) {
            ArrayList<Object> args = new ArrayList<>();
            Object head = visitArgs(e, args);
            return revApp(visit(head), args, args.size());
        }
        Object mid = get(f, 0);
        Object fn = assignment(mid);
        if (fn != null) {
            ArrayList<Object> args = new ArrayList<>();
            visitArgs(e, args);
            return applyBeta(fn, args, false, true);
        }
        Object d = getD(mid);
        if (!(d instanceof Obj.Ctor some)) { ArrayList<Object> args = new ArrayList<>(); Object h = visitArgs(e, args); return revApp(h, args, args.size()); }
        Obj.Ctor da = (Obj.Ctor) some.get(0);
        Obj.Arr fvars = (Obj.Arr) da.get(0); Object pending = da.get(1);
        int nargs = 0; for (Object x = e; kind(x) == APP; x = get(x, 0)) nargs++;
        if (fvars.size > nargs) { ArrayList<Object> args = new ArrayList<>(); Object h = visitArgs(e, args); return revApp(h, args, args.size()); }
        Object val = assignment(pending);
        if (val == null || hasExprMVar(val)) { ArrayList<Object> args = new ArrayList<>(); Object h = visitArgs(e, args); return revApp(h, args, args.size()); }
        ArrayList<Object> args = new ArrayList<>();
        visitArgs(e, args);
        int sz = fvars.size, off0 = args.size() - sz;
        Object valNew = sz == 0 ? val : replace(val, (m, off) -> {
            if (!hasFVar(m)) return m;
            if (kind(m) == FVAR) {
                Object fid = get(m, 0);
                for (int i = sz - 1; i >= 0; i--) if (RT.nameEq(get(fvars.get(i), 0), fid)) return liftLooseBVars(args.get(off0 + sz - i - 1), 0, off);
            }
            return null;
        });
        return revApp(valNew, args, args.size() - sz);
    }

    Object visit(Object e) {
        if (!hasMVar(e)) return e;
        Object c = cache.get(e); if (c != null) return c;
        Obj.Ctor x = (Obj.Ctor) e; Object r;
        switch (x.tag) {
            case SORT: { Object l = level(x.get(0)); r = l == x.get(0) ? e : mkSort(l); break; }
            case CONST: { Object ls = levels(x.get(1)); r = ls == x.get(1) ? e : mkConst(x.get(0), ls); break; }
            case MVAR: { Object a = assignment(x.get(0)); return a != null ? a : e; }
            case MDATA: { Object a = visit(x.get(1)); r = a == x.get(1) ? e : mkMData(x.get(0), a); break; }
            case PROJ: { Object a = visit(x.get(2)); r = a == x.get(2) ? e : mkProj(x.get(0), x.get(1), a); break; }
            case APP: r = visitApp(e); break;
            case LAM: case PI: { Object a = visit(x.get(1)), b = visit(x.get(2)); r = (a == x.get(1) && b == x.get(2)) ? e : mkBinding(x.tag, x.get(0), a, b, binderInfo(e)); break; }
            case LET: { Object a = visit(x.get(1)), b = visit(x.get(2)), d = visit(x.get(3)); r = (a == x.get(1) && b == x.get(2) && d == x.get(3)) ? e : mkLet(x.get(0), a, b, d, letNonDep(e)); break; }
            default: r = e;
        }
        cache.put(e, r);
        return r;
    }

    static void install(Prims P) {
        P.def("lean_instantiate_expr_mvars", a -> { MVarOps m = new MVarOps(P.I, a[0]); Object r = m.visit(a[1]); Interp.inc(r); return new Obj.Ctor(0, new Object[]{m.mctx, r}, null); });
        P.def("lean_instantiate_level_mvars", a -> { MVarOps m = new MVarOps(P.I, a[0]); Object r = m.level(a[1]); Interp.inc(r); return new Obj.Ctor(0, new Object[]{m.mctx, r}, null); });
    }
}
