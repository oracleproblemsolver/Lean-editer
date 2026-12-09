package leanvm;

import java.util.*;
import static leanvm.ExprOps.*;
import static leanvm.Kernel.*;
import leanvm.Kernel.*;

/** library/constructions/{cases_on,no_confusion,projection}.cpp 이식 */
final class Constructions {
    final Kernel K;
    Constructions(Kernel K) { this.K = K; }

    Object mkUnit(Object l) { return mkConst(K.nm("PUnit"), list(List.of(l))); }
    Object mkUnitMk(Object l) { return mkConst(K.nm("PUnit.unit"), list(List.of(l))); }
    Object mkPiN(Object n, Object t, Object b) { return ExprOps.mkBinding(PI, n, t, b, 0); }
    Object mkLamN(Object n, Object t, Object b) { return ExprOps.mkBinding(LAM, n, t, b, 0); }
    Object mkPiUnit(Object C, Object unit) { return kind(C) == PI ? mkPiN(bName(C), bDom(C), mkPiUnit(bBody(C), unit)) : unit; }
    Object mkFunUnit(Object C, Object unit) { return kind(C) == PI ? mkLamN(bName(C), bDom(C), mkFunUnit(bBody(C), unit)) : unit; }

    boolean useUnsafe(Env env, Object e) {
        Set<Object> seen = Collections.newSetFromMap(new IdentityHashMap<>());
        ArrayDeque<Object> st = new ArrayDeque<>(); st.push(e);
        while (!st.isEmpty()) {
            Object x = st.pop();
            if (!seen.add(x)) continue;
            if (kind(x) == CONST) { Object info = env.find(constName(x)); if (info != null && ciIsUnsafe(info)) return true; continue; }
            pushKids(x, st);
        }
        return false;
    }
    /** 정의 선언 (hints: abbrev) */
    Object mkDefinitionInferringUnsafe(Env env, Object n, Object lps, Object t, Object v, Object hints) {
        boolean unsafe = useUnsafe(env, t) || useUnsafe(env, v);
        Object dv = K.exp("lean_mk_definition_val", n, lps, t, v, hints, unsafe ? 0L : 1L, list(List.of(n)));
        return rc(new Obj.Ctor(1, new Object[]{dv}, null));
    }
    Object levelsOf(Object lps) { ArrayList<Object> r = new ArrayList<>(); for (Object p : toList(lps)) r.add(K.mkLevelParam(p)); return list(r); }

    Object toTelescope(LCtx lctx, NGen g, Object e, ArrayList<Object> tel, Integer bi) {
        while (kind(e) == PI) {
            Object l = lctx.mkLocalDecl(g, bName(e), bDom(e), bi != null ? bi : binderInfo(e));
            tel.add(l);
            e = inst1(bBody(e), l);
        }
        return e;
    }
    Object toTelescopeWhnf(Env env, LCtx lctx, NGen g, Object type, ArrayList<Object> tel, Integer bi) {
        Object nt = K.new TC(env, lctx, SAFE_SAFE).whnf(type);
        while (kind(nt) == PI) {
            type = nt;
            Object l = lctx.mkLocalDecl(g, bName(type), bDom(type), bi != null ? bi : binderInfo(type));
            tel.add(l);
            type = inst1(bBody(type), l);
            nt = K.new TC(env, lctx, SAFE_SAFE).whnf(type);
        }
        return type;
    }

    // ---------------- casesOn ----------------
    Object mkCasesOn(Env env, Object n) {
        Object indInfo = env.get(n);
        if (ciKind(indInfo) != CI_INDUCT) throw K.kex(env.env, "error in 'casesOn' generation, '" + nameStr(n) + "' is not an inductive datatype");
        Object casesOnName = K.nameStr(n, "casesOn");
        LCtx lctx = K.new LCtx(null);
        NGen ngen = K.new NGen("_cnstr_fresh");
        Object recName = K.nameStr(n, "rec");
        Object recInfo = env.get(recName);
        int nIdx = recNIndices(recInfo), nMinors = recNMinors(recInfo), nMotives = recNMotives(recInfo), nParams = recNParams(recInfo);
        ArrayList<Object> indNames = toList(recAll(recInfo));
        ArrayList<Object> recFVars = new ArrayList<>();
        Object recType = ciType(recInfo);
        while (kind(recType) == PI) {
            Object l = lctx.mkLocalDecl(ngen, bName(recType), bDom(recType), binderInfo(recType));
            recType = inst1(bBody(recType), l);
            recFVars.add(l);
        }
        Object lvls = levelsOf(ciLParams(recInfo));
        boolean elimToProp = length(ciLParams(recInfo)) == length(ciLParams(indInfo));
        Object elimLvl = elimToProp ? K.levelZero() : ((Obj.Ctor) lvls).get(0);
        Object unit = mkUnit(elimLvl), star = mkUnitMk(elimLvl);
        ArrayList<Object> casesOnParams = new ArrayList<>(), recArgs = new ArrayList<>();
        Object recCnst = mkConst(recName, lvls);
        for (int i = 0; i < nParams; i++) { casesOnParams.add(recFVars.get(i)); recArgs.add(recFVars.get(i)); }
        ArrayList<Object> Cids = new ArrayList<>();
        int i = nParams;
        Object CmainId = null;
        for (int j = 0; j < nMotives; j++) {
            Cids.add(get(recFVars.get(i), 0));
            if (j < indNames.size() && nameEq(indNames.get(j), n)) {
                casesOnParams.add(recFVars.get(i)); recArgs.add(recFVars.get(i));
                CmainId = get(recFVars.get(i), 0);
            } else recArgs.add(mkFunUnit(lctx.getDecl(recFVars.get(i)).type, unit));
            i++;
        }
        for (int k = 0; k < nIdx + 1; k++) casesOnParams.add(recFVars.get(nParams + nMotives + nMinors + k));
        final Object mainId = CmainId;
        java.util.function.BiConsumer<Object, Boolean> processMinor = (minor, isMain) -> {
            ArrayList<Object> nonRec = new ArrayList<>(), mps = new ArrayList<>();
            LDecl md = lctx.getDecl(minor);
            Object mt = md.type;
            while (kind(mt) == PI) {
                Object cur = bDom(mt);
                Object local = lctx.mkLocalDecl(ngen, bName(mt), cur, binderInfo(mt));
                Object it = cur;
                while (kind(it) == PI) it = bBody(it);
                Object fn = getAppFn(it);
                boolean tfArg = false;
                if (kind(fn) == FVAR) for (Object c : Cids) if (nameEq(c, get(fn, 0))) { tfArg = true; break; }
                if (tfArg) {
                    if (nameEq(get(fn, 0), mainId)) mps.add(local);
                    else mps.add(lctx.mkLocalDecl(ngen, bName(mt), mkPiUnit(cur, unit), binderInfo(mt)));
                } else { mps.add(local); if (isMain) nonRec.add(local); }
                mt = inst1(bBody(mt), local);
            }
            if (isMain) {
                Object newC = lctx.mkLocalDecl(ngen, md.userName, lctx.mkPi(nonRec, mt), md.bi);
                casesOnParams.add(newC);
                recArgs.add(lctx.mkLambda(mps, mkAppN(newC, nonRec)));
            } else recArgs.add(lctx.mkLambda(mps, star));
        };
        int minorIdx = 0;
        for (Object Jn : indNames) {
            Object Jinfo = env.get(Jn);
            int nc = length(indCtors(Jinfo));
            for (int k = 0; k < nc; k++) { processMinor.accept(recFVars.get(nParams + nMotives + minorIdx), nameEq(Jn, n)); minorIdx++; }
        }
        for (; minorIdx < nMinors; minorIdx++) processMinor.accept(recFVars.get(nParams + nMotives + minorIdx), false);
        for (int k = 0; k < nIdx + 1; k++) recArgs.add(recFVars.get(nParams + nMotives + nMinors + k));
        Object type = lctx.mkPi(casesOnParams, recType);
        Object value = lctx.mkLambda(casesOnParams, mkAppN(recCnst, recArgs));
        return mkDefinitionInferringUnsafe(env, casesOnName, ciLParams(recInfo), type, value, Obj.box(1));
    }

    // ---------------- noConfusionType ----------------
    Object mkNoConfusionType(Env env, Object n) {
        Object indInfo = env.get(n);
        LCtx lctx = K.new LCtx(null);
        NGen ngen = K.new NGen("_cnstr_fresh");
        int nparams = indNParams(indInfo);
        Object casesInfo = env.get(K.nameStr(n, "casesOn"));
        Object lps = ciLParams(casesInfo);
        Object plvl = K.mkLevelParam(((Obj.Ctor) lps).get(0));
        Object ilvls = levelsOf(((Obj.Ctor) lps).get(1));
        Object rlvl = plvl;
        Object indType = K.new TC(env, lctx, SAFE_SAFE).instantiateTypeLParams(indInfo, toList(ilvls));
        ArrayList<Object> args = new ArrayList<>();
        indType = toTelescopeWhnf(env, lctx, ngen, indType, args, 1);
        indType = K.new TC(env, lctx, SAFE_SAFE).whnf(indType);
        if (kind(indType) != SORT || args.size() < nparams) throw corrupted(env, n);
        int nindices = indNIndices(indInfo);
        Object I0 = mkAppN(mkConst(n, ilvls), args);
        Object P = lctx.mkLocalDecl(ngen, K.nm("P"), mkSort(plvl), 0);
        args.add(P);
        Object v1 = lctx.mkLocalDecl(ngen, K.nm("v1"), I0, 0);
        Object v2 = lctx.mkLocalDecl(ngen, K.nm("v2"), I0, 0);
        args.add(v1); args.add(v2);
        Object R = mkSort(rlvl);
        Object Pres = P;
        Object nctName = K.nameStr(n, "noConfusionType");
        Object nctType = lctx.mkPi(args, R);
        ArrayList<Object> tfArgs = new ArrayList<>();
        for (int i = nparams; i < nparams + nindices; i++) tfArgs.add(args.get(i));
        tfArgs.add(v1);
        Object typeFormer = lctx.mkLambda(tfArgs, R);
        Object clvls = cons(mkLevelSucc(rlvl), ilvls);
        Object casesOn = mkApp(mkAppN(mkConst(ciName(casesInfo), clvls), args, 0, nparams), typeFormer);
        casesOn = mkAppN(casesOn, args, nparams, nindices);
        Object co1 = mkApp(casesOn, v1), co2 = mkApp(casesOn, v2);
        Object t1 = K.new TC(env, lctx, SAFE_SAFE).infer(co1);
        Object t2 = K.new TC(env, lctx, SAFE_SAFE).infer(co2);
        ArrayList<Object> outer = new ArrayList<>();
        int idx1 = 0;
        while (kind(t1) == PI) {
            ArrayList<Object> m1 = new ArrayList<>();
            toTelescopeWhnf(env, lctx, ngen, bDom(t1), m1, null);
            Object ct2 = t2;
            ArrayList<Object> inner = new ArrayList<>();
            int idx2 = 0;
            while (kind(ct2) == PI) {
                ArrayList<Object> m2 = new ArrayList<>();
                toTelescopeWhnf(env, lctx, ngen, bDom(ct2), m2, null);
                if (idx1 != idx2) inner.add(lctx.mkLambda(m2, Pres));
                else {
                    if (m1.size() != m2.size()) throw corrupted(env, n);
                    ArrayList<Object> hyps = new ArrayList<>();
                    for (int i = 0; i < m1.size(); i++) {
                        Object lhs = m1.get(i), rhs = m2.get(i);
                        Object lt = lctx.getDecl(lhs).type;
                        if (!K.new TC(env, lctx, SAFE_SAFE).isProp(lt)) {
                            Object rt = lctx.getDecl(rhs).type;
                            Object l = sortLevel(K.new TC(env, lctx, SAFE_SAFE).ensureType(lt));
                            Object hType;
                            if (K.new TC(env, lctx, SAFE_SAFE).isDefEq(lt, rt)) hType = mkAppN(mkConst(K.nm("Eq"), list(List.of(l))), List.of(lt, lhs, rhs));
                            else hType = mkAppN(mkConst(K.nm("HEq"), list(List.of(l))), List.of(lt, lhs, rt, rhs));
                            Object un = lctx.getDecl(lhs).userName;
                            hyps.add(lctx.mkLocalDecl(ngen, K.exp("lean_name_append_after", un, Obj.Str.of("_eq")), hType, 0));
                        }
                    }
                    inner.add(lctx.mkLambda(m2, K.arrow(lctx.mkPi(hyps, P), Pres)));
                }
                idx2++;
                ct2 = bBody(ct2);
            }
            outer.add(lctx.mkLambda(m1, mkAppN(co2, inner)));
            idx1++;
            t1 = bBody(t1);
        }
        Object val = lctx.mkLambda(args, mkAppN(co1, outer));
        return mkDefinitionInferringUnsafe(env, nctName, lps, nctType, val, Obj.box(1));
    }
    RuntimeException corrupted(Env env, Object n) { return K.kex(env.env, "error in 'noConfusion' generation, '" + nameStr(n) + "' inductive datatype declaration is corrupted"); }

    // ---------------- noConfusion ----------------
    Object mkNoConfusion(Env env, Object n) {
        LCtx lctx = K.new LCtx(null);
        NGen ngen = K.new NGen("_cnstr_fresh");
        Object indInfo = env.get(n);
        int nparams = indNParams(indInfo);
        Object nctInfo = env.get(K.nameStr(n, "noConfusionType"));
        Object casesInfo = env.get(K.nameStr(n, "casesOn"));
        Object lps = ciLParams(nctInfo);
        Object ls = levelsOf(lps);
        TC tc0 = K.new TC(env, lctx, SAFE_SAFE);
        Object nctType = tc0.instantiateTypeLParams(nctInfo, toList(ls));
        ArrayList<Object> args = new ArrayList<>();
        toTelescope(lctx, ngen, nctType, args, 1);
        int nindices = args.size() - nparams - 3;
        Object range = mkAppN(mkConst(ciName(nctInfo), ls), args);
        Object P = args.get(args.size() - 3), v1 = args.get(args.size() - 2), v2 = args.get(args.size() - 1);
        Object vType = lctx.getDecl(v1).type;
        Object vLvl = sortLevel(K.new TC(env, lctx, SAFE_SAFE).ensureType(vType));
        Object eqV = mkApp(mkConst(K.nm("Eq"), list(List.of(vLvl))), vType);
        Object H12 = lctx.mkLocalDecl(ngen, K.nm("h12"), mkAppN(eqV, List.of(v1, v2)), 0);
        args.add(H12);
        Object ncName = K.nameStr(n, "noConfusion");
        Object ncTy = lctx.mkPi(args, range);
        Object H11 = lctx.mkLocalDecl(ngen, K.nm("h11"), mkAppN(eqV, List.of(v1, v1)), 0);
        ArrayList<Object> tfArgs = new ArrayList<>();
        for (int i = nparams; i < nparams + nindices; i++) tfArgs.add(args.get(i));
        tfArgs.add(v1);
        ArrayList<Object> nctArgs = new ArrayList<>();
        for (int i = 0; i < nparams + nindices; i++) nctArgs.add(args.get(i));
        nctArgs.add(P); nctArgs.add(v1); nctArgs.add(v1);
        Object nctApp = mkAppN(mkConst(ciName(nctInfo), ls), nctArgs);
        Object typeFormer = lctx.mkLambda(tfArgs, nctApp);
        Object casesOn = mkApp(mkAppN(mkConst(ciName(casesInfo), ls), args, 0, nparams), typeFormer);
        casesOn = mkApp(mkAppN(casesOn, args, nparams, nindices), v1);
        Object cot = K.new TC(env, lctx, SAFE_SAFE).infer(casesOn);
        while (kind(cot) == PI) {
            ArrayList<Object> margs = new ArrayList<>();
            toTelescopeWhnf(env, lctx, ngen, bDom(cot), margs, null);
            Object H = margs.get(margs.size() - 1);
            Object Ht = lctx.getDecl(H).type;
            ArrayList<Object> refl = new ArrayList<>();
            while (kind(Ht) == PI) {
                ArrayList<Object> ea = getAppArgs(bDom(Ht));
                Object eqFn = getAppFn(bDom(Ht));
                if (nameEq(constName(eqFn), K.nm("Eq"))) refl.add(mkAppN(mkConst(K.nm("Eq.refl"), constLevels(eqFn)), List.of(ea.get(0), ea.get(2))));
                else refl.add(mkAppN(mkConst(K.nm("HEq.refl"), constLevels(eqFn)), List.of(ea.get(0), ea.get(1))));
                Ht = bBody(Ht);
            }
            casesOn = mkApp(casesOn, lctx.mkLambda(margs, mkAppN(H, refl)));
            cot = bBody(cot);
        }
        Object gen = lctx.mkLambda(List.of(H11), casesOn);
        Object eqRecL1 = ((Obj.Ctor) ls).get(0);
        Object eqRec = mkAppN(mkConst(K.nm("Eq.ndrec"), list(List.of(eqRecL1, vLvl))), List.of(vType, v1));
        Object a = lctx.mkLocalDecl(ngen, K.nm("a"), vType, 0);
        Object H1a = lctx.mkLocalDecl(ngen, K.nm("h1a"), mkAppN(eqV, List.of(v1, a)), 0);
        nctArgs.remove(nctArgs.size() - 1);
        nctArgs.add(a);
        Object nctApp1a = mkAppN(mkConst(ciName(nctInfo), ls), nctArgs);
        Object recTF = lctx.mkLambda(List.of(a), lctx.mkPi(List.of(H1a), nctApp1a));
        eqRec = mkApp(mkAppN(eqRec, List.of(recTF, gen, v2, H12)), H12);
        Object val = lctx.mkLambda(args, eqRec);
        return mkDefinitionInferringUnsafe(env, ncName, lps, ncTy, val, Obj.box(1));
    }

    // ---------------- projections ----------------
    static boolean isPropType(Object type) { while (kind(type) == PI) type = bBody(type); return kind(type) == SORT && isZero(sortLevel(type)); }
    Object mkProjections(Object envObj, Object n, List<Object> projNames, boolean instImplicit) {
        Env env = K.new Env(envObj);
        LCtx lctx = K.new LCtx(null);
        NGen ngen = K.new NGen("_cnstr_fresh");
        Object indInfo = env.get(n);
        if (ciKind(indInfo) != CI_INDUCT) throw K.kex(env.env, "projection generation, '" + nameStr(n) + "' is not an inductive datatype");
        int nparams = indNParams(indInfo);
        if (indNIndices(indInfo) > 0) throw K.kex(env.env, "projection generation, '" + nameStr(n) + "' is an indexed inductive datatype family");
        if (length(indCtors(indInfo)) != 1) throw K.kex(env.env, "projection generation, '" + nameStr(n) + "' does not have a single constructor");
        Object cnstrInfo = env.get(((Obj.Ctor) indCtors(indInfo)).get(0));
        Object ct = ciType(cnstrInfo), cto = ct;
        boolean isPredicate = isPropType(ciType(indInfo));
        Object lvlParams = ciLParams(indInfo);
        Object lvls = levelsOf(lvlParams);
        ArrayList<Object> params = new ArrayList<>();
        for (int i = 0; i < nparams; i++) {
            if (kind(ct) != PI) throw K.kex(env.env, "projection generation, '" + nameStr(n) + "' is an ill-formed inductive datatype");
            int bi = binderInfo(ct), biOrig = binderInfo(cto);
            Object type = bDom(ct), typeOrig = bDom(cto);
            boolean outParam = isConstOf(getAppFn(typeOrig), K.nm("outParam"));
            if (biOrig != 3 && !outParam) bi = 0;
            else if (biOrig == 3 && instImplicit) bi = 1;
            Object p = lctx.mkLocalDecl(ngen, bName(ct), type, bi);
            ct = inst1(bBody(ct), p);
            cto = bBody(cto);
            params.add(p);
        }
        Object CA = mkAppN(mkConst(n, lvls), params);
        Object c = lctx.mkLocalDecl(ngen, K.nm("self"), CA, instImplicit ? 3 : 0);
        Object it = ct;
        while (kind(it) == PI) { Object l = lctx.mkLocalDecl(ngen, bName(it), bDom(it), binderInfo(it)); it = inst1(bBody(it), l); }
        int i = 0;
        Env newEnv = env.copy();
        for (Object pn : projNames) {
            if (kind(ct) != PI) throw K.kex(env.env, "generating projection '" + nameStr(pn) + "', '" + nameStr(n) + "' does not have sufficient data");
            Object resultType = K.exp("lean_expr_consume_type_annotations", bDom(ct));
            boolean isProp = K.new TC(newEnv, lctx, SAFE_SAFE).isProp(resultType);
            if (isPredicate && !isProp) throw K.kex(env.env, "failed to generate projection '" + nameStr(pn) + "' for '" + nameStr(n) + "', type is an inductive predicate, but field is not a proposition");
            ArrayList<Object> pargs = new ArrayList<>(params); pargs.add(c);
            Object projType = lctx.mkPi(pargs, resultType);
            projType = inferImplicit(projType, nparams, false);
            Object projVal = lctx.mkLambda(pargs, mkProj(n, Obj.box(i), c));
            Object decl;
            if (isProp) {
                boolean unsafe = useUnsafe(env, projType) || useUnsafe(env, projVal);
                if (unsafe) decl = rc(new Obj.Ctor(3, new Object[]{K.exp("lean_mk_opaque_val", pn, lvlParams, projType, projVal, 1L, list(List.of(pn)))}, null));
                else decl = rc(new Obj.Ctor(2, new Object[]{K.exp("lean_mk_theorem_val", pn, lvlParams, projType, projVal, list(List.of(pn)))}, null));
            } else decl = mkDefinitionInferringUnsafe(env, pn, lvlParams, projType, projVal, Obj.box(1));
            newEnv = K.new Env(K.addDecl(newEnv.env, decl, true));
            if (!instImplicit && !isProp) newEnv = K.new Env(K.exp("lean_set_reducibility_status", newEnv.env, pn, 0L));
            newEnv = K.new Env(K.exp("lean_add_projection_info", newEnv.env, pn, ciName(cnstrInfo), Obj.box(nparams), Obj.box(i), instImplicit ? 1L : 0L));
            Object proj = mkApp(mkAppN(mkConst(pn, lvls), params), c);
            ct = inst1(bBody(ct), proj);
            i++;
        }
        return newEnv.env;
    }

    static void install(Prims P, Kernel K) {
        Constructions C = new Constructions(K);
        P.def("lean_mk_cases_on", a -> K.catching(a[0], () -> C.mkCasesOn(K.new Env(a[0]), a[1])));
        P.def("lean_mk_no_confusion_type", a -> K.catching(a[0], () -> C.mkNoConfusionType(K.new Env(a[0]), a[1])));
        P.def("lean_mk_no_confusion", a -> K.catching(a[0], () -> C.mkNoConfusion(K.new Env(a[0]), a[1])));
        P.def("lean_mk_projections", a -> K.catching(a[0], () -> C.mkProjections(a[0], a[1], toList(a[2]), (Long) a[3] != 0)));
        // 옛 코드 생성기: 아직 이식 전. 컴파일 없이 통과 (증명 검사에는 영향 없음, #eval 은 사용자 정의 함수에서 실패)
        P.def("lean_compile_decls", a -> new Obj.Ctor(1, new Object[]{a[0]}, null));
    }
}
