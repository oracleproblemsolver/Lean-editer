package leanvm;

import java.util.*;
import static leanvm.ExprOps.*;
import static leanvm.Kernel.*;
import leanvm.Kernel.*;

/** kernel/inductive.cpp: add_inductive_fn + elim_nested_inductive 이식 */
final class Inductive {
    final Kernel K;
    Inductive(Kernel K) { this.K = K; }

    // InductiveType {name, type, ctors : List Constructor}, Constructor {name, type}
    static Object itName(Object t) { return ((Obj.Ctor) t).get(0); }
    static Object itType(Object t) { return ((Obj.Ctor) t).get(1); }
    static ArrayList<Object> itCtors(Object t) { return toList(((Obj.Ctor) t).get(2)); }
    static Object cName(Object c) { return ((Obj.Ctor) c).get(0); }
    static Object cType(Object c) { return ((Obj.Ctor) c).get(1); }
    static Object mkIT(Object n, Object t, List<Object> cs) { return rc(new Obj.Ctor(0, new Object[]{n, t, list(cs)}, null)); }
    static Object mkCtor(Object n, Object t) { return rc(new Obj.Ctor(0, new Object[]{n, t}, null)); }

    Object recName(Object I) { return K.nameStr(I, "rec"); }

    // ===================================================================
    final class AddInductive {
        final Env env;
        final NGen ngen = K.new NGen("_ind_fresh");
        final LCtx lctx = K.new LCtx(null);
        final Object lparams; final List<Object> lparamList;
        final int nparams; final boolean isUnsafe; final int nnested;
        final ArrayList<Object> indTypes;
        final ArrayList<Integer> nindices = new ArrayList<>();
        Object resultLevel; ArrayList<Object> levels; Object levelsList; boolean isNotZero;
        final ArrayList<Object> params = new ArrayList<>(), indConsts = new ArrayList<>();
        Object elimLevel; boolean kTarget;
        final class RecInfo { Object C; ArrayList<Object> minors = new ArrayList<>(), indices = new ArrayList<>(); Object major; }
        final ArrayList<RecInfo> recInfos = new ArrayList<>();

        AddInductive(Env env, Object lparams, Object nparamsObj, List<Object> types, boolean isUnsafe, int nnested) {
            this.env = env; this.lparams = lparams; this.lparamList = toList(lparams);
            if (!(nparamsObj instanceof Long)) throw K.kex(env.env, "invalid inductive datatype, number of parameters is too big");
            this.nparams = (int) (long) (Long) nparamsObj; this.isUnsafe = isUnsafe; this.nnested = nnested;
            this.indTypes = new ArrayList<>(types);
        }
        TC tc() { return K.new TC(env, lctx, isUnsafe ? SAFE_UNSAFE : SAFE_SAFE); }
        Object paramType(int i) { return lctx.getDecl(params.get(i)).type; }
        Object mkLocal(Object n, Object t, int bi) { return lctx.mkLocalDecl(ngen, n, K.exp("lean_expr_consume_type_annotations", t), bi); }
        Object mkLocalFor(Object t) { return lctx.mkLocalDecl(ngen, bName(t), K.exp("lean_expr_consume_type_annotations", bDom(t)), binderInfo(t)); }
        Object whnf(Object t) { return tc().whnf(t); }
        Object inferType(Object t) { return tc().infer(t); }
        boolean isDefEq(Object a, Object b) { return tc().isDefEq(a, b); }
        Object mkPi(List<Object> fv, Object e) { return lctx.mkPi(fv, e); }
        Object mkLambda(List<Object> fv, Object e) { return lctx.mkLambda(fv, e); }

        void checkInductiveTypes() {
            levels = new ArrayList<>();
            for (Object p : lparamList) levels.add(K.mkLevelParam(p));
            levelsList = list(levels);
            boolean first = true;
            for (Object it : indTypes) {
                Object type = itType(it);
                env.checkName(itName(it));
                env.checkName(recName(itName(it)));
                K.checkNoMetavarNoFVar(env, itName(it), type);
                tc().check(type, lparamList);
                nindices.add(0);
                int i = 0;
                type = whnf(type);
                while (kind(type) == PI) {
                    if (i < nparams) {
                        if (first) {
                            Object p = mkLocalFor(type);
                            params.add(p);
                            type = inst1(bBody(type), p);
                        } else {
                            if (!isDefEq(bDom(type), paramType(i))) throw K.kex(env.env, "parameters of all inductive datatypes must match");
                            type = inst1(bBody(type), params.get(i));
                        }
                        i++;
                    } else {
                        Object loc = mkLocalFor(type);
                        type = inst1(bBody(type), loc);
                        nindices.set(nindices.size() - 1, nindices.get(nindices.size() - 1) + 1);
                    }
                    type = whnf(type);
                }
                if (i != nparams) throw K.kex(env.env, "number of parameters mismatch in inductive datatype declaration");
                type = tc().ensureSort(type, type);
                if (first) { resultLevel = sortLevel(type); isNotZero = Kernel.isNotZero(resultLevel); }
                else if (!K.isEquivalent(sortLevel(type), resultLevel)) throw K.kex(env.env, "mutually inductive types must live in the same universe");
                indConsts.add(mkConst(itName(it), levelsList));
                first = false;
            }
        }
        boolean isIndOcc(Object e) {
            if (kind(e) != CONST) return false;
            for (Object c : indConsts) if (nameEq(constName(e), constName(c))) return true;
            return false;
        }
        boolean hasIndOcc(Object t) {
            Set<Object> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            ArrayDeque<Object> st = new ArrayDeque<>(); st.push(t);
            while (!st.isEmpty()) {
                Object x = st.pop();
                if (!seen.add(x)) continue;
                if (isIndOcc(x)) return true;
                pushKids(x, st);
            }
            return false;
        }
        boolean isRec() {
            for (Object it : indTypes) for (Object c : itCtors(it)) {
                Object t = cType(c);
                while (kind(t) == PI) { if (hasIndOcc(bDom(t))) return true; t = bBody(t); }
            }
            return false;
        }
        boolean isReflexive() {
            for (Object it : indTypes) for (Object c : itCtors(it)) {
                Object t = cType(c);
                while (kind(t) == PI) {
                    Object at = bDom(t);
                    if (kind(at) == PI && hasIndOcc(at)) return true;
                    Object loc = mkLocalFor(t);
                    t = inst1(bBody(t), loc);
                }
            }
            return false;
        }
        Object allNames() { ArrayList<Object> r = new ArrayList<>(); for (Object it : indTypes) r.add(itName(it)); return list(r); }
        void declareInductiveTypes() {
            boolean rec = isRec(), refl = isReflexive();
            Object all = allNames();
            for (int idx = 0; idx < indTypes.size(); idx++) {
                Object it = indTypes.get(idx);
                ArrayList<Object> cn = new ArrayList<>();
                for (Object c : itCtors(it)) cn.add(cName(c));
                Object v = K.exp("lean_mk_inductive_val", itName(it), lparams, itType(it), Obj.box(nparams), Obj.box(nindices.get(idx)), all, list(cn), Obj.box(nnested), rec ? 1L : 0L, isUnsafe ? 1L : 0L, refl ? 1L : 0L);
                env.addCore(K.mkCI(CI_INDUCT, v));
            }
        }
        boolean isValidIndApp(Object t, int i) {
            ArrayList<Object> args = getAppArgs(t);
            Object I0 = getAppFn(t);
            if (!exprEq(I0, indConsts.get(i), false) || args.size() != nparams + nindices.get(i)) return false;
            for (int k = 0; k < nparams; k++) if (!exprEq(params.get(k), args.get(k), false)) return false;
            for (int k = nparams; k < args.size(); k++) if (hasIndOcc(args.get(k))) return false;
            return true;
        }
        int isValidIndApp(Object t) { for (int i = 0; i < indTypes.size(); i++) if (isValidIndApp(t, i)) return i; return -1; }
        int isRecArgument(Object t) {
            t = whnf(t);
            while (kind(t) == PI) { Object loc = mkLocalFor(t); t = whnf(inst1(bBody(t), loc)); }
            return isValidIndApp(t);
        }
        void checkPositivity(Object t, Object cn, int argIdx) {
            t = whnf(t);
            if (!hasIndOcc(t)) return;
            if (kind(t) == PI) {
                if (hasIndOcc(bDom(t))) throw K.kex(env.env, "arg #" + (argIdx + 1) + " of '" + nameStr(cn) + "' has a non positive occurrence of the datatypes being declared");
                Object loc = mkLocalFor(t);
                checkPositivity(inst1(bBody(t), loc), cn, argIdx);
            } else if (isValidIndApp(t) >= 0) {
            } else throw K.kex(env.env, "arg #" + (argIdx + 1) + " of '" + nameStr(cn) + "' contains a non valid occurrence of the datatypes being declared");
        }
        void checkConstructors() {
            for (int idx = 0; idx < indTypes.size(); idx++) {
                HashSet<NK> found = new HashSet<>();
                for (Object c : itCtors(indTypes.get(idx))) {
                    Object n = cName(c);
                    if (!found.add(new NK(n))) throw K.kex(env.env, "duplicate constructor name '" + nameStr(n) + "'");
                    Object t = cType(c);
                    env.checkName(n);
                    K.checkNoMetavarNoFVar(env, n, t);
                    tc().check(t, lparamList);
                    int i = 0;
                    while (kind(t) == PI) {
                        if (i < nparams) {
                            if (!isDefEq(bDom(t), paramType(i))) throw K.kex(env.env, "arg #" + (i + 1) + " of '" + nameStr(n) + "' does not match inductive datatypes parameters'");
                            t = inst1(bBody(t), params.get(i));
                        } else {
                            Object s = tc().ensureType(bDom(t));
                            if (!(K.isGeq(resultLevel, sortLevel(s)) || isZero(resultLevel)))
                                throw K.kex(env.env, "universe level of type_of(arg #" + (i + 1) + ") of '" + nameStr(n) + "' is too big for the corresponding inductive datatype");
                            if (!isUnsafe) checkPositivity(bDom(t), n, i);
                            Object loc = mkLocalFor(t);
                            t = inst1(bBody(t), loc);
                        }
                        i++;
                    }
                    if (!isValidIndApp(t, idx)) throw K.kex(env.env, "invalid return type for '" + nameStr(n) + "'");
                }
            }
        }
        void declareConstructors() {
            for (Object it : indTypes) {
                int cidx = 0;
                for (Object c : itCtors(it)) {
                    Object t = cType(c);
                    int arity = 0;
                    for (Object x = t; kind(x) == PI; x = bBody(x)) arity++;
                    int nfields = arity - nparams;
                    Object v = K.exp("lean_mk_constructor_val", cName(c), lparams, t, itName(it), Obj.box(cidx), Obj.box(nparams), Obj.box(nfields), isUnsafe ? 1L : 0L);
                    env.addCore(K.mkCI(CI_CTOR, v));
                    cidx++;
                }
            }
        }
        boolean elimOnlyAtUniverseZero() {
            if (isNotZero) return false;
            if (indTypes.size() > 1) return true;
            ArrayList<Object> cs = itCtors(indTypes.get(0));
            if (cs.size() > 1) return true;
            if (cs.isEmpty()) return false;
            Object type = cType(cs.get(0));
            int i = 0;
            ArrayList<Object> toCheck = new ArrayList<>();
            while (kind(type) == PI) {
                Object fv = mkLocalFor(type);
                if (i >= nparams) {
                    Object s = tc().ensureType(bDom(type));
                    if (!isZero(sortLevel(s))) toCheck.add(fv);
                }
                type = inst1(bBody(type), fv);
                i++;
            }
            ArrayList<Object> resArgs = getAppArgs(type);
            for (Object arg : toCheck) {
                boolean in = false;
                for (Object r : resArgs) if (exprEq(r, arg, false)) { in = true; break; }
                if (!in) return true;
            }
            return false;
        }
        void initElimLevel() {
            if (elimOnlyAtUniverseZero()) elimLevel = K.levelZero();
            else {
                Object u = K.nm("u");
                int i = 1;
                while (contains(lparamList, u)) { u = K.exp("lean_name_append_index_after", K.nm("u"), Obj.box(i)); i++; }
                elimLevel = K.mkLevelParam(u);
            }
        }
        boolean contains(List<Object> ns, Object n) { for (Object x : ns) if (nameEq(x, n)) return true; return false; }
        void initKTarget() {
            kTarget = indTypes.size() == 1 && isZero(resultLevel) && itCtors(indTypes.get(0)).size() == 1;
            if (!kTarget) return;
            Object it = cType(itCtors(indTypes.get(0)).get(0));
            int i = 0;
            while (kind(it) == PI) {
                if (i < nparams) it = bBody(it);
                else { kTarget = false; break; }
                i++;
            }
        }
        int getIIndices(Object t, ArrayList<Object> indices) {
            int r = isValidIndApp(t);
            ArrayList<Object> all = getAppArgs(t);
            for (int i = nparams; i < all.size(); i++) indices.add(all.get(i));
            return r;
        }
        void mkRecInfos() {
            int dIdx = 0;
            for (Object it : indTypes) {
                RecInfo info = new RecInfo();
                Object t = whnf(itType(it));
                int i = 0;
                while (kind(t) == PI) {
                    if (i < nparams) t = inst1(bBody(t), params.get(i));
                    else { Object ix = mkLocalFor(t); info.indices.add(ix); t = inst1(bBody(t), ix); }
                    i++;
                    t = whnf(t);
                }
                info.major = mkLocal(K.nm("t"), mkAppN(mkAppN(indConsts.get(dIdx), params), info.indices), 0);
                Object cTy = mkSort(elimLevel);
                cTy = mkPi(List.of(info.major), cTy);
                cTy = mkPi(info.indices, cTy);
                Object cName = K.nm("motive");
                if (indTypes.size() > 1) cName = K.exp("lean_name_append_index_after", cName, Obj.box(dIdx + 1));
                info.C = mkLocal(cName, cTy, 0);
                recInfos.add(info);
                dIdx++;
            }
            dIdx = 0;
            for (Object it : indTypes) {
                Object itn = itName(it);
                for (Object c : itCtors(it)) {
                    ArrayList<Object> bu = new ArrayList<>(), u = new ArrayList<>(), v = new ArrayList<>();
                    Object cn = cName(c);
                    Object t = cType(c);
                    int i = 0;
                    while (kind(t) == PI) {
                        if (i < nparams) t = inst1(bBody(t), params.get(i));
                        else {
                            Object l = mkLocalFor(t);
                            bu.add(l);
                            if (isRecArgument(bDom(t)) >= 0) u.add(l);
                            t = inst1(bBody(t), l);
                        }
                        i++;
                    }
                    ArrayList<Object> itIndices = new ArrayList<>();
                    int itIdx = getIIndices(t, itIndices);
                    Object cApp = mkAppN(recInfos.get(itIdx).C, itIndices);
                    Object introApp = mkAppN(mkAppN(mkConst(cn, levelsList), params), bu);
                    cApp = mkApp(cApp, introApp);
                    for (Object ui : u) {
                        Object uiTy = whnf(inferType(ui));
                        ArrayList<Object> xs = new ArrayList<>();
                        while (kind(uiTy) == PI) { Object x = mkLocalFor(uiTy); xs.add(x); uiTy = whnf(inst1(bBody(uiTy), x)); }
                        ArrayList<Object> itIdx2 = new ArrayList<>();
                        int k2 = getIIndices(uiTy, itIdx2);
                        Object cApp2 = mkApp(mkAppN(recInfos.get(k2).C, itIdx2), mkAppN(ui, xs));
                        Object viTy = mkPi(xs, cApp2);
                        LDecl d = lctx.getDecl(ui);
                        Object vi = mkLocal(K.exp("lean_name_append_after", d.userName, Obj.Str.of("_ih")), viTy, 0);
                        v.add(vi);
                    }
                    Object minorTy = mkPi(bu, mkPi(v, cApp));
                    Object minorName = replacePrefix(cn, itn, Obj.box(0));
                    Object minor = mkLocal(minorName, minorTy, 0);
                    recInfos.get(dIdx).minors.add(minor);
                }
                dIdx++;
            }
        }
        Object recLevels() { return lkind(elimLevel) == LPARAM ? cons(elimLevel, levelsList) : levelsList; }
        Object recLParams() { return lkind(elimLevel) == LPARAM ? cons(lget(elimLevel, 0), lparams) : lparams; }
        Object mkRecRules(int dIdx, ArrayList<Object> Cs, ArrayList<Object> minors, int[] minorIdx) {
            Object d = indTypes.get(dIdx);
            Object lvls = recLevels();
            ArrayList<Object> rules = new ArrayList<>();
            for (Object c : itCtors(d)) {
                ArrayList<Object> bu = new ArrayList<>(), u = new ArrayList<>();
                Object t = cType(c);
                int i = 0;
                while (kind(t) == PI) {
                    if (i < nparams) t = inst1(bBody(t), params.get(i));
                    else {
                        Object l = mkLocalFor(t);
                        bu.add(l);
                        if (isRecArgument(bDom(t)) >= 0) u.add(l);
                        t = inst1(bBody(t), l);
                    }
                    i++;
                }
                ArrayList<Object> v = new ArrayList<>();
                for (Object ui : u) {
                    Object uiTy = whnf(inferType(ui));
                    ArrayList<Object> xs = new ArrayList<>();
                    while (kind(uiTy) == PI) { Object x = mkLocalFor(uiTy); xs.add(x); uiTy = whnf(inst1(bBody(uiTy), x)); }
                    ArrayList<Object> itIndices = new ArrayList<>();
                    int itIdx = getIIndices(uiTy, itIndices);
                    Object rn = recName(itName(indTypes.get(itIdx)));
                    Object recApp = mkConst(rn, lvls);
                    recApp = mkApp(mkAppN(mkAppN(mkAppN(mkAppN(recApp, params), Cs), minors), itIndices), mkAppN(ui, xs));
                    v.add(mkLambda(xs, recApp));
                }
                Object eApp = mkAppN(mkAppN(minors.get(minorIdx[0]), bu), v);
                Object compRhs = mkLambda(params, mkLambda(Cs, mkLambda(minors, mkLambda(bu, eApp))));
                rules.add(rc(new Obj.Ctor(0, new Object[]{cName(c), Obj.box(bu.size()), compRhs}, null)));
                minorIdx[0]++;
            }
            return list(rules);
        }
        void declareRecursors() {
            ArrayList<Object> Cs = new ArrayList<>(), minors = new ArrayList<>();
            for (RecInfo ri : recInfos) Cs.add(ri.C);
            for (RecInfo ri : recInfos) minors.addAll(ri.minors);
            int nminors = minors.size(), nmotives = Cs.size();
            Object all = allNames();
            int[] minorIdx = {0};
            for (int dIdx = 0; dIdx < indTypes.size(); dIdx++) {
                RecInfo info = recInfos.get(dIdx);
                Object cApp = mkApp(mkAppN(info.C, info.indices), info.major);
                Object recTy = mkPi(List.of(info.major), cApp);
                recTy = mkPi(info.indices, recTy);
                recTy = mkPi(minors, recTy);
                recTy = mkPi(Cs, recTy);
                recTy = mkPi(params, recTy);
                recTy = inferImplicit(recTy, Integer.MAX_VALUE, true);
                Object rules = mkRecRules(dIdx, Cs, minors, minorIdx);
                Object rn = recName(itName(indTypes.get(dIdx)));
                Object v = K.exp("lean_mk_recursor_val", rn, recLParams(), recTy, all, Obj.box(nparams), Obj.box(nindices.get(dIdx)), Obj.box(nmotives), Obj.box(nminors), rules, kTarget ? 1L : 0L, isUnsafe ? 1L : 0L);
                env.addCore(K.mkCI(CI_REC, v));
            }
        }
        Object run() {
            K.checkDuplicatedUnivParams(env, lparams);
            checkInductiveTypes();
            declareInductiveTypes();
            checkConstructors();
            declareConstructors();
            initElimLevel();
            initKTarget();
            mkRecInfos();
            declareRecursors();
            return env.env;
        }
    }

    /** name.replace_prefix */
    static Object replacePrefix(Object n, Object prefix, Object newPrefix) {
        if (nameEq(n, prefix)) return newPrefix;
        if (n instanceof Long) return n;
        Obj.Ctor c = (Obj.Ctor) n;
        Object p = replacePrefix(c.get(0), prefix, newPrefix);
        if (p == c.get(0)) return n;
        return c.tag == 1 ? ExprOps.I.call("Lean.Name.str._override", p, c.get(1)) : ExprOps.I.call("Lean.Name.num._override", p, c.get(1));
    }

    // ===================================================================
    // 중첩(nested) 귀납형 제거
    // ===================================================================
    final class ElimNested {
        final Env env; final Obj.Ctor d;
        final NGen ngen = K.new NGen("_nested_fresh");
        final LCtx paramsLctx = K.new LCtx(null);
        final ArrayList<Object> params = new ArrayList<>();
        final ArrayList<Object[]> nestedAux = new ArrayList<>(); // {expr, name}
        Object lvls;
        final ArrayList<Object> newTypes = new ArrayList<>();
        int nextIdx = 1;
        ElimNested(Env env, Obj.Ctor d) {
            this.env = env; this.d = d;
            ArrayList<Object> ls = new ArrayList<>();
            for (Object p : toList(d.get(0))) ls.add(K.mkLevelParam(p));
            lvls = list(ls);
        }
        Object mkUniqueName(Object n) {
            while (true) {
                Object r = K.exp("lean_name_append_index_after", n, Obj.box(nextIdx));
                nextIdx++;
                if (env.find(r) == null) return r;
            }
        }
        RuntimeException illFormed() { return K.kex(env.env, "invalid nested inductive datatype, ill-formed declaration"); }
        Object replaceParams(Object e, List<Object> As) {
            Obj.Arr arr = new Obj.Arr(As.toArray(), As.size());
            return instRev(abstractCore(e, As.size(), arr), params);
        }
        Object isNestedInductiveApp(Object e) {
            if (kind(e) != APP) return null;
            Object fn = getAppFn(e);
            if (kind(fn) != CONST) return null;
            Object info = env.find(constName(fn));
            if (info == null || ciKind(info) != CI_INDUCT) return null;
            ArrayList<Object> args = getAppArgs(e);
            int np = indNParams(info);
            if (np > args.size()) return null;
            boolean isNested = false, loose = false;
            for (int i = 0; i < np; i++) {
                if (hasLooseBVars(args.get(i))) loose = true;
                if (mentionsNewTypes(args.get(i))) isNested = true;
            }
            if (!isNested) return null;
            if (loose) throw K.kex(env.env, "invalid nested inductive datatype '" + nameStr(constName(fn)) + "', nested inductive datatypes parameters cannot contain local variables.");
            return info;
        }
        boolean mentionsNewTypes(Object t) {
            Set<Object> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            ArrayDeque<Object> st = new ArrayDeque<>(); st.push(t);
            while (!st.isEmpty()) {
                Object x = st.pop();
                if (!seen.add(x)) continue;
                if (kind(x) == CONST) for (Object it : newTypes) if (nameEq(constName(x), itName(it))) return true;
                pushKids(x, st);
            }
            return false;
        }
        Object instantiatePiParams(Object e, int np, List<Object> ps) {
            for (int i = 0; i < np; i++) { if (kind(e) != PI) throw illFormed(); e = bBody(e); }
            return instRev(e, ps, 0, np);
        }
        Object replaceIfNested(LCtx lctx, List<Object> As, Object e) {
            Object Ival = isNestedInductiveApp(e);
            if (Ival == null) return null;
            ArrayList<Object> args = getAppArgs(e);
            Object fn = getAppFn(e);
            Object In = constName(fn), Ilvls = constLevels(fn);
            int Inp = indNParams(Ival);
            Object IAs = mkAppN(fn, args, 0, Inp);
            Object auxIName = null;
            Object Iparams = replaceParams(IAs, As);
            for (Object[] p : nestedAux) if (exprEq(p[0], Iparams, false)) { auxIName = p[1]; break; }
            if (auxIName != null) {
                Object auxI = mkAppN(mkConst(auxIName, lvls), As);
                return mkAppN(auxI, args, Inp, args.size() - Inp);
            }
            Object result = null;
            for (Object Jn : toList(indAll(Ival))) {
                Object Jinfo = env.get(Jn);
                Object J = mkConst(Jn, Ilvls);
                Object JAs = mkAppN(J, args, 0, Inp);
                Object auxJName = mkUniqueName(appendName(K.nm("_nested"), Jn));
                Object auxJType = K.instantiateLParams(ciType(Jinfo), toList(ciLParams(Jinfo)), toList(Ilvls));
                auxJType = instantiatePiParams(auxJType, Inp, args);
                auxJType = lctx.mkPi(As, auxJType);
                nestedAux.add(new Object[]{replaceParams(JAs, As), auxJName});
                if (nameEq(Jn, In)) {
                    Object auxI = mkAppN(mkConst(auxJName, lvls), As);
                    result = mkAppN(auxI, args, Inp, args.size() - Inp);
                }
                ArrayList<Object> auxCtors = new ArrayList<>();
                for (Object Jc : toList(indCtors(Jinfo))) {
                    Object Jcinfo = env.get(Jc);
                    Object auxCName = replacePrefix(Jc, Jn, auxJName);
                    Object auxCType = K.instantiateLParams(ciType(Jcinfo), toList(ciLParams(Jcinfo)), toList(Ilvls));
                    auxCType = instantiatePiParams(auxCType, Inp, args);
                    auxCType = lctx.mkPi(As, auxCType);
                    auxCtors.add(mkCtor(auxCName, auxCType));
                }
                newTypes.add(mkIT(auxJName, auxJType, auxCtors));
            }
            return result;
        }
        Object replaceAllNested(LCtx lctx, List<Object> As, Object e) {
            return replace(e, (m, off) -> replaceIfNested(lctx, As, m));
        }
        Object getParams(Object type, int np, LCtx lctx, ArrayList<Object> ps) {
            for (int i = 0; i < np; i++) {
                if (kind(type) != PI) throw K.kex(env.env, "invalid inductive datatype declaration, incorrect number of parameters");
                ps.add(lctx.mkLocalDecl(ngen, bName(type), bDom(type), binderInfo(type)));
                type = inst1(bBody(type), ps.get(ps.size() - 1));
            }
            return type;
        }
        Object auxDecl;
        void run() {
            Object npo = d.get(1);
            if (!(npo instanceof Long)) throw illFormed();
            int dnp = (int) (long) (Long) npo;
            newTypes.addAll(toList(d.get(2)));
            if (newTypes.isEmpty()) throw K.kex(env.env, "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.");
            getParams(itType(newTypes.get(0)), dnp, paramsLctx, params);
            int qhead = 0;
            while (qhead < newTypes.size()) {
                Object it = newTypes.get(qhead);
                ArrayList<Object> nc = new ArrayList<>();
                for (Object c : itCtors(it)) {
                    Object ct = cType(c);
                    LCtx lctx = K.new LCtx(null);
                    ArrayList<Object> As = new ArrayList<>();
                    ct = getParams(ct, dnp, lctx, As);
                    Object nct = replaceAllNested(lctx, As, ct);
                    nct = lctx.mkPi(As, nct);
                    nc.add(mkCtor(cName(c), nct));
                }
                newTypes.set(qhead, mkIT(itName(it), itType(it), nc));
                qhead++;
            }
        }
    }
    Object appendName(Object a, Object b) { return ExprOps.I.call("Lean.Name.append", a, b); }

    // ===================================================================
    Object addInductive(Env env0, Obj.Ctor d) {
        // inductDecl (lparams : List Name) (nparams : Nat) (types : List InductiveType) (isUnsafe : Bool)
        boolean isUnsafe = d.getU8(0) != 0;
        ElimNested en = new ElimNested(env0, d);
        en.run();
        int nnested = en.nestedAux.size();
        Env auxEnv = env0.copy();
        new AddInductive(auxEnv, d.get(0), d.get(1), en.newTypes, isUnsafe, nnested).run();
        if (nnested == 0) return auxEnv.env;

        // 중첩 복원
        ArrayList<Object> origTypes = toList(d.get(2));
        int ntypes = origTypes.size();
        ArrayList<Object> allIndNames = new ArrayList<>();
        for (Object it : origTypes) allIndNames.add(itName(it));
        Object allList = list(allIndNames);
        Object mainName = itName(origTypes.get(0));
        Object mainInfo = auxEnv.get(mainName);
        ArrayList<Object> allNamesAux = toList(indAll(mainInfo));
        ArrayList<Object> oldRecNames = new ArrayList<>();
        HashMap<NK, Object> recMap = new HashMap<>();
        int nextIdx = 1;
        for (int i = 0; i < allNamesAux.size(); i++) {
            if (i >= ntypes) {
                Object old = recName(allNamesAux.get(i));
                oldRecNames.add(old);
                Object nn = K.exp("lean_name_append_index_after", recName(mainName), Obj.box(nextIdx));
                nextIdx++;
                recMap.put(new NK(old), nn);
            }
        }
        HashMap<NK, Object> aux2nested = new HashMap<>();
        for (Object[] p : en.nestedAux) aux2nested.put(new NK(p[1]), p[0]);
        Env newEnv = env0.copy();

        java.util.function.BiFunction<Object, Map<NK, Object>, Object> restoreNested = (e0, auxRecMap) -> {
            Object e = e0;
            LCtx lctx = K.new LCtx(null);
            ArrayList<Object> As = new ArrayList<>();
            boolean pi = kind(e) == PI;
            for (int i = 0; i < en.params.size(); i++) {
                As.add(lctx.mkLocalDecl(en.ngen, bName(e), bDom(e), binderInfo(e)));
                e = inst1(bBody(e), As.get(As.size() - 1));
            }
            Obj.Arr pArr = new Obj.Arr(en.params.toArray(), en.params.size());
            e = replace(e, (t, off) -> {
                if (kind(t) == CONST) {
                    Object rn = auxRecMap.get(new NK(constName(t)));
                    if (rn != null) return mkConst(rn, constLevels(t));
                }
                Object fn = getAppFn(t);
                if (kind(fn) == CONST) {
                    Object nested = aux2nested.get(new NK(constName(fn)));
                    if (nested != null) {
                        ArrayList<Object> args = getAppArgs(t);
                        Object nt = instRev(abstractCore(nested, en.params.size(), pArr), As);
                        return mkAppN(nt, args, en.params.size(), args.size() - en.params.size());
                    }
                    Object cinfo = auxEnv.find(constName(fn));
                    if (cinfo != null && ciKind(cinfo) == CI_CTOR) {
                        Object auxIName = ctorInduct(cinfo);
                        Object nested2 = aux2nested.get(new NK(auxIName));
                        if (nested2 != null) {
                            ArrayList<Object> args = getAppArgs(t);
                            Object newNested = instRev(abstractCore(nested2, en.params.size(), pArr), As);
                            ArrayList<Object> Iargs = getAppArgs(newNested);
                            Object I0 = getAppFn(newNested);
                            Object newFnName = replacePrefix(constName(fn), auxIName, constName(I0));
                            Object newFn = mkConst(newFnName, constLevels(I0));
                            return mkAppN(mkAppN(newFn, Iargs), args, en.params.size(), args.size() - en.params.size());
                        }
                    }
                }
                return null;
            });
            return pi ? lctx.mkPi(As, e) : lctx.mkLambda(As, e);
        };
        java.util.function.Function<Object, Object> restoreCtorName = (cn) -> {
            Object cinfo = auxEnv.find(cn);
            Object auxIName = ctorInduct(cinfo);
            Object nested = aux2nested.get(new NK(auxIName));
            Object I0 = getAppFn(nested);
            return replacePrefix(cn, auxIName, constName(I0));
        };
        java.util.function.Consumer<Object> processRec = (rn) -> {
            Object newRecName = recMap.getOrDefault(new NK(rn), rn);
            Object recInfo = auxEnv.get(rn);
            Object newRecType = restoreNested.apply(ciType(recInfo), recMap);
            ArrayList<Object> newRules = new ArrayList<>();
            for (Object rule : toList(recRules(recInfo))) {
                Obj.Ctor r = (Obj.Ctor) rule;
                Object newRhs = restoreNested.apply(r.get(2), recMap);
                Object cn = r.get(0), ncn = cn;
                if (!nameEq(newRecName, rn)) ncn = restoreCtorName.apply(cn);
                newRules.add(rc(new Obj.Ctor(0, new Object[]{ncn, r.get(1), newRhs}, null)));
            }
            newEnv.checkName(newRecName);
            Object v = K.exp("lean_mk_recursor_val", newRecName, ciLParams(recInfo), newRecType, allList, Obj.box(recNParams(recInfo)), Obj.box(recNIndices(recInfo)), Obj.box(recNMotives(recInfo)), Obj.box(recNMinors(recInfo)), list(newRules), recK(recInfo) ? 1L : 0L, ciIsUnsafe(recInfo) ? 1L : 0L);
            newEnv.addCore(K.mkCI(CI_REC, v));
        };
        for (Object it : origTypes) {
            Object indInfo = auxEnv.get(itName(it));
            Object v = K.exp("lean_mk_inductive_val", ciName(indInfo), ciLParams(indInfo), ciType(indInfo), Obj.box(indNParams(indInfo)), Obj.box(indNIndices(indInfo)), allList, indCtors(indInfo), Obj.box(indNNested(indInfo)), indIsRec(indInfo) ? 1L : 0L, ciIsUnsafe(indInfo) ? 1L : 0L, indIsReflexive(indInfo) ? 1L : 0L);
            newEnv.addCore(K.mkCI(CI_INDUCT, v));
            for (Object cn : toList(indCtors(indInfo))) {
                Object ci = auxEnv.get(cn);
                Object nt = restoreNested.apply(ciType(ci), new HashMap<>());
                Object cv = K.exp("lean_mk_constructor_val", ciName(ci), ciLParams(ci), nt, ctorInduct(ci), Obj.box(ctorCidx(ci)), Obj.box(ctorNParams(ci)), Obj.box(ctorNFields(ci)), ciIsUnsafe(ci) ? 1L : 0L);
                newEnv.addCore(K.mkCI(CI_CTOR, cv));
            }
            processRec.accept(recName(itName(it)));
        }
        for (Object ar : oldRecNames) processRec.accept(ar);
        return newEnv.env;
    }
}
