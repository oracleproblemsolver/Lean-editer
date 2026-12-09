package leanvm;

import java.util.*;
import static leanvm.ExprOps.*;
import static leanvm.Kernel.*;
import leanvm.Kernel.*;

/**
 * 사용자 정의(현재 파일의 def, #eval 의 _eval 등)를 실행하는 Java 실행기.
 * Lean 의 옛 코드 생성기(library/compiler)와 같은 런타임 표현 규칙을 따른다:
 *  - 타입/증명은 지워짐(box 0), Decidable 은 Bool, 필드 하나짜리 구조체는 그 필드 자체,
 *  - 생성자 필드 배치는 llnf.cpp get_cnstr_info 와 같음 (객체 → usize → 크기순 스칼라),
 *  - Nat/Int/String/Array/UIntN 등은 런타임 내장 표현,
 *  - 재귀 정의는 Lean 이 만들어 둔 `f._unsafe_rec` 를 실행.
 * 이미 컴파일된(가져온) 함수는 IR 로 호출한다.
 */
final class Eval {
    final Interp I;
    final Kernel K;
    Object envObj;
    Env env;

    Eval(Interp I, Kernel K) { this.I = I; this.K = K; }
    /** 모든 임시 변수 이름은 한 생성기에서 (이름 충돌 방지) */
    NGen ngen;
    NGen gen() { if (ngen == null) ngen = K.new NGen("_eval_fresh"); return ngen; }

    void setEnv(Object e) {
        if (envObj != e) { envObj = e; env = K.new Env(e); Interp.inc(e); constVals.clear(); layouts.clear(); infoCache.clear(); implCache.clear(); irCache.clear(); urCache.clear(); }
    }

    static final class EvalError extends RuntimeException { EvalError(String m) { super(m); } }

    // ---------------- 환경 질의 ----------------
    final HashMap<String, Object> infoCache = new HashMap<>();
    Object info(Object n) { return env.find(n); }
    boolean leanBool(String fn, Object n) {
        Object r = K.lean(fn, envObj, n);
        return (Long) Interp.unbox(IR.U8, r) != 0;
    }
    final HashMap<Natives.NameKey, Object> implCache = new HashMap<>();
    static final Object NO_IMPL = new Object();
    Object implementedBy(Object n) {
        Natives.NameKey key = new Natives.NameKey(n);
        Object c = implCache.get(key);
        if (c != null) return c == NO_IMPL ? null : c;
        Object r = K.lean("Lean.Compiler.getImplementedBy?", envObj, n);
        Object v = r instanceof Obj.Ctor some ? some.get(0) : null;
        if (v != null) Interp.inc(v);
        implCache.put(key, v == null ? NO_IMPL : v);
        return v;
    }
    final HashMap<Natives.NameKey, Object[]> urCache = new HashMap<>();
    final HashMap<String, IR.Decl> irCache = new HashMap<>();
    static final IR.Decl NO_IR = new IR.Decl();
    IR.Decl irOf(String ns) {
        IR.Decl d = irCache.get(ns);
        if (d == null) {
            d = I.decls.get(ns + "._boxed");
            if (d == null) d = I.decls.get(ns);
            irCache.put(ns, d == null ? NO_IR : d);
            return d;
        }
        return d == NO_IR ? null : d;
    }
    final HashMap<String, Integer> flags = new HashMap<>();
    static final int F_MATCHER = 1, F_MACRO_INLINE = 2, F_NONCOMP = 4;
    int flags(Object n) {
        String k = nameStr(n);
        Integer f = flags.get(k);
        if (f != null) return f;
        int r = 0;
        try { if (leanBool("Lean.Meta.isMatcherCore", n)) r |= F_MATCHER; } catch (RuntimeException e) { }
        try { if (leanBool("Lean.Compiler.hasMacroInlineAttribute", n)) r |= F_MACRO_INLINE; } catch (RuntimeException e) { }
        try { if (leanBool("Lean.isNoncomputable", n)) r |= F_NONCOMP; } catch (RuntimeException e) { }
        flags.put(k, r);
        return r;
    }

    // ---------------- 생성자 배치 ----------------
    static final int FI_IRR = 0, FI_OBJ = 1, FI_USIZE = 2, FI_SCALAR = 3;
    static final class Field { int kind, idx, size, offset, irType; }
    static final class Layout {
        int cidx, numObjs, numUSize, scalarSize; Field[] fields; int nparams;
        int trivialField = -1;     // 필드 하나짜리 구조체
        String builtin;           // 런타임 내장 타입 이름
    }
    final HashMap<String, Layout> layouts = new HashMap<>();
    static final Set<String> RUNTIME_BUILTIN = new HashSet<>(Arrays.asList("String", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float", "Thunk", "Task", "Array", "Lean.MutQuot", "ByteArray", "FloatArray", "Nat", "Int"));

    TC tc(LCtx l) { return K.new TC(env, l, SAFE_UNSAFE); }

    boolean isIrrelevantType(LCtx lctx, Object type) {
        TC tc = tc(lctx);
        if (kind(type) == SORT || tc.isProp(type)) return true;
        Object t = type;
        if (kind(t) == PI) {
            int m = lctx.mark();
            try {
                NGen g = gen();
                while (kind(t) == PI) {
                    Object fv = lctx.mkLocalDecl(g, bName(t), bDom(t), 0);
                    t = tc(lctx).whnf(inst1(bBody(t), fv));
                }
                return kind(t) == SORT;
            } finally { lctx.reset(m); }
        }
        return false;
    }
    Integer enumSize(Object type) {
        Object I0 = getAppFn(type);
        if (kind(I0) != CONST) return null;
        Object info = info(constName(I0));
        if (info == null || ciKind(info) != CI_INDUCT) return null;
        if (nameStr(constName(I0)).equals("Decidable")) return 1;
        ArrayList<Object> cs = toList(indCtors(info));
        if (cs.size() == 1) return null;
        for (Object c : cs) if (kind(ciType(info(c))) == PI) return null;
        int n = cs.size();
        return n < 256 ? 1 : n < 65536 ? 2 : 4;
    }
    static int scalarIRType(String n) {
        switch (n) { case "UInt8": return IR.U8; case "UInt16": return IR.U16; case "UInt32": return IR.U32; case "UInt64": return IR.U64; case "Float": return IR.FLOAT; }
        return -1;
    }
    static int scalarSize(String n) {
        switch (n) { case "UInt8": return 1; case "UInt16": return 2; case "UInt32": return 4; case "UInt64": case "Float": return 8; }
        return 0;
    }

    Layout layout(Object ctorName) {
        String key = nameStr(ctorName);
        Layout L = layouts.get(key);
        if (L != null) return L;
        Object cinfo = env.get(ctorName);
        L = new Layout();
        L.cidx = ctorCidx(cinfo);
        L.nparams = ctorNParams(cinfo);
        String I0 = nameStr(ctorInduct(cinfo));
        if (RUNTIME_BUILTIN.contains(I0)) L.builtin = I0;
        LCtx lctx = K.new LCtx(null);
        NGen g = gen();
        ArrayList<Object> tel = new ArrayList<>();
        Object t = ciType(cinfo);
        while (true) {
            Object w = kind(t) == PI ? t : tc(lctx).whnf(t);
            if (kind(w) != PI) break;
            Object fv = lctx.mkLocalDecl(g, bName(w), bDom(w), 0);
            tel.add(fv);
            t = inst1(bBody(w), fv);
        }
        ArrayList<Field> fs = new ArrayList<>();
        int nextObj = 0, maxScalar = 0;
        for (int i = L.nparams; i < tel.size(); i++) {
            Object ft = lctx.getDecl(tel.get(i)).type;
            Field f = new Field();
            if (isIrrelevantType(lctx, ft)) f.kind = FI_IRR;
            else {
                Object w = tc(lctx).whnf(ft);
                String cn = kind(w) == CONST ? nameStr(constName(w)) : null;
                Integer es;
                if ("USize".equals(cn)) f.kind = FI_USIZE;
                else if (cn != null && scalarSize(cn) > 0) { f.kind = FI_SCALAR; f.size = scalarSize(cn); f.irType = scalarIRType(cn); maxScalar = Math.max(maxScalar, f.size); }
                else if ((es = enumSize(w)) != null) { f.kind = FI_SCALAR; f.size = es; f.irType = es == 1 ? IR.U8 : es == 2 ? IR.U16 : IR.U32; maxScalar = Math.max(maxScalar, es); }
                else { f.kind = FI_OBJ; f.idx = nextObj++; }
            }
            fs.add(f);
        }
        int nextIdx = nextObj;
        for (Field f : fs) if (f.kind == FI_USIZE) f.idx = nextIdx++;
        int idx = nextIdx, off = 0;
        for (int sz = maxScalar; sz > 0; sz--) for (Field f : fs) if (f.kind == FI_SCALAR && f.size == sz) { f.idx = idx; f.offset = off; off += f.size; }
        L.fields = fs.toArray(new Field[0]);
        for (Field f : L.fields) { if (f.kind == FI_OBJ) L.numObjs++; else if (f.kind == FI_USIZE) L.numUSize++; else if (f.kind == FI_SCALAR) L.scalarSize += f.size; }
        // 필드 하나짜리 구조체 (has_trivial_structure)
        Object Iinfo = env.get(ctorInduct(cinfo));
        if (L.builtin == null && !ciIsUnsafe(Iinfo) && length(indCtors(Iinfo)) == 1 && !indIsRec(Iinfo)) {
            int rel = -1, cnt = 0;
            for (int i = 0; i < L.fields.length; i++) if (L.fields[i].kind != FI_IRR) { rel = i; cnt++; }
            if (cnt == 1) L.trivialField = rel;
        }
        layouts.put(key, L);
        return L;
    }

    Object mkCtor(Layout L, Object[] fieldVals) {
        if (L.trivialField >= 0) return fieldVals[L.trivialField];
        if (L.numObjs == 0 && L.numUSize == 0 && L.scalarSize == 0) return Obj.box(L.cidx);
        Object[] objs = new Object[L.numObjs];
        byte[] sc = L.numUSize * 8 + L.scalarSize > 0 ? new byte[L.numUSize * 8 + L.scalarSize] : null;
        Obj.Ctor c = new Obj.Ctor(L.cidx, objs, sc);
        for (int i = 0; i < L.fields.length; i++) {
            Field f = L.fields[i]; Object v = fieldVals[i];
            switch (f.kind) {
                case FI_OBJ: objs[f.idx] = v; break;
                case FI_USIZE: c.setU64(8 * (f.idx - L.numObjs), (Long) Interp.unbox(IR.USIZE, v)); break;
                case FI_SCALAR: {
                    int o = 8 * L.numUSize + f.offset;
                    Object u = Interp.unbox(f.irType, v);
                    switch (f.irType) {
                        case IR.U8: c.setU8(o, (int) (long) (Long) u); break;
                        case IR.U16: c.setU16(o, (int) (long) (Long) u); break;
                        case IR.U32: c.setU32(o, (int) (long) (Long) u); break;
                        case IR.U64: c.setU64(o, (Long) u); break;
                        case IR.FLOAT: c.setU64(o, Double.doubleToRawLongBits((Double) u)); break;
                    }
                    break;
                }
            }
        }
        return c;
    }
    Object getField(Layout L, Object v, int i) {
        if (L.trivialField >= 0) return i == L.trivialField ? inc(v) : Obj.box(0);
        Field f = L.fields[i];
        switch (f.kind) {
            case FI_IRR: return Obj.box(0);
            case FI_OBJ: return inc(((Obj.Ctor) v).get(f.idx));
            case FI_USIZE: { Obj.Ctor c = (Obj.Ctor) v; return Interp.box(IR.USIZE, c.getU64(8 * (f.idx - c.numObjs()))); }
            default: {
                Obj.Ctor c = (Obj.Ctor) v;
                int o = 8 * L.numUSize + f.offset;
                switch (f.irType) {
                    case IR.U8: return Obj.box(c.getU8(o));
                    case IR.U16: return Obj.box(c.getU16(o));
                    case IR.U32: return Obj.box(c.getU32(o) & 0xffffffffL);
                    case IR.U64: return Interp.box(IR.U64, c.getU64(o));
                    case IR.FLOAT: return Interp.box(IR.FLOAT, Double.longBitsToDouble(c.getU64(o)));
                }
            }
        }
        return Obj.box(0);
    }
    static Object inc(Object o) { Interp.inc(o); return o; }

    // ---------------- 평가 ----------------
    static final class Frame { final Object v; final Frame next; Frame(Object v, Frame n) { this.v = v; next = n; } }
    static final Object IRREL = Obj.box(0);

    Object lookup(Frame f, int i) { while (i-- > 0) f = f.next; return inc(f.v); }

    static final class MemoKey {
        final Object e; final Frame f; final int h;
        MemoKey(Object e, Frame f) { this.e = e; this.f = f; h = (int) hash(e) * 31 + System.identityHashCode(f); }
        public boolean equals(Object o) { return o instanceof MemoKey k && k.f == f && (k.e == e || exprEq(k.e, e, false)); }
        public int hashCode() { return h; }
    }
    /** 현재 호출의 공통 부분식 표 */
    HashMap<MemoKey, Object> memo = new HashMap<>();

    Object eval(Object e, Frame rho) {
        if (kind(e) == APP) {
            MemoKey k = new MemoKey(e, rho);
            Object v = memo.get(k);
            if (v != null) { Interp.inc(v); return v; }
            v = eval0(e, rho);
            Interp.inc(v);
            memo.put(k, v);
            return v;
        }
        return eval0(e, rho);
    }

    Object eval0(Object e, Frame rho) {
        switch (kind(e)) {
            case BVAR: return lookup(rho, (int) (long) (Long) get(e, 0));
            case LIT: { Obj.Ctor l = (Obj.Ctor) get(e, 0); Object v = l.get(0); if (l.tag == 1) { Obj.Str s = (Obj.Str) v; Interp.markPersistent(s); } return v; }
            case SORT: case PI: return IRREL;
            case MDATA: return eval(get(e, 1), rho);
            case LET: {
                Object v = eval(get(e, 2), rho);
                return eval(get(e, 3), new Frame(v, rho));
            }
            case LAM: return mkClosure(e, rho);
            case PROJ: return proj(get(e, 0), (int) (long) (Long) get(e, 1), eval(get(e, 2), rho));
            case APP: case CONST: {
                ArrayList<Object> args = new ArrayList<>();
                Object f = e;
                while (kind(f) == APP) { args.add(get(f, 1)); f = get(f, 0); }
                Collections.reverse(args);
                return evalApp(f, args, rho);
            }
            case FVAR: case MVAR: throw new EvalError("실행할 수 없는 식 (자유 변수/메타변수)");
        }
        throw new EvalError("알 수 없는 식");
    }

    Object mkClosure(Object e, Frame rho) {
        int n = 0; Object b = e;
        while (kind(b) == LAM) { n++; b = bBody(b); }
        final Object body = b; final int ar = n;
        Prims.Fn fn = args -> {
            Frame r = rho;
            for (Object a : args) r = new Frame(a, r);
            HashMap<MemoKey, Object> saved = memo;
            memo = new HashMap<>();
            try { return eval(body, r); }
            catch (EvalError ex) { I.prims.panic(ex.getMessage()); return IRREL; }
            finally { memo = saved; }
        };
        return new Obj.Closure(fn, ar, new Object[0]);
    }

    Object apply(Object f, Object[] args) {
        if (args.length == 0) return f;
        if (f instanceof Long) return IRREL;  // 지워진 함수 (타입/증명)
        return I.apply(f, args);
    }

    Object[] evalArgs(List<Object> args, int from, Frame rho) {
        Object[] r = new Object[args.size() - from];
        for (int i = from; i < args.size(); i++) r[i - from] = eval(args.get(i), rho);
        return r;
    }

    Object evalApp(Object f, ArrayList<Object> args, Frame rho) {
        if (kind(f) != CONST) {
            Object fv = eval(f, rho);
            return apply(fv, evalArgs(args, 0, rho));
        }
        Object n = constName(f);
        String ns = nameStr(n);
        // implemented_by (예: Expr.app → Expr.app._override, Expr.casesOn → _override) 가 우선
        Object impl0 = info(n) != null ? implementedBy(n) : null;
        if (impl0 != null) return callConst(impl0, nameStr(impl0), info(impl0), evalArgs(args, 0, rho));
        // ---- 특수 형태 (지연 인자) ----
        Object special = specialApp(n, ns, args, rho);
        if (special != NONE) return special;
        Object info = info(n);
        if (info != null) {
            int k = ciKind(info);
            if (k == CI_THM) return IRREL;
            if (k == CI_INDUCT) return IRREL;
            if (k == CI_DEFN || k == CI_OPAQUE) {
                int fl = flags(n);
                if ((fl & (F_MATCHER | F_MACRO_INLINE)) != 0 && implementedBy(n) == null && I.decls.get(ns) == null) {
                    // 펼친 뒤 평가 (인자를 식 그대로 대입: 갈래가 게으르게 평가됨)
                    Object v = ciValue(info);
                    int m = 0;
                    while (kind(v) == LAM && m < args.size()) { v = bBody(v); m++; }
                    Object[] sub = new Object[m];
                    for (int i = 0; i < m; i++) sub[i] = args.get(m - 1 - i);
                    Object body = instantiate(v, sub, 0, m, false);
                    Object r = eval(body, rho);
                    return apply(r, evalArgs(args, m, rho));
                }
            }
        }
        Object[] vals = evalArgs(args, 0, rho);
        return callConst(n, ns, info, vals);
    }

    static final Object NONE = new Object();

    Object specialApp(Object n, String ns, ArrayList<Object> args, Frame rho) {
        Object info = info(n);
        // casesOn / 명제 귀납형 제거자
        if (ns.endsWith(".casesOn") || ns.endsWith(".rec") || ns.endsWith(".recOn") || ns.endsWith(".ndrec") || ns.endsWith(".ndrecOn")) {
            Object In = ((Obj.Ctor) n).get(0);
            Object Iinfo = info(In);
            if (Iinfo != null && ciKind(Iinfo) == CI_INDUCT) {
                boolean isProp = isPropInductive(Iinfo);
                if (ns.endsWith(".casesOn") && !isProp) return casesOn(In, Iinfo, args, rho);
                if (isProp) return propElim(n, ns, In, Iinfo, args, rho);
                if (ns.endsWith(".rec")) throw new EvalError("code generator does not support recursor '" + ns + "' yet, consider using 'match ... with' and/or structural recursion");
            }
        }
        switch (ns) {
            case "Quot.mk": return args.size() >= 3 ? applyRest(eval(args.get(2), rho), args, 3, rho) : NONE;
            case "Quot.lift": if (args.size() >= 6) { Object fv = eval(args.get(3), rho), q = eval(args.get(5), rho); return applyRest(apply(fv, new Object[]{q}), args, 6, rho); } return NONE;
            case "Quot.ind": return IRREL;
            case "Quot.rec": case "Quot.recOn": case "Quot.hrecOn": case "Quot.liftOn": break;
            case "sorryAx": throw new EvalError("executed 'sorry'");
            case "lcUnreachable": throw new EvalError("unreachable code has been reached");
        }
        return NONE;
    }
    Object applyRest(Object v, List<Object> args, int from, Frame rho) { return from >= args.size() ? v : apply(v, evalArgs(args, from, rho)); }

    boolean isPropInductive(Object Iinfo) {
        Object t = ciType(Iinfo);
        while (kind(t) == PI) t = bBody(t);
        return kind(t) == SORT && isZero(sortLevel(t));
    }

    /** Eq.rec, And.rec, Eq.ndrec, cast 등: 명제의 제거자는 그 소전제(minor)만 남긴다 */
    Object propElim(Object n, String ns, Object In, Object Iinfo, ArrayList<Object> args, Frame rho) {
        Object recInfo = info(K.nameStr(In, "rec"));
        int np = indNParams(Iinfo), ni = indNIndices(Iinfo);
        int nminors = length(indCtors(Iinfo));
        if (nminors != 1) throw new EvalError("code generator does not support eliminating '" + nameStr(In) + "' into data");
        int minorPos, arity;
        boolean casesLike = ns.endsWith(".casesOn") || ns.endsWith(".recOn") || ns.endsWith(".ndrecOn");
        if (casesLike) { minorPos = np + 1 + ni + 1; arity = minorPos + 1; }
        else { minorPos = np + 1; arity = np + 1 + 1 + ni + 1; }
        if (ns.endsWith(".ndrec") || ns.endsWith(".ndrecOn")) {
            // Eq.ndrec {α} {a} {motive} (m) {b} (h) ; Eq.ndrecOn {α a motive b} (h) (m)
            if (ns.endsWith(".ndrec")) { minorPos = np + 2; arity = np + 2 + ni + 2; }
            else { minorPos = np + ni + 3; arity = minorPos + 1; }
            Object recFn = info(n);
            if (recFn != null && ciHasValue(recFn)) return NONE;
        }
        if (args.size() <= minorPos) return NONE;
        Object minor = eval(args.get(minorPos), rho);
        Object cinfo = info(((Obj.Ctor) indCtors(Iinfo)).get(0));
        int nf = ctorNFields(cinfo);
        Object r = minor;
        if (nf > 0) { Object[] irr = new Object[nf]; Arrays.fill(irr, IRREL); r = apply(minor, irr); }
        return applyRest(r, args, Math.min(arity, args.size()), rho);
    }

    Object casesOn(Object In, Object Iinfo, ArrayList<Object> args, Frame rho) {
        int np = indNParams(Iinfo), ni = indNIndices(Iinfo);
        ArrayList<Object> ctors = toList(indCtors(Iinfo));
        int majorPos = np + 1 + ni, firstMinor = majorPos + 1, arity = firstMinor + ctors.size();
        if (args.size() < arity) return NONE; // 부분 적용: 일반 경로 (정의 값 펼치기)
        Object major = eval(args.get(majorPos), rho);
        String In_s = nameStr(In);
        int ci; Object[] fields;
        switch (In_s) {
            case "Nat": {
                if (Nat.eq(major, 0L)) { ci = 0; fields = new Object[0]; }
                else { ci = 1; fields = new Object[]{Nat.sub(major, 1L)}; }
                break;
            }
            case "Int": {
                java.math.BigInteger b = Nat.ibig(major);
                if (b.signum() >= 0) { ci = 0; fields = new Object[]{Nat.of(b)}; }
                else { ci = 1; fields = new Object[]{Nat.of(b.negate().subtract(java.math.BigInteger.ONE))}; }
                break;
            }
            case "Decidable": {
                long v = (Long) Interp.unbox(IR.U8, major);
                ci = v != 0 ? 1 : 0; fields = new Object[]{IRREL};
                break;
            }
            case "String": ci = 0; fields = new Object[]{I.prims.table.get("lean_string_data").apply(new Object[]{major})}; break;
            case "Array": ci = 0; fields = new Object[]{I.prims.table.get("lean_array_to_list").apply(new Object[]{major})}; break;
            case "ByteArray": ci = 0; fields = new Object[]{I.prims.table.get("lean_byte_array_data").apply(new Object[]{major})}; break;
            case "FloatArray": ci = 0; fields = new Object[]{I.prims.table.get("lean_float_array_data").apply(new Object[]{major})}; break;
            case "UInt8": case "UInt16": case "UInt32": case "UInt64": case "USize": {
                int t = In_s.equals("UInt64") ? IR.U64 : In_s.equals("USize") ? IR.USIZE : IR.U32;
                long v = (Long) Interp.unbox(t, major);
                ci = 0; fields = new Object[]{Nat.ofUnsigned(v)};
                break;
            }
            case "Thunk": ci = 0; { Obj.Thunk th = (Obj.Thunk) major; Object val = I.prims.thunkGet(th); Interp.inc(val); Object fv = val; fields = new Object[]{new Obj.Closure((Prims.Fn) a -> { Interp.inc(fv); return fv; }, 1, new Object[0])}; } break;
            default: {
                if (ctors.size() == 1) {
                    ci = 0;
                } else {
                    ci = Obj.objTag(major);
                }
                Layout L = layout(ctors.get(ci));
                fields = new Object[L.fields.length];
                for (int i = 0; i < fields.length; i++) fields[i] = getField(L, major, i);
            }
        }
        Object minor = eval(args.get(firstMinor + ci), rho);
        Object r = fields.length == 0 ? minor : apply(minor, fields);
        return applyRest(r, args, arity, rho);
    }

    Object proj(Object S, int i, Object v) {
        Object Sinfo = info(S);
        String s = nameStr(S);
        switch (s) {
            case "String": return I.prims.table.get("lean_string_data").apply(new Object[]{v});
            case "Array": return I.prims.table.get("lean_array_to_list").apply(new Object[]{v});
            case "ByteArray": return I.prims.table.get("lean_byte_array_data").apply(new Object[]{v});
            case "FloatArray": return I.prims.table.get("lean_float_array_data").apply(new Object[]{v});
            case "UInt8": case "UInt16": case "UInt32": case "UInt64": case "USize": {
                int t = s.equals("UInt64") ? IR.U64 : s.equals("USize") ? IR.USIZE : IR.U32;
                return Nat.ofUnsigned((Long) Interp.unbox(t, v));
            }
        }
        if (isPropInductive(Sinfo)) return IRREL;
        Layout L = layout(((Obj.Ctor) indCtors(Sinfo)).get(0));
        return getField(L, v, i);
    }

    // ---------------- 상수 호출 ----------------
    final HashMap<String, Object> constVals = new HashMap<>();

    Object callConst(Object n, String ns, Object info, Object[] vals) {
        if (Interp.DEBUG) { StringBuilder sb = new StringBuilder("[call] " + ns + " ←"); for (Object v : vals) sb.append(' ').append(v == null ? "null" : v instanceof Long ? "#" + v : v.getClass().getSimpleName()); IR.Decl dd = I.decls.get(ns); sb.append(dd == null ? " (IR 없음)" : " IR/" + dd.params.length); System.err.println(sb); }
        // 1. implemented_by
        Object impl = info != null ? implementedBy(n) : null;
        if (impl != null) return callConst(impl, nameStr(impl), info(impl), vals);
        // 2. 생성자
        if (info != null && ciKind(info) == CI_CTOR) return ctorApp(n, ns, info, vals);
        // 3. 컴파일된 IR (가져온 함수)
        IR.Decl d = irOf(ns);
        if (d != null) return callIR(d, vals);
        if (info == null) throw new EvalError("unknown declaration '" + ns + "'");
        // 4. 재귀 정의: _unsafe_rec
        Object[] urc = urCache.get(new Natives.NameKey(n));
        if (urc == null) {
            Object ur0 = K.nameStr(n, "_unsafe_rec"); Interp.inc(ur0);
            urc = new Object[]{ur0, info(ur0)};
            urCache.put(new Natives.NameKey(n), urc);
        }
        Object ur = urc[0], urInfo = urc[1];
        if (urInfo != null) return callConst(ur, nameStr(ur), urInfo, vals);
        // 5. 정의 값
        int k = ciKind(info);
        if (k == CI_THM) return IRREL;
        if (k == CI_INDUCT || k == CI_QUOT) return IRREL;
        if (k == CI_REC) throw new EvalError("code generator does not support recursor '" + ns + "' yet, consider using 'match ... with' and/or structural recursion");
        if (k == CI_AXIOM) {
            if (isIrrelevant(ciType(info))) return IRREL;
            throw new EvalError("failed to compile definition, consider marking it as 'noncomputable' because it depends on '" + ns + "', and it does not have executable code");
        }
        if ((flags(n) & F_NONCOMP) != 0)
            throw new EvalError("failed to compile definition, consider marking it as 'noncomputable' because it depends on '" + ns + "', and it does not have executable code");
        Object fv = constVals.get(ns);
        if (fv == null) {
            HashMap<MemoKey, Object> saved = memo;
            memo = new HashMap<>();
            try { fv = eval(ciValue(info), null); } finally { memo = saved; }
            Interp.markPersistent(fv);
            constVals.put(ns, fv);
        }
        return apply(fv, vals);
    }
    /** 타입이 Prop 이거나 Sort 를 돌려주는 함수형이면 그 값은 지워진다 */
    boolean isIrrelevant(Object t) {
        try { return isIrrelevantType(K.new LCtx(null), t) || isPropValued(t); } catch (RuntimeException e) { return false; }
    }
    /** ∀ x, (명제) 꼴: 값이 증명 */
    boolean isPropValued(Object t) {
        LCtx l = K.new LCtx(null);
        NGen g = gen();
        Object x = t;
        while (true) {
            Object w = kind(x) == PI ? x : tc(l).whnf(x);
            if (kind(w) != PI) return tc(l).isProp(w);
            Object fv = l.mkLocalDecl(g, bName(w), bDom(w), 0);
            x = inst1(bBody(w), fv);
        }
    }
    boolean isPropType(Object t) {
        try { return tc(K.new LCtx(null)).isProp(t); } catch (RuntimeException e) { return false; }
    }

    Object callIR(IR.Decl d, Object[] vals) {
        int ar = d.params.length;
        if (vals.length < ar) return new Obj.Closure(d, ar, vals);
        if (ar == 0) {
            Object v = I.call(d, new Object[0]);
            Interp.inc(v);
            return apply(v, vals);
        }
        Object[] a = vals.length == ar ? vals : Arrays.copyOf(vals, ar);
        for (int i = 0; i < ar; i++) a[i] = Interp.unbox(d.params[i].ty, a[i]);
        Object r = I.call(d, a);
        r = Interp.box(d.type, r);
        if (vals.length == ar) return r;
        return apply(r, Arrays.copyOfRange(vals, ar, vals.length));
    }

    Object ctorApp(Object n, String ns, Object info, Object[] vals) {
        int np = ctorNParams(info), nf = ctorNFields(info);
        if (vals.length < np + nf) {
            // 부분 적용 생성자 → 클로저
            final int need = np + nf;
            Object[] fixed = vals;
            return new Obj.Closure((Prims.Fn) more -> {
                Object[] all = Arrays.copyOf(fixed, need);
                System.arraycopy(more, 0, all, fixed.length, more.length);
                return ctorApp(n, ns, info, all);
            }, need - vals.length, new Object[0]);
        }
        Object[] fields = Arrays.copyOfRange(vals, np, np + nf);
        Object r;
        switch (ns) {
            case "Nat.zero": r = Obj.box(0); break;
            case "Nat.succ": r = Nat.add(fields[0], 1L); break;
            case "Int.ofNat": r = Nat.iof(Nat.big(fields[0])); break;
            case "Int.negSucc": r = Nat.iof(Nat.big(fields[0]).add(java.math.BigInteger.ONE).negate()); break;
            case "Decidable.isTrue": r = 1L; break;
            case "Decidable.isFalse": r = 0L; break;
            case "String.mk": r = I.prims.table.get("lean_string_mk").apply(new Object[]{fields[0]}); break;
            case "Array.mk": r = I.prims.table.get("lean_array_mk").apply(new Object[]{fields[0]}); break;
            case "ByteArray.mk": r = I.prims.table.get("lean_byte_array_mk").apply(new Object[]{fields[0]}); break;
            case "FloatArray.mk": r = I.prims.table.get("lean_float_array_mk").apply(new Object[]{fields[0]}); break;
            case "UInt8.mk": case "UInt16.mk": case "UInt32.mk": case "UInt64.mk": case "USize.mk": {
                Object nat = fields[0];
                if (nat instanceof Obj.Ctor) nat = ((Obj.Ctor) nat).get(0);
                long v = Prims.natToU64(nat);
                r = ns.startsWith("UInt64") || ns.startsWith("USize") ? Interp.box(IR.U64, v) : Obj.box(v);
                break;
            }
            case "Thunk.mk": r = new Obj.Thunk(null, fields[0]); break;
            case "Task.pure": r = new Obj.Task(fields[0]); break;
            default: r = mkCtor(layout(n), fields);
        }
        if (vals.length == np + nf) return r;
        return apply(r, Arrays.copyOfRange(vals, np + nf, vals.length));
    }

    // ---------------- 진입점 ----------------
    /** lean_eval_const 에서 IR 이 없는 상수 */
    Object evalConst(Object envObj, Object n) {
        setEnv(envObj);
        Object info = info(n);
        if (info == null) throw new EvalError("unknown declaration '" + nameStr(n) + "'");
        if (Interp.DEBUG && ciHasValue(info)) System.err.println("[eval] " + nameStr(n) + " := " + show(ciValue(info), 12));
        return callConst(n, nameStr(n), info, new Object[0]);
    }

    /** compile_decls: 계산 불가능한 선언을 쓰면 Lean 과 같은 오류 */
    String checkCompilable(Object envObj, Object n) {
        setEnv(envObj);
        Object info = info(n);
        if (info == null || !ciHasValue(info)) return null;
        if ((flags(n) & F_NONCOMP) != 0) return null;
        if (isIrrelevant(ciType(info))) return null;   // 증명/타입 선언은 지워짐
        Object bad = findNoncomputable(ciValue(info), new HashSet<>());
        if (bad == null) return null;
        return "failed to compile definition, consider marking it as 'noncomputable' because it depends on '" + nameStr(bad) + "', and it does not have executable code";
    }
    Object findNoncomputable(Object e, Set<Object> seen) {
        if (!seen.add(e)) return null;
        switch (kind(e)) {
            case SORT: case PI: case BVAR: case LIT: return null;
            case MDATA: return findNoncomputable(get(e, 1), seen);
            case PROJ: return findNoncomputable(get(e, 2), seen);
            case LAM: return findNoncomputable(bBody(e), seen);
            case LET: { Object r = findNoncomputable(get(e, 2), seen); return r != null ? r : findNoncomputable(get(e, 3), seen); }
            case CONST: case APP: {
                Object f = getAppFn(e);
                ArrayList<Object> args = getAppArgs(e);
                if (kind(f) == CONST) {
                    Object n = constName(f);
                    Object info = info(n);
                    if (info != null) {
                        int k = ciKind(info);
                        if (k == CI_THM || k == CI_INDUCT) return null;
                        if (k == CI_AXIOM && !isIrrelevant(ciType(info)) && !nameStr(n).equals("sorryAx") && I.decls.get(nameStr(n)) == null) return n;
                        if ((flags(n) & F_NONCOMP) != 0 && I.decls.get(nameStr(n)) == null && implementedBy(n) == null) return n;
                    }
                    // 타입 인자로 보이는 것은 건너뛴다 (Sort/Pi/귀납형 머리)
                    for (Object a : args) {
                        Object h = getAppFn(a);
                        if (kind(a) == SORT || kind(a) == PI) continue;
                        if (kind(h) == CONST) { Object hi = info(constName(h)); if (hi != null && (ciKind(hi) == CI_INDUCT || ciKind(hi) == CI_THM)) continue; }
                        Object r = findNoncomputable(a, seen);
                        if (r != null) return r;
                    }
                    return null;
                }
                Object r = findNoncomputable(f, seen);
                if (r != null) return r;
                for (Object a : args) { r = findNoncomputable(a, seen); if (r != null) return r; }
                return null;
            }
        }
        return null;
    }

    static void install(Prims P, Kernel K) {
        Eval E = new Eval(P.I, K);
        P.def("lean_compile_decls", a -> { // env, opts, decls : List Name
            for (Object n : toList(a[2])) {
                String err;
                try { err = E.checkCompilable(a[0], n); } catch (RuntimeException ex) { err = null; }
                if (err != null) return new Obj.Ctor(0, new Object[]{new Obj.Ctor(12, new Object[]{Obj.Str.of(err)}, null)}, null);
            }
            Interp.inc(a[0]);
            return new Obj.Ctor(1, new Object[]{a[0]}, null);
        });
        P.evalFallback = E;
    }
}
