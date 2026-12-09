package leanvm;

import java.util.*;

/** 자주 불리는 순수 Lean 함수를 자바로 직접 구현해 속도를 높인다 (결과는 원래 함수와 같다). */
final class Natives {
    static final HashMap<String, Prims.Fn> MAP = new HashMap<>();
    static {
        // Lean.Name.hash : 이름 객체 안에 저장된 해시를 읽는다
        Prims.Fn nameHash = a -> nameHash(a[0]);
        MAP.put("Lean.Name.hash._override", nameHash);
        // Lean.Expr.getUsedConstants : 식에 쓰인 상수 이름들 (처음 나온 순서, 중복 없음)
        MAP.put("Lean.Expr.getUsedConstants", a -> usedConstants(a[0]));
        // Lean.Name.quickCmp / NameSet.contains : 이름 비교와 이름 집합 검색
        MAP.put("Lean.Name.quickCmp", a -> (long) quickCmp(a[0], a[1]));
        MAP.put("Lean.NameSet.contains", a -> nameSetContains(a[0], a[1]) ? 1L : 0L);
    }

    static Object nameHash(Object n) {
        if (n instanceof Obj.Ctor c) return c.getU64(0);
        return 1723L;
    }

    /** 0 = lt, 1 = eq, 2 = gt */
    static int quickCmp(Object a, Object b) {
        long ha = (Long) nameHash(a), hb = (Long) nameHash(b);
        int c = Long.compareUnsigned(ha, hb);
        if (c != 0) return c < 0 ? 0 : 2;
        return cmpAux(a, b);
    }

    static int cmpAux(Object a, Object b) {
        while (true) {
            if (a == b) return 1;
            boolean an = !(a instanceof Obj.Ctor), bn = !(b instanceof Obj.Ctor);
            if (an && bn) return 1;
            if (an) return 0;
            if (bn) return 2;
            Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
            if (x.tag != y.tag) return x.tag == 2 ? 0 : 2; // num < str
            Object p = x.get(1), q = y.get(1);
            int c;
            if (x.tag == 1) {
                Obj.Str s = (Obj.Str) p, t = (Obj.Str) q;
                c = Compat.cmpUnsigned(s.bytes, 0, s.size, t.bytes, 0, t.size);
            } else c = Nat.cmp(p, q);
            if (c != 0) return c < 0 ? 0 : 2;
            a = x.get(0); b = y.get(0);
        }
    }

    static boolean nameSetContains(Object t, Object n) {
        while (t instanceof Obj.Ctor c) {
            int r = quickCmp(n, c.get(1));
            if (r == 1) return true;
            t = r == 0 ? c.get(0) : c.get(3);
        }
        return false;
    }

    static Object usedConstants(Object e) {
        ArrayList<Object> out = new ArrayList<>();
        HashSet<Object> seenNames = new HashSet<>();
        IdentityHashMap<Object, Boolean> seen = new IdentityHashMap<>();
        ArrayDeque<Object> stack = new ArrayDeque<>();
        stack.push(e);
        while (!stack.isEmpty()) {
            Object x = stack.pop();
            if (!(x instanceof Obj.Ctor c)) continue;
            if (seen.put(x, Boolean.TRUE) != null) continue;
            switch (c.tag) {
                case 4: { // const
                    Object n = c.get(0);
                    if (seenNames.add(new NameKey(n))) out.add(n);
                    break;
                }
                case 5: stack.push(c.get(1)); stack.push(c.get(0)); break;       // app: f 먼저
                case 6: case 7: stack.push(c.get(2)); stack.push(c.get(1)); break; // lam/forall: 타입 먼저
                case 8: stack.push(c.get(3)); stack.push(c.get(2)); stack.push(c.get(1)); break; // let
                case 10: stack.push(c.get(1)); break; // mdata
                case 11: stack.push(c.get(2)); break; // proj
                default: break;
            }
        }
        Object[] d = new Object[out.size()];
        for (int i = 0; i < d.length; i++) { d[i] = out.get(i); Interp.inc(d[i]); }
        return new Obj.Arr(d, d.length);
    }

    /** 이름 비교용 키: 해시 + 구조적 동등 */
    static final class NameKey {
        final Object n; final long h;
        NameKey(Object n) { this.n = n; this.h = (Long) nameHash(n); }
        public int hashCode() { return (int) (h ^ (h >>> 32)); }
        public boolean equals(Object o) { return o instanceof NameKey k && k.h == h && nameEq(n, k.n); }
    }

    static boolean nameEq(Object a, Object b) {
        while (true) {
            if (a == b) return true;
            if (!(a instanceof Obj.Ctor x) || !(b instanceof Obj.Ctor y)) return false;
            if (x.tag != y.tag || x.getU64(0) != y.getU64(0)) return false;
            Object p = x.get(1), q = y.get(1);
            if (x.tag == 1) {
                if (!(p instanceof Obj.Str s) || !(q instanceof Obj.Str t) || s.size != t.size || !Compat.eqRange(s.bytes, 0, s.size, t.bytes, 0, t.size)) return false;
            } else {
                if (p instanceof Long u && q instanceof Long v) { if (!u.equals(v)) return false; }
                else if (p instanceof Obj.Big u && q instanceof Obj.Big v) { if (!u.v.equals(v.v)) return false; }
                else return false;
            }
            a = x.get(0); b = y.get(0);
        }
    }
}
