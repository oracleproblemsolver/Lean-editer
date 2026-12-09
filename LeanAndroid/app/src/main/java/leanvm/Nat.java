package leanvm;

import java.math.BigInteger;

/** Nat / Int 표현 도우미. Nat: Long(0..2^63-1) 또는 Big. Int: 작은 값은 Long(하위 32비트 부호), 그 외 Big. */
public final class Nat {
    static final BigInteger LMAX = BigInteger.valueOf(Long.MAX_VALUE);
    public static BigInteger big(Object o) { return o instanceof Long l ? BigInteger.valueOf(l) : ((Obj.Big) o).v; }
    public static Object of(BigInteger v) { return v.signum() >= 0 && v.bitLength() < 63 ? Obj.box(v.longValue()) : new Obj.Big(v); }
    public static Object of(long v) { return v >= 0 ? Obj.box(v) : new Obj.Big(BigInteger.valueOf(v).add(BigInteger.ONE.shiftLeft(64))); }
    public static Object ofUnsigned(long v) { return v >= 0 ? Obj.box(v) : new Obj.Big(new BigInteger(Long.toUnsignedString(v))); }
    public static boolean small(Object o) { return o instanceof Long; }

    public static Object add(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) { long r = x + y; if (r >= 0) return Obj.box(r); }
        return of(big(a).add(big(b)));
    }
    public static Object sub(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) return x >= y ? Obj.box(x - y) : Obj.box(0);
        BigInteger r = big(a).subtract(big(b)); return r.signum() < 0 ? Obj.box(0) : of(r);
    }
    public static Object mul(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) {
            long hi = Compat.multiplyHigh(x, y), lo = x * y;
            if (hi == 0 && lo >= 0) return Obj.box(lo);
        }
        return of(big(a).multiply(big(b)));
    }
    public static Object div(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) return y == 0 ? Obj.box(0) : Obj.box(x / y);
        BigInteger bb = big(b); return bb.signum() == 0 ? Obj.box(0) : of(big(a).divide(bb));
    }
    public static Object mod(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) return y == 0 ? a : Obj.box(x % y);
        BigInteger bb = big(b); return bb.signum() == 0 ? a : of(big(a).mod(bb));
    }
    public static int cmp(Object a, Object b) {
        if (a instanceof Long x && b instanceof Long y) return Long.compare(x, y);
        return big(a).compareTo(big(b));
    }
    public static boolean eq(Object a, Object b) { return cmp(a, b) == 0; }

    // ---- Int ----
    public static BigInteger ibig(Object o) { return o instanceof Long l ? BigInteger.valueOf((int) (long) l) : ((Obj.Big) o).v; }
    public static Object iof(BigInteger v) {
        if (v.bitLength() < 32) return Obj.box(((long) v.intValue()) & Long.MAX_VALUE);
        return new Obj.Big(v);
    }
    public static Object iof(long v) {
        if (v >= Integer.MIN_VALUE && v <= Integer.MAX_VALUE) return Obj.box(v & Long.MAX_VALUE);
        return new Obj.Big(BigInteger.valueOf(v));
    }
}
