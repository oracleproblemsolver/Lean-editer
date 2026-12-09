package leanvm;

import java.io.*;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import static leanvm.Prims.*;

/** 기본 함수 등록 */
final class RT {
    static void install(Prims P) {
        nat(P); ints(P); uints(P); floats(P); strings(P); arrays(P); misc(P); IOPrims.install(P); ExprOps.install(P); MVarOps.install(P); Kernel.install(P);
    }

    // ================= Nat / Int =================
    static void nat(Prims P) {
        P.def("lean_nat_add", a -> Nat.add(a[0], a[1]));
        P.def("lean_nat_sub", a -> Nat.sub(a[0], a[1]));
        P.def("lean_nat_mul", a -> Nat.mul(a[0], a[1]));
        P.def("lean_nat_div", a -> Nat.div(a[0], a[1]));
        P.def("lean_nat_mod", a -> Nat.mod(a[0], a[1]));
        P.def("lean_nat_dec_eq", a -> bool(Nat.eq(a[0], a[1])));
        P.def("lean_nat_dec_lt", a -> bool(Nat.cmp(a[0], a[1]) < 0));
        P.def("lean_nat_dec_le", a -> bool(Nat.cmp(a[0], a[1]) <= 0));
        P.def("lean_nat_pred", a -> Nat.sub(a[0], 1L));
        P.def("lean_nat_gcd", a -> Nat.of(Nat.big(a[0]).gcd(Nat.big(a[1]))));
        P.def("lean_nat_land", a -> Nat.of(Nat.big(a[0]).and(Nat.big(a[1]))));
        P.def("lean_nat_lor", a -> Nat.of(Nat.big(a[0]).or(Nat.big(a[1]))));
        P.def("lean_nat_lxor", a -> Nat.of(Nat.big(a[0]).xor(Nat.big(a[1]))));
        P.def("lean_nat_shiftl", a -> { BigInteger s = Nat.big(a[1]); if (s.bitLength() > 31) throw new Interp.LeanError("Nat.shiftLeft 너무 큼"); return Nat.of(Nat.big(a[0]).shiftLeft(s.intValue())); });
        P.def("lean_nat_shiftr", a -> { BigInteger s = Nat.big(a[1]); if (s.bitLength() > 31) return 0L; return Nat.of(Nat.big(a[0]).shiftRight(s.intValue())); });
        P.def("lean_nat_pow", a -> { BigInteger e = Nat.big(a[1]); if (e.bitLength() > 31) throw new Interp.LeanError("Nat.pow 지수가 너무 큼"); return Nat.of(Nat.big(a[0]).pow(e.intValue())); });
        P.def("lean_nat_log2", a -> { BigInteger v = Nat.big(a[0]); return Obj.box(v.signum() == 0 ? 0 : v.bitLength() - 1); });
        P.def("lean_nat_to_int", a -> Nat.iof(Nat.big(a[0])));
        P.def("lean_nat_abs", a -> Nat.of(Nat.ibig(a[0]).abs()));
        P.def("lean_max_small_nat", a -> Obj.box(Long.MAX_VALUE));
        P.def("lean_int_neg_succ_of_nat", a -> Nat.iof(Nat.big(a[0]).add(BigInteger.ONE).negate()));
        P.def("lean_int_add", a -> Nat.iof(Nat.ibig(a[0]).add(Nat.ibig(a[1]))));
        P.def("lean_int_sub", a -> Nat.iof(Nat.ibig(a[0]).subtract(Nat.ibig(a[1]))));
        P.def("lean_int_mul", a -> Nat.iof(Nat.ibig(a[0]).multiply(Nat.ibig(a[1]))));
        P.def("lean_int_neg", a -> Nat.iof(Nat.ibig(a[0]).negate()));
        P.def("lean_int_div", a -> { BigInteger d = Nat.ibig(a[1]); return d.signum() == 0 ? Obj.box(0) : Nat.iof(Nat.ibig(a[0]).divide(d)); });
        P.def("lean_int_mod", a -> { BigInteger d = Nat.ibig(a[1]); return d.signum() == 0 ? a[0] : Nat.iof(Nat.ibig(a[0]).remainder(d)); });
        P.def("lean_int_ediv", a -> { BigInteger n = Nat.ibig(a[0]), d = Nat.ibig(a[1]); if (d.signum() == 0) return Obj.box(0); BigInteger r = n.mod(d.abs()); return Nat.iof(n.subtract(r).divide(d)); });
        P.def("lean_int_emod", a -> { BigInteger n = Nat.ibig(a[0]), d = Nat.ibig(a[1]); if (d.signum() == 0) return a[0]; return Nat.iof(n.mod(d.abs())); });
        P.def("lean_int_dec_eq", a -> bool(Nat.ibig(a[0]).equals(Nat.ibig(a[1]))));
        P.def("lean_int_dec_lt", a -> bool(Nat.ibig(a[0]).compareTo(Nat.ibig(a[1])) < 0));
        P.def("lean_int_dec_le", a -> bool(Nat.ibig(a[0]).compareTo(Nat.ibig(a[1])) <= 0));
        P.def("lean_int_dec_nonneg", a -> bool(Nat.ibig(a[0]).signum() >= 0));
        P.def("lean_int_big_neg", a -> Nat.iof(Nat.ibig(a[0]).negate()));
    }

    // ================= 부호 있는 고정폭 정수 =================
    static long sext(long v, int w) { return w == 64 ? v : (v << (64 - w)) >> (64 - w); }
    static long mask(long v, int w) { return w == 64 ? v : v & ((1L << w) - 1); }

    static void ints(Prims P) {
        String[] names = {"int8", "int16", "int32", "int64", "isize"};
        int[] ws = {8, 16, 32, 64, 64};
        for (int k = 0; k < names.length; k++) {
            final String n = "lean_" + names[k] + "_"; final int w = ws[k];
            P.def(n + "of_int", a -> mask(Nat.ibig(a[0]).longValue(), w));
            P.def(n + "of_nat", a -> mask(Nat.big(a[0]).longValue(), w));
            P.def(n + "to_int", a -> Nat.iof(sext(u(a[0]), w)));
            P.def(n + "to_int_sint", a -> Nat.iof(sext(u(a[0]), w)));
            P.def(n + "neg", a -> mask(-sext(u(a[0]), w), w));
            P.def(n + "add", a -> mask(u(a[0]) + u(a[1]), w));
            P.def(n + "sub", a -> mask(u(a[0]) - u(a[1]), w));
            P.def(n + "mul", a -> mask(u(a[0]) * u(a[1]), w));
            P.def(n + "div", a -> { long x = sext(u(a[0]), w), y = sext(u(a[1]), w); return mask(y == 0 ? 0 : (w == 64 && x == Long.MIN_VALUE && y == -1 ? x : x / y), w); });
            P.def(n + "mod", a -> { long x = sext(u(a[0]), w), y = sext(u(a[1]), w); return mask(y == 0 ? x : (y == -1 ? 0 : x % y), w); });
            P.def(n + "land", a -> mask(u(a[0]) & u(a[1]), w));
            P.def(n + "lor", a -> mask(u(a[0]) | u(a[1]), w));
            P.def(n + "xor", a -> mask(u(a[0]) ^ u(a[1]), w));
            P.def(n + "shift_right", a -> { long s = Math.floorMod(sext(u(a[1]), w), (long) w); return mask(sext(u(a[0]), w) >> s, w); });
            P.def(n + "shift_left", a -> { long s = Math.floorMod(sext(u(a[1]), w), (long) w); return mask(sext(u(a[0]), w) << s, w); });
            P.def(n + "complement", a -> mask(~u(a[0]), w));
            P.def(n + "dec_eq", a -> bool(mask(u(a[0]), w) == mask(u(a[1]), w)));
            P.def(n + "dec_lt", a -> bool(sext(u(a[0]), w) < sext(u(a[1]), w)));
            P.def(n + "dec_le", a -> bool(sext(u(a[0]), w) <= sext(u(a[1]), w)));
            for (int j = 0; j < names.length; j++) { final int w2 = ws[j]; P.def(n + "to_" + names[j], a -> mask(sext(u(a[0]), w), w2)); }
            P.def("lean_bool_to_" + names[k], a -> u(a[0]));
        }
    }

    // ================= 부호 없는 고정폭 정수 =================
    static void uints(Prims P) {
        String[] names = {"uint8", "uint16", "uint32", "uint64", "usize"};
        int[] ws = {8, 16, 32, 64, 64};
        for (int k = 0; k < names.length; k++) {
            final String n = "lean_" + names[k] + "_"; final int w = ws[k];
            P.def(n + "of_nat", a -> mask(natToU64(a[0]), w));
            P.def(n + "of_nat_mk", a -> mask(natToU64(a[0]), w));
            P.def(n + "to_nat", a -> natLong(u(a[0])));
            P.def(n + "add", a -> mask(u(a[0]) + u(a[1]), w));
            P.def(n + "sub", a -> mask(u(a[0]) - u(a[1]), w));
            P.def(n + "mul", a -> mask(u(a[0]) * u(a[1]), w));
            P.def(n + "div", a -> u(a[1]) == 0 ? 0L : Long.divideUnsigned(u(a[0]), u(a[1])));
            P.def(n + "mod", a -> u(a[1]) == 0 ? u(a[0]) : Long.remainderUnsigned(u(a[0]), u(a[1])));
            P.def(n + "land", a -> u(a[0]) & u(a[1]));
            P.def(n + "lor", a -> u(a[0]) | u(a[1]));
            P.def(n + "xor", a -> u(a[0]) ^ u(a[1]));
            P.def(n + "shift_left", a -> mask(u(a[0]) << Long.remainderUnsigned(u(a[1]), w), w));
            P.def(n + "shift_right", a -> u(a[0]) >>> Long.remainderUnsigned(u(a[1]), w));
            P.def(n + "complement", a -> mask(~u(a[0]), w));
            P.def(n + "neg", a -> mask(-u(a[0]), w));
            P.def(n + "log2", a -> { long v = u(a[0]); return v == 0 ? 0L : (long) (63 - Long.numberOfLeadingZeros(v)); });
            P.def(n + "dec_eq", a -> bool(u(a[0]) == u(a[1])));
            P.def(n + "dec_lt", a -> bool(Long.compareUnsigned(u(a[0]), u(a[1])) < 0));
            P.def(n + "dec_le", a -> bool(Long.compareUnsigned(u(a[0]), u(a[1])) <= 0));
            P.def(n + "modn", a -> { BigInteger m = Nat.big(a[1]); if (m.signum() == 0) return u(a[0]); return Nat.big(Nat.ofUnsigned(u(a[0]))).mod(m).longValue(); });
            for (int j = 0; j < names.length; j++) { final int w2 = ws[j]; P.def(n + "to_" + names[j], a -> mask(u(a[0]), w2)); }
            P.def(n + "to_float", a -> { long v = u(a[0]); return v >= 0 ? (double) v : new BigInteger(Long.toUnsignedString(v)).doubleValue(); });
            P.def("lean_bool_to_" + names[k], a -> u(a[0]));
        }
        P.def("lean_usize_of_nat", a -> natToU64(a[0]));
        P.def("lean_uint64_to_usize", a -> u(a[0]));
        P.def("lean_uint64_mix_hash", a -> mixHash(u(a[0]), u(a[1])));
        P.def("lean_uint32_of_nat", a -> mask(natToU64(a[0]), 32));
        P.def("lean_uint8_dec_eq", a -> bool(u(a[0]) == u(a[1])));
    }

    /** lean_uint64_mix_hash: runtime/object.cpp 와 동일 */
    static long mixHash(long h, long k) {
        long m = 0xc6a4a7935bd1e995L; int r = 47;
        k *= m; k ^= k >>> r; k ^= m;
        h ^= k; h *= m;
        return h;
    }

    // ================= Float =================
    static void floats(Prims P) {
        P.def("lean_float_add", a -> (Double) a[0] + (Double) a[1]);
        P.def("lean_float_sub", a -> (Double) a[0] - (Double) a[1]);
        P.def("lean_float_mul", a -> (Double) a[0] * (Double) a[1]);
        P.def("lean_float_div", a -> (Double) a[0] / (Double) a[1]);
        P.def("lean_float_negate", a -> -(Double) a[0]);
        P.def("lean_float_beq", a -> bool(((Double) a[0]).doubleValue() == (Double) a[1]));
        P.def("lean_float_decLt", a -> bool((Double) a[0] < (Double) a[1]));
        P.def("lean_float_decLe", a -> bool((Double) a[0] <= (Double) a[1]));
        P.def("lean_float_isnan", a -> bool(Double.isNaN((Double) a[0])));
        P.def("lean_float_isfinite", a -> bool(Double.isFinite((Double) a[0])));
        P.def("lean_float_isinf", a -> bool(Double.isInfinite((Double) a[0])));
        P.def("lean_float_to_bits", a -> Double.doubleToRawLongBits((Double) a[0]));
        P.def("lean_float_of_bits", a -> Double.longBitsToDouble(u(a[0])));
        P.def("lean_float_of_nat", a -> Nat.big(a[0]).doubleValue());
        P.def("lean_float_of_scientific", a -> new java.math.BigDecimal(Nat.big(a[0])).scaleByPowerOfTen((u(a[1]) != 0 ? -1 : 1) * Nat.big(a[2]).intValue()).doubleValue());
        P.def("lean_float_to_string", a -> Obj.Str.of(fmtFloat((Double) a[0])));
        P.def("lean_float_scaleb", a -> Math.scalb((Double) a[0], Nat.ibig(a[1]).max(BigInteger.valueOf(-100000)).min(BigInteger.valueOf(100000)).intValue()));
        P.def("lean_float_frexp", a -> { double d = (Double) a[0]; if (d == 0 || !Double.isFinite(d)) return new Obj.Ctor(0, new Object[]{Interp.box(IR.FLOAT, d), Nat.iof(0)}, null); int e = Math.getExponent(d) + 1; double m = d / Math.scalb(1.0, e); if (Math.abs(m) < 0.5) { m *= 2; e--; } return new Obj.Ctor(0, new Object[]{Interp.box(IR.FLOAT, m), Nat.iof(e)}, null); });
        String[] f1 = {"sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "exp", "log", "log2", "log10", "sqrt", "cbrt", "ceil", "floor", "round", "fabs", "exp2", "asinh", "acosh", "atanh"};
        for (String f : f1) P.def(f, a -> math1(f, (Double) a[0]));
        P.def("atan2", a -> Math.atan2((Double) a[0], (Double) a[1]));
        P.def("pow", a -> Math.pow((Double) a[0], (Double) a[1]));
        for (String t : new String[]{"uint8", "uint16", "uint32", "uint64", "usize"}) {
            int w = t.equals("uint8") ? 8 : t.equals("uint16") ? 16 : t.equals("uint32") ? 32 : 64;
            P.def("lean_float_to_" + t, a -> { double d = (Double) a[0]; if (!(d >= 0)) return 0L; double max = w == 64 ? 1.8446744073709552E19 : Math.pow(2, w); if (d >= max) return w == 64 ? -1L : (1L << w) - 1; return w == 64 && d >= 9.223372036854775807E18 ? new java.math.BigDecimal(d).toBigInteger().longValue() : (long) d; });
        }
    }
    static double math1(String f, double x) {
        switch (f) {
            case "sin": return Math.sin(x); case "cos": return Math.cos(x); case "tan": return Math.tan(x);
            case "asin": return Math.asin(x); case "acos": return Math.acos(x); case "atan": return Math.atan(x);
            case "sinh": return Math.sinh(x); case "cosh": return Math.cosh(x); case "tanh": return Math.tanh(x);
            case "exp": return Math.exp(x); case "log": return Math.log(x); case "log2": return Math.log(x) / Math.log(2);
            case "log10": return Math.log10(x); case "sqrt": return Math.sqrt(x); case "cbrt": return Math.cbrt(x);
            case "ceil": return Math.ceil(x); case "floor": return Math.floor(x); case "round": return x < 0 ? -Math.floor(-x + 0.5) : Math.floor(x + 0.5);
            case "fabs": return Math.abs(x); case "exp2": return Math.pow(2, x);
            case "asinh": return Math.log(x + Math.sqrt(x * x + 1)); case "acosh": return Math.log(x + Math.sqrt(x * x - 1)); case "atanh": return 0.5 * Math.log((1 + x) / (1 - x));
        }
        throw new IllegalArgumentException(f);
    }
    /** C++ std::to_string(double) 과 같은 "%f" 형식 */
    static String fmtFloat(double d) {
        if (Double.isNaN(d)) return "NaN";
        if (Double.isInfinite(d)) return d > 0 ? "inf" : "-inf";
        return String.format(Locale.ROOT, "%f", d);
    }

    // ================= String =================
    static boolean first(byte b) { return (b & 0xc0) != 0x80; }
    static int decodeAt(byte[] s, int size, int i) {
        int c = s[i] & 0xff;
        if (c < 0x80) return c;
        if ((c & 0xe0) == 0xc0 && i + 1 < size) return ((c & 0x1f) << 6) | (s[i + 1] & 0x3f);
        if ((c & 0xf0) == 0xe0 && i + 2 < size) return ((c & 0x0f) << 12) | ((s[i + 1] & 0x3f) << 6) | (s[i + 2] & 0x3f);
        if ((c & 0xf8) == 0xf0 && i + 3 < size) return ((c & 0x07) << 18) | ((s[i + 1] & 0x3f) << 12) | ((s[i + 2] & 0x3f) << 6) | (s[i + 3] & 0x3f);
        return 'A';
    }
    static int csize(int c) { return c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4; }
    static int encode(byte[] b, int o, int c) {
        if (c < 0x80) { b[o] = (byte) c; return 1; }
        if (c < 0x800) { b[o] = (byte) (0xc0 | (c >> 6)); b[o + 1] = (byte) (0x80 | (c & 0x3f)); return 2; }
        if (c < 0x10000) { b[o] = (byte) (0xe0 | (c >> 12)); b[o + 1] = (byte) (0x80 | ((c >> 6) & 0x3f)); b[o + 2] = (byte) (0x80 | (c & 0x3f)); return 3; }
        b[o] = (byte) (0xf0 | (c >> 18)); b[o + 1] = (byte) (0x80 | ((c >> 12) & 0x3f)); b[o + 2] = (byte) (0x80 | ((c >> 6) & 0x3f)); b[o + 3] = (byte) (0x80 | (c & 0x3f)); return 4;
    }
    static Obj.Str mkStr(byte[] src, int off, int n) {
        byte[] b = Arrays.copyOfRange(src, off, off + n);
        int len = 0; for (int i = 0; i < n; i++) if (first(b[i])) len++;
        return new Obj.Str(b, n, len);
    }
    static Obj.Str ensureExclusive(Obj.Str s, int extra) {
        if (s.rc == 1) {
            if (s.bytes.length < s.size + extra) s.bytes = Arrays.copyOf(s.bytes, Math.max(s.size + extra, s.bytes.length * 2 + 8));
            return s;
        }
        Interp.dec(s);
        Obj.Str r = new Obj.Str(Arrays.copyOf(s.bytes, Math.max(s.size + extra, s.size * 2 + 8)), s.size, s.length);
        return r;
    }
    static long hashBytes(byte[] b, int len, long seed) {
        long m = 0xc6a4a7935bd1e995L; int r = 47;
        long h = seed ^ (len * m);
        int nblocks = len / 8;
        for (int i = 0; i < nblocks; i++) {
            long k = 0; for (int j = 7; j >= 0; j--) k = (k << 8) | (b[i * 8 + j] & 0xff);
            k *= m; k ^= k >>> r; k *= m; h ^= k; h *= m;
        }
        int t = nblocks * 8;
        switch (len & 7) {
            case 7: h ^= (long) (b[t + 6] & 0xff) << 48;
            case 6: h ^= (long) (b[t + 5] & 0xff) << 40;
            case 5: h ^= (long) (b[t + 4] & 0xff) << 32;
            case 4: h ^= (long) (b[t + 3] & 0xff) << 24;
            case 3: h ^= (long) (b[t + 2] & 0xff) << 16;
            case 2: h ^= (long) (b[t + 1] & 0xff) << 8;
            case 1: h ^= (long) (b[t] & 0xff); h *= m;
        }
        h ^= h >>> r; h *= m; h ^= h >>> r;
        return h;
    }

    static void strings(Prims P) {
        P.def("lean_string_length", a -> Obj.box(str(a[0]).length));
        P.def("lean_string_utf8_byte_size", a -> Obj.box(str(a[0]).size));
        P.def("lean_string_hash", a -> hashBytes(str(a[0]).bytes, str(a[0]).size, 11));
        P.def("lean_string_dec_eq", a -> { Obj.Str x = str(a[0]), y = str(a[1]); return bool(x == y || (x.size == y.size && Compat.eqRange(x.bytes, 0, x.size, y.bytes, 0, y.size))); });
        P.def("lean_string_dec_lt", a -> { Obj.Str x = str(a[0]), y = str(a[1]); return bool(Compat.cmpUnsigned(x.bytes, 0, x.size, y.bytes, 0, y.size) < 0); });
        P.def("lean_string_lt", a -> { Obj.Str x = str(a[0]), y = str(a[1]); return bool(Compat.cmpUnsigned(x.bytes, 0, x.size, y.bytes, 0, y.size) < 0); });
        P.def("lean_string_append", a -> {
            Obj.Str x = str(a[0]), y = str(a[1]);
            if (y.size == 0) return x;
            Obj.Str r = ensureExclusive(x, y.size);
            System.arraycopy(y.bytes, 0, r.bytes, r.size, y.size);
            r.size += y.size; r.length += y.length;
            return r;
        });
        P.def("lean_string_push", a -> {
            Obj.Str r = ensureExclusive(str(a[0]), 4);
            r.size += encode(r.bytes, r.size, (int) u(a[1])); r.length++;
            return r;
        });
        P.def("lean_string_utf8_get", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l) || l >= s.size) return (long) 'A';
            return (long) decodeAt(s.bytes, s.size, (int) (long) l);
        });
        P.def("lean_string_utf8_get_fast", a -> (long) decodeAt(str(a[0]).bytes, str(a[0]).size, (int) u(a[1])));
        P.def("lean_string_utf8_get_bang", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l) || l >= s.size) return (long) 'A';
            return (long) decodeAt(s.bytes, s.size, (int) (long) l);
        });
        P.def("lean_string_utf8_get_opt", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l) || l >= s.size) return Obj.box(0);
            return new Obj.Ctor(1, new Object[]{Obj.box(decodeAt(s.bytes, s.size, (int) (long) l))}, null);
        });
        P.def("lean_string_utf8_next", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l)) return Nat.add(a[1], 1L);
            int i = (int) (long) l; if (i >= s.size) return Obj.box(i + 1);
            int c = s.bytes[i] & 0xff;
            return Obj.box(i + ((c & 0x80) == 0 ? 1 : (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3 : (c & 0xf8) == 0xf0 ? 4 : 1));
        });
        P.def("lean_string_utf8_next_fast", a -> {
            Obj.Str s = str(a[0]); int i = (int) u(a[1]); int c = s.bytes[i] & 0xff;
            return Obj.box(i + ((c & 0x80) == 0 ? 1 : (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3 : (c & 0xf8) == 0xf0 ? 4 : 1));
        });
        P.def("lean_string_utf8_prev", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l)) return Nat.sub(a[1], 1L);
            int i = (int) (long) l; if (i == 0 || i > s.size) return Obj.box(0);
            i--; while (i > 0 && !first(s.bytes[i])) i--;
            return Obj.box(i);
        });
        P.def("lean_string_utf8_at_end", a -> { Obj.Str s = str(a[0]); return bool(!(a[1] instanceof Long l) || l >= s.size); });
        P.def("lean_string_is_valid_pos", a -> {
            Obj.Str s = str(a[0]); if (!(a[1] instanceof Long l)) return 0L;
            if (l > s.size) return 0L; if (l == s.size) return 1L; return bool(first(s.bytes[(int) (long) l]));
        });
        P.def("lean_string_utf8_extract", a -> {
            Obj.Str s = str(a[0]);
            if (!(a[1] instanceof Long b0) || !(a[2] instanceof Long e0)) { Interp.inc(s); return s; }
            int b = (int) Math.min(b0, Integer.MAX_VALUE), e = (int) Math.min(e0, Integer.MAX_VALUE), sz = s.size;
            if (b >= e || b >= sz) return Obj.Str.of("");
            if (!first(s.bytes[b])) return Obj.Str.of("");
            if (e > sz) e = sz;
            if (e < sz && !first(s.bytes[e])) e = sz;
            return mkStr(s.bytes, b, e - b);
        });
        P.def("lean_string_utf8_set", a -> {
            Obj.Str s = str(a[0]);
            if (!(a[1] instanceof Long l) || l >= s.size) return s;
            int i = (int) (long) l;
            if (!first(s.bytes[i])) return s;
            int old = decodeAt(s.bytes, s.size, i), oc = csize(old), c = (int) u(a[2]), nc = csize(c);
            byte[] nb = new byte[s.size - oc + nc + 4];
            System.arraycopy(s.bytes, 0, nb, 0, i);
            encode(nb, i, c);
            System.arraycopy(s.bytes, i + oc, nb, i + nc, s.size - i - oc);
            Interp.dec(s);
            return new Obj.Str(nb, s.size - oc + nc, s.length);
        });
        P.def("lean_string_mk", a -> { // List Char → String
            ByteArrayOutputStream bo = new ByteArrayOutputStream(); byte[] t = new byte[4]; int len = 0;
            Object l = a[0];
            while (l instanceof Obj.Ctor c) { int ch = (int) (long) (Long) Interp.unbox(IR.U32, c.get(0)); int n = encode(t, 0, ch); bo.write(t, 0, n); len++; l = c.get(1); }
            byte[] b = bo.toByteArray(); return new Obj.Str(b, b.length, len);
        });
        P.def("lean_string_data", a -> { // String → List Char
            Obj.Str s = str(a[0]); ArrayList<Integer> cs = new ArrayList<>();
            for (int i = 0; i < s.size; ) { int c = decodeAt(s.bytes, s.size, i); cs.add(c); int b = s.bytes[i] & 0xff; i += (b & 0x80) == 0 ? 1 : (b & 0xe0) == 0xc0 ? 2 : (b & 0xf0) == 0xe0 ? 3 : 4; }
            Object r = Obj.box(0);
            for (int k = cs.size() - 1; k >= 0; k--) r = new Obj.Ctor(1, new Object[]{Obj.box(cs.get(k)), r}, null);
            return r;
        });
        P.def("lean_string_of_usize", a -> Obj.Str.of(Long.toUnsignedString(u(a[0]))));
        P.def("lean_string_to_utf8", a -> { Obj.Str s = str(a[0]); return new Obj.SArr(Arrays.copyOf(s.bytes, s.size), s.size, 1); });
        P.def("lean_string_from_utf8_unchecked", a -> { Obj.SArr b = (Obj.SArr) a[0]; return mkStr(b.data, 0, b.size); });
        P.def("lean_string_validate_utf8", a -> { Obj.SArr b = (Obj.SArr) a[0]; return bool(validUtf8(b.data, b.size)); });
        P.def("lean_string_get_byte_fast", a -> (long) (str(a[0]).bytes[(int) u(a[1])] & 0xff));
    }
    static boolean validUtf8(byte[] b, int n) {
        int i = 0;
        while (i < n) {
            int c = b[i] & 0xff;
            int k = c < 0x80 ? 1 : (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3 : (c & 0xf8) == 0xf0 ? 4 : 0;
            if (k == 0 || i + k > n) return false;
            for (int j = 1; j < k; j++) if ((b[i + j] & 0xc0) != 0x80) return false;
            int cp = decodeAt(b, n, i);
            if (k == 2 && cp < 0x80 || k == 3 && (cp < 0x800 || (cp >= 0xd800 && cp <= 0xdfff)) || k == 4 && (cp < 0x10000 || cp > 0x10ffff)) return false;
            i += k;
        }
        return true;
    }

    // ================= Array / ByteArray / FloatArray =================
    static Obj.Arr exclusiveArr(Obj.Arr a, int extra) {
        a.forceAll();
        if (a.rc == 1) {
            if (a.data.length < a.size + extra) a.data = Arrays.copyOf(a.data, Math.max(a.size + extra, a.data.length * 2 + 4));
            return a;
        }
        Object[] d = Arrays.copyOf(a.data, Math.max(a.size + extra, a.size));
        for (int i = 0; i < a.size; i++) Interp.inc(d[i]);
        Interp.dec(a);
        return new Obj.Arr(d, a.size);
    }
    static void arrays(Prims P) {
        P.def("lean_mk_empty_array_with_capacity", a -> new Obj.Arr(new Object[Math.min(idx(a[0]), 1 << 20)], 0));
        P.def("lean_array_mk", a -> { ArrayList<Object> l = new ArrayList<>(); Object x = a[0]; while (x instanceof Obj.Ctor c) { Object e = c.get(0); Interp.inc(e); l.add(e); x = c.get(1); } Interp.dec(a[0]); return new Obj.Arr(l.toArray(), l.size()); });
        P.def("lean_array_to_list", a -> { Obj.Arr ar = (Obj.Arr) a[0]; Object r = Obj.box(0); for (int i = ar.size - 1; i >= 0; i--) { Object e = ar.get(i); Interp.inc(e); r = new Obj.Ctor(1, new Object[]{e, r}, null); } return r; });
        P.def("lean_array_get_size", a -> Obj.box(((Obj.Arr) a[0]).size));
        P.def("lean_array_size", a -> (long) ((Obj.Arr) a[0]).size);
        P.def("lean_array_fget", a -> { Object e = ((Obj.Arr) a[0]).get(idx(a[1])); Interp.inc(e); return e; });
        P.def("lean_array_uget", a -> { Object e = ((Obj.Arr) a[0]).get((int) u(a[1])); Interp.inc(e); return e; });
        P.def("lean_array_get", a -> { // (default, arr, i)
            Obj.Arr ar = (Obj.Arr) a[1]; int i = idx(a[2]);
            if (i >= ar.size) { P.panic("index out of bounds"); return a[0]; }
            Interp.dec(a[0]); Object e = ar.get(i); Interp.inc(e); return e;
        });
        P.def("lean_array_fset", a -> { Obj.Arr ar = exclusiveArr((Obj.Arr) a[0], 0); int i = idx(a[1]); Interp.dec(ar.data[i]); ar.data[i] = a[2]; return ar; });
        P.def("lean_array_uset", a -> { Obj.Arr ar = exclusiveArr((Obj.Arr) a[0], 0); int i = (int) u(a[1]); Interp.dec(ar.data[i]); ar.data[i] = a[2]; return ar; });
        P.def("lean_array_set", a -> {
            Obj.Arr ar = (Obj.Arr) a[0]; int i = idx(a[1]);
            if (i >= ar.size) { Interp.dec(a[2]); P.panic("index out of bounds"); return ar; }
            ar = exclusiveArr(ar, 0); Interp.dec(ar.data[i]); ar.data[i] = a[2]; return ar;
        });
        P.def("lean_array_push", a -> { Obj.Arr ar = exclusiveArr((Obj.Arr) a[0], 1); ar.data[ar.size++] = a[1]; return ar; });
        P.def("lean_array_pop", a -> { Obj.Arr ar = (Obj.Arr) a[0]; if (ar.size == 0) return ar; ar = exclusiveArr(ar, 0); ar.size--; Interp.dec(ar.data[ar.size]); ar.data[ar.size] = null; return ar; });
        P.def("lean_array_fswap", a -> { Obj.Arr ar = exclusiveArr((Obj.Arr) a[0], 0); int i = idx(a[1]), j = idx(a[2]); Object t = ar.data[i]; ar.data[i] = ar.data[j]; ar.data[j] = t; return ar; });
        P.def("lean_array_swap", a -> { Obj.Arr ar = (Obj.Arr) a[0]; int i = idx(a[1]), j = idx(a[2]); if (i >= ar.size || j >= ar.size) return ar; ar = exclusiveArr(ar, 0); Object t = ar.data[i]; ar.data[i] = ar.data[j]; ar.data[j] = t; return ar; });
        P.def("lean_mk_array", a -> { int n = idx(a[0]); Object[] d = new Object[n]; for (int i = 0; i < n; i++) { d[i] = a[1]; } if (n > 1) Interp.inc(a[1], n - 1); if (n == 0) Interp.dec(a[1]); return new Obj.Arr(d, n); });
        P.def("lean_array_extract", a -> { Obj.Arr ar = (Obj.Arr) a[0]; int s = idx(a[1]), e = Math.min(idx(a[2]), ar.size); if (s >= e) return new Obj.Arr(new Object[0], 0); Object[] d = new Object[e - s]; for (int i = s; i < e; i++) { d[i - s] = ar.get(i); Interp.inc(d[i - s]); } return new Obj.Arr(d, e - s); });
        P.def("lean_copy_expand_array", a -> exclusiveArr((Obj.Arr) a[0], 1));
        // ByteArray
        P.def("lean_mk_empty_byte_array", a -> new Obj.SArr(new byte[Math.min(idx(a[0]), 1 << 20)], 0, 1));
        P.def("lean_byte_array_mk", a -> { ByteArrayOutputStream bo = new ByteArrayOutputStream(); Object x = ((Obj.Arr) a[0]); Obj.Arr ar = (Obj.Arr) x; for (int i = 0; i < ar.size; i++) bo.write((int) (long) (Long) Interp.unbox(IR.U8, ar.get(i))); byte[] b = bo.toByteArray(); return new Obj.SArr(b, b.length, 1); });
        P.def("lean_byte_array_data", a -> { Obj.SArr s = (Obj.SArr) a[0]; Object[] d = new Object[s.size]; for (int i = 0; i < s.size; i++) d[i] = Obj.box(s.data[i] & 0xff); return new Obj.Arr(d, s.size); });
        P.def("lean_byte_array_size", a -> Obj.box(((Obj.SArr) a[0]).size));
        P.def("lean_sarray_size", a -> (long) ((Obj.SArr) a[0]).size);
        P.def("lean_byte_array_uget", a -> (long) (((Obj.SArr) a[0]).data[(int) u(a[1])] & 0xff));
        P.def("lean_byte_array_fget", a -> (long) (((Obj.SArr) a[0]).data[idx(a[1])] & 0xff));
        P.def("lean_byte_array_get", a -> { Obj.SArr s = (Obj.SArr) a[0]; int i = idx(a[1]); if (i >= s.size) { P.panic("index out of bounds"); return 0L; } return (long) (s.data[i] & 0xff); });
        P.def("lean_byte_array_push", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 1); s.data[s.size++] = (byte) u(a[1]); return s; });
        P.def("lean_byte_array_set", a -> { Obj.SArr s = (Obj.SArr) a[0]; int i = idx(a[1]); if (i >= s.size) return s; s = exclusiveS(s, 0); s.data[i] = (byte) u(a[2]); return s; });
        P.def("lean_byte_array_uset", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 0); s.data[(int) u(a[1])] = (byte) u(a[2]); return s; });
        P.def("lean_byte_array_fset", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 0); s.data[idx(a[1])] = (byte) u(a[2]); return s; });
        P.def("lean_byte_array_hash", a -> hashBytes(((Obj.SArr) a[0]).data, ((Obj.SArr) a[0]).size, 11));
        P.def("lean_byte_array_copy_slice", a -> { // src srcOff dest destOff len exact
            Obj.SArr src = (Obj.SArr) a[0]; int so = Math.min(idx(a[1]), src.size);
            Obj.SArr dst = (Obj.SArr) a[2]; int dof = Math.min(idx(a[3]), dst.size);
            int len = Math.min(idx(a[4]), src.size - so);
            int newSize = Math.max(dst.size, dof + len);
            Obj.SArr r = exclusiveS(dst, newSize - dst.size);
            System.arraycopy(src.data, so, r.data, dof, len);
            r.size = newSize;
            return r;
        });
        // FloatArray
        P.def("lean_mk_empty_float_array", a -> new Obj.SArr(new byte[0], 0, 8));
        P.def("lean_float_array_size", a -> Obj.box(((Obj.SArr) a[0]).size));
        P.def("lean_float_array_push", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 1); putD(s, s.size++, (Double) a[1]); return s; });
        P.def("lean_float_array_uget", a -> getD((Obj.SArr) a[0], (int) u(a[1])));
        P.def("lean_float_array_fget", a -> getD((Obj.SArr) a[0], idx(a[1])));
        P.def("lean_float_array_get", a -> { Obj.SArr s = (Obj.SArr) a[0]; int i = idx(a[1]); return i < s.size ? getD(s, i) : 0.0; });
        P.def("lean_float_array_uset", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 0); putD(s, (int) u(a[1]), (Double) a[2]); return s; });
        P.def("lean_float_array_fset", a -> { Obj.SArr s = exclusiveS((Obj.SArr) a[0], 0); putD(s, idx(a[1]), (Double) a[2]); return s; });
        P.def("lean_float_array_set", a -> { Obj.SArr s = (Obj.SArr) a[0]; int i = idx(a[1]); if (i >= s.size) return s; s = exclusiveS(s, 0); putD(s, i, (Double) a[2]); return s; });
        P.def("lean_float_array_mk", a -> { Obj.Arr ar = (Obj.Arr) a[0]; Obj.SArr s = new Obj.SArr(new byte[ar.size * 8], ar.size, 8); for (int i = 0; i < ar.size; i++) putD(s, i, (Double) Interp.unbox(IR.FLOAT, ar.get(i))); return s; });
        P.def("lean_float_array_data", a -> { Obj.SArr s = (Obj.SArr) a[0]; Object[] d = new Object[s.size]; for (int i = 0; i < s.size; i++) d[i] = Interp.box(IR.FLOAT, getD(s, i)); return new Obj.Arr(d, s.size); });
    }
    static Obj.SArr exclusiveS(Obj.SArr s, int extra) {
        int need = (s.size + extra) * s.elemSize;
        if (s.rc == 1) { if (s.data.length < need) s.data = Arrays.copyOf(s.data, Math.max(need, s.data.length * 2 + 8)); return s; }
        Interp.dec(s);
        return new Obj.SArr(Arrays.copyOf(s.data, Math.max(need, s.data.length)), s.size, s.elemSize);
    }
    static double getD(Obj.SArr s, int i) { long v = 0; for (int k = 7; k >= 0; k--) v = (v << 8) | (s.data[i * 8 + k] & 0xff); return Double.longBitsToDouble(v); }
    static void putD(Obj.SArr s, int i, double d) { long v = Double.doubleToRawLongBits(d); for (int k = 0; k < 8; k++) { s.data[i * 8 + k] = (byte) v; v >>>= 8; } }

    // ================= 기타 =================
    static void misc(Prims P) {
        P.def("lean_panic_fn", a -> { P.panic(a[1].toString()); return a[0]; });
        P.def("lean_dbg_trace", a -> { P.err.println(a[0]); return P.I.apply(a[1], Obj.box(0)); });
        P.def("lean_dbg_trace_if_shared", a -> a[1]);
        P.def("lean_dbg_sleep", a -> P.I.apply(a[1], Obj.box(0)));
        P.def("lean_dbg_stack_trace", a -> P.I.apply(a[0], Obj.box(0)));
        P.def("lean_ptr_addr", a -> (long) System.identityHashCode(a[0]));
        P.def("lean_is_exclusive_obj", a -> bool(a[0] instanceof Obj o && o.rc == 1));
        P.def("lean_runtime_mark_persistent", a -> { Interp.markPersistent(a[0]); return ok(a[0]); });
        P.def("lean_runtime_mark_multi_threaded", a -> ok(a[0]));
        P.def("lean_eval_const", a -> { // (env, opts, constName) → Except String α
            String n = Dump.name(a[2]);
            IR.Decl d = P.I.decls.get(n);
            if (d == null) {
                Object od = P.I.call("Lean.IR.findEnvDecl", a[0], a[2]);
                if (od instanceof Obj.Ctor some) { d = IR.decl(some.get(0)); P.I.addDecl(d); }
            }
            if (d == null) {
                try {
                    Object v = P.evalFallback.evalConst(a[0], a[2]);
                    return new Obj.Ctor(1, new Object[]{v}, null);
                } catch (Eval.EvalError ex) {
                    return new Obj.Ctor(0, new Object[]{Obj.Str.of(ex.getMessage())}, null);
                }
            }
            Object v = d.params.length == 0 ? P.I.constant(d) : new Obj.Closure(d, d.params.length, new Object[0]);
            Interp.inc(v);
            return new Obj.Ctor(1, new Object[]{v}, null);
        });
        P.def("lean_profileit", a -> P.I.apply(a[2], Obj.box(0)));
        P.def("lean_strict_or", a -> bool(u(a[0]) != 0 || u(a[1]) != 0));
        P.def("lean_strict_and", a -> bool(u(a[0]) != 0 && u(a[1]) != 0));
        P.def("lean_name_eq", a -> bool(nameEq(a[0], a[1])));
        P.def("lean_sharecommon_eq", a -> bool(a[0] == a[1]));
        P.def("lean_sharecommon_hash", a -> (long) System.identityHashCode(a[0]));
        P.def("lean_sharecommon_quick", a -> a[0]);
        P.def("lean_state_sharecommon", a -> new Obj.Ctor(0, new Object[]{a[1], a[0]}, null));
        P.def("lean_closure_max_args", a -> Obj.box(16));
        P.def("lean_get_max_ctor_fields", a -> Obj.box(256));
        P.def("lean_get_max_ctor_scalars_size", a -> Obj.box(1024));
        P.def("lean_get_max_ctor_tag", a -> Obj.box(244));
        P.def("lean_get_usize_size", a -> Nat.of(BigInteger.ONE.shiftLeft(64)));
        P.def("lean_system_platform_nbits", a -> Obj.box(64));
        P.def("lean_system_platform_windows", a -> 0L);
        P.def("lean_system_platform_osx", a -> 0L);
        P.def("lean_system_platform_emscripten", a -> 0L);
        P.def("lean_system_platform_target", a -> Obj.Str.of("x86_64-unknown-linux-gnu"));
        P.def("lean_internal_is_stage0", a -> 0L);
        P.def("lean_internal_has_llvm_backend", a -> 0L);
        P.def("lean_version_get_major", a -> Obj.box(4));
        P.def("lean_version_get_minor", a -> Obj.box(15));
        P.def("lean_version_get_patch", a -> Obj.box(0));
        P.def("lean_version_get_is_release", a -> 1L);
        P.def("lean_version_get_special_desc", a -> Obj.Str.of(""));
        P.def("lean_get_githash", a -> Obj.Str.of("11651562caae0a0b3973811508db2ab8903d3854"));
        P.def("lean_libuv_version", a -> Obj.box(0));
        P.def("lean_hashmap_mk_idx", a -> (long) (u(a[1]) & (natToU64(a[0]) - 1)));
        P.def("lean_hashset_mk_idx", a -> (long) (u(a[1]) & (natToU64(a[0]) - 1)));
        // Thunk
        P.def("lean_mk_thunk", a -> new Obj.Thunk(null, a[0]));
        P.def("lean_thunk_pure", a -> new Obj.Thunk(a[0], null));
        P.def("lean_thunk_get_own", a -> { Object v = P.thunkGet((Obj.Thunk) a[0]); Interp.inc(v); return v; });
        P.def("lean_thunk_get", a -> P.thunkGet((Obj.Thunk) a[0]));
        // Task (동기 실행)
        P.def("lean_task_pure", a -> new Obj.Task(a[0]));
        P.def("lean_task_spawn", a -> new Obj.Task(P.I.apply(a[0], Obj.box(0))));
        P.def("lean_task_get_own", a -> { Object v = ((Obj.Task) a[0]).value; Interp.inc(v); return v; });
        P.def("lean_task_get", a -> ((Obj.Task) a[0]).value);
        P.def("lean_task_map", a -> { Object v = ((Obj.Task) a[1]).value;
            if (System.getenv("LEANVM_DEBUG") != null) { StringBuilder sb = new StringBuilder(); Dump.show(sb, v, 2, 2); System.err.println("[task_map] value=" + sb + " origin=" + ((Obj.Task) a[1]).origin); } Interp.inc(v); return new Obj.Task(P.I.apply(a[0], v)); });
        P.def("lean_task_bind", a -> { Object v = ((Obj.Task) a[0]).value; Interp.inc(v); return P.I.apply(a[1], v); });
        // ST.Ref
        P.def("lean_st_mk_ref", a -> ok(new Obj.Ref(a[0])));
        P.def("lean_st_ref_get", a -> { Object v = ((Obj.Ref) a[0]).value; Interp.inc(v); return ok(v); });
        P.def("lean_st_ref_set", a -> { Obj.Ref r = (Obj.Ref) a[0]; Object old = r.value; r.value = a[1]; Interp.dec(old); return ok(Obj.box(0)); });
        P.def("lean_st_ref_swap", a -> { Obj.Ref r = (Obj.Ref) a[0]; Object old = r.value; r.value = a[1]; return ok(old); });
        P.def("lean_st_ref_take", a -> { Obj.Ref r = (Obj.Ref) a[0]; Object old = r.value; r.value = Obj.box(0); return ok(old); });
        P.def("lean_st_ref_ptr_eq", a -> ok(bool(a[0] == a[1])));
    }

    static boolean nameEq(Object a, Object b) {
        while (true) {
            if (a == b) return true;
            if (a instanceof Long || b instanceof Long) return false;
            Obj.Ctor x = (Obj.Ctor) a, y = (Obj.Ctor) b;
            if (x.tag != y.tag) return false;
            if (x.sc != null && y.sc != null && x.getU64(0) != y.getU64(0)) return false;
            Object p = x.get(1), q = y.get(1);
            if (x.tag == 1) { Obj.Str s = (Obj.Str) p, t = (Obj.Str) q; if (s.size != t.size || !Compat.eqRange(s.bytes, 0, s.size, t.bytes, 0, t.size)) return false; }
            else if (!Nat.eq(p, q)) return false;
            a = x.get(0); b = y.get(0);
        }
    }
}
