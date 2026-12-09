package leanvm;

import java.math.BigInteger;
import java.nio.charset.StandardCharsets;

/** Lean 런타임 객체. 박싱된 스칼라(lean_box)는 Java Long 으로 표현한다. */
public abstract class Obj {
    /** 참조 계수. 0 = 영구 객체(olean), >0 = 단일 스레드 RC. */
    public int rc = 1;
    public abstract int tag();
    public boolean isExclusive() { return rc == 1; }

    /** 생성자 객체 */
    public static final class Ctor extends Obj {
        public int tag;
        public final Object[] objs;
        public byte[] sc;            // 스칼라 영역 (없으면 null)
        // 지연 디코딩용
        Olean src; long[] addrs;
        public Ctor(int tag, Object[] objs, byte[] sc) { this.tag = tag; this.objs = objs; this.sc = sc; }
        public int tag() { return tag; }
        public Object get(int i) {
            Object o = objs[i];
            if (o == null && addrs != null) { o = src.decode(addrs[i]); objs[i] = o; }
            return o;
        }
        public void set(int i, Object v) { objs[i] = v; }
        public int numObjs() { return objs.length; }
        public long getU64(int off) { long r = 0; for (int k = 7; k >= 0; k--) r = (r << 8) | (sc[off + k] & 0xff); return r; }
        public int getU32(int off) { int r = 0; for (int k = 3; k >= 0; k--) r = (r << 8) | (sc[off + k] & 0xff); return r; }
        public int getU16(int off) { return (sc[off] & 0xff) | ((sc[off + 1] & 0xff) << 8); }
        public int getU8(int off) { return sc[off] & 0xff; }
        public void setU64(int off, long v) { for (int k = 0; k < 8; k++) { sc[off + k] = (byte) v; v >>>= 8; } }
        public void setU32(int off, int v) { for (int k = 0; k < 4; k++) { sc[off + k] = (byte) v; v >>>= 8; } }
        public void setU16(int off, int v) { sc[off] = (byte) v; sc[off + 1] = (byte) (v >>> 8); }
        public void setU8(int off, int v) { sc[off] = (byte) v; }
    }

    /** Array α */
    public static final class Arr extends Obj {
        public Object[] data; public int size;
        Olean src; long[] addrs;
        public Arr(Object[] d, int n) { data = d; size = n; }
        public int tag() { return 246; }
        public Object get(int i) {
            Object o = data[i];
            if (o == null && addrs != null) { o = src.decode(addrs[i]); data[i] = o; }
            return o;
        }
        public void forceAll() { if (addrs != null) { for (int i = 0; i < size; i++) get(i); addrs = null; src = null; } }
    }

    /** ByteArray / FloatArray 등 스칼라 배열 */
    public static final class SArr extends Obj {
        public byte[] data; public int size; public final int elemSize;
        public SArr(byte[] d, int n, int es) { data = d; size = n; elemSize = es; }
        public int tag() { return 248; }
    }

    /** String: UTF-8 바이트 그대로 (String.Pos 는 바이트 오프셋) */
    public static final class Str extends Obj {
        public byte[] bytes; public int size; public int length; // size = 바이트 수 (NUL 제외)
        public Str(byte[] b, int size, int len) { bytes = b; this.size = size; length = len; }
        public static Str of(String s) { byte[] b = s.getBytes(StandardCharsets.UTF_8); return new Str(b, b.length, s.codePointCount(0, s.length())); }
        public int tag() { return 249; }
        public String toString() { return new String(bytes, 0, size, StandardCharsets.UTF_8); }
    }

    /** 큰 자연수/정수 */
    public static final class Big extends Obj {
        public final BigInteger v;
        public Big(BigInteger v) { this.v = v; }
        public int tag() { return 250; }
        public String toString() { return v.toString(); }
    }

    public static final class Closure extends Obj {
        public final Object fn; public final int arity; public final Object[] fixed;
        public Closure(Object fn, int arity, Object[] fixed) { this.fn = fn; this.arity = arity; this.fixed = fixed; }
        public int tag() { return 245; }
    }

    public static final class Thunk extends Obj {
        public volatile Object value; public Object closure;
        public Thunk(Object v, Object c) { value = v; closure = c; }
        public int tag() { return 251; }
    }

    public static final class Task extends Obj {
        public volatile Object value; public Object closure;
        public String origin = Interp.DEBUG ? Interp.where() : null;
        public Task(Object v) { value = v; }
        public int tag() { return 252; }
    }

    public static final class Ref extends Obj {
        public Object value;
        public Ref(Object v) { value = v; }
        public int tag() { return 253; }
    }

    public static final class External extends Obj {
        public Object value;
        public External(Object v) { value = v; }
        public int tag() { return 254; }
    }

    // ---- 도우미 ----
    public static boolean isScalar(Object o) { return o instanceof Long; }
    public static long unbox(Object o) { return (Long) o; }
    private static final Long[] SMALL = new Long[1024];
    static { for (int i = 0; i < SMALL.length; i++) SMALL[i] = (long) i; }
    public static Object box(long v) { return v >= 0 && v < 1024 ? SMALL[(int) v] : Long.valueOf(v); }
    public static int objTag(Object o) { return o instanceof Long ? (int) (long) (Long) o : ((Obj) o).tag(); }
}
