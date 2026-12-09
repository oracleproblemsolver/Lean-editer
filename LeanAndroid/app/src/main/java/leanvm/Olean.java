package leanvm;

import java.io.*;
import java.math.BigInteger;
import java.nio.*;
import java.nio.channels.FileChannel;
import java.nio.file.*;
import java.util.HashMap;

/** Lean 4.15 .olean (compacted region) 리더. 객체는 주소로 지연 디코딩된다. */
public final class Olean {
    public final String path;
    final ByteBuffer buf;
    final long base;
    public final String leanVersion, githash;
    final HashMap<Long, Object> cache = new HashMap<>();

    public Olean(Path p) throws IOException {
        path = p.toString();
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.READ)) {
            buf = ch.map(FileChannel.MapMode.READ_ONLY, 0, ch.size()).order(ByteOrder.LITTLE_ENDIAN);
        }
        byte[] m = new byte[5]; buf.get(0, m);
        if (!new String(m).equals("olean")) throw new IOException("olean 파일이 아닙니다: " + p);
        int ver = buf.get(5);
        if (ver != 2) throw new IOException("지원하지 않는 olean 버전 " + ver);
        if (buf.get(6) != 1) throw new IOException("GMP 형식이 아닌 olean 은 아직 지원하지 않습니다");
        leanVersion = cstr(7, 33);
        githash = cstr(40, 40);
        base = buf.getLong(80);
    }

    private String cstr(int off, int max) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < max; i++) { byte b = buf.get(off + i); if (b == 0) break; sb.append((char) b); }
        return sb.toString();
    }

    public Object root() { return decode(buf.getLong(88)); }

    /** 주소(또는 박싱 스칼라)를 객체로 */
    public Object decode(long addr) {
        if ((addr & 1) == 1) return Obj.box(addr >>> 1);
        Object c = cache.get(addr);
        if (c != null) return c;
        int off = (int) (addr - base);
        int hdr = buf.getInt(off + 4);
        int other = (hdr >>> 16) & 0xff, tag = (hdr >>> 24) & 0xff;
        int csSz = hdr & 0xffff;
        Object r;
        if (tag <= 244) {
            int n = other;
            long[] addrs = new long[n];
            for (int i = 0; i < n; i++) addrs[i] = buf.getLong(off + 8 + 8 * i);
            int scStart = off + 8 + 8 * n;
            int total = csSz * 8; // m_cs_sz 는 8바이트 단위가 아닐 수 있다 → 아래에서 보정
            int scLen = Math.max(0, csSz - (8 + 8 * n));
            byte[] sc = null;
            if (scLen > 0) { sc = new byte[scLen]; buf.get(scStart, sc); }
            Obj.Ctor ct = new Obj.Ctor(tag, new Object[n], sc);
            ct.src = this; ct.addrs = addrs; ct.rc = 0;
            r = ct;
        } else if (tag == 246) {
            int n = (int) buf.getLong(off + 8);
            long[] addrs = new long[n];
            for (int i = 0; i < n; i++) addrs[i] = buf.getLong(off + 24 + 8 * i);
            Obj.Arr a = new Obj.Arr(new Object[n], n);
            a.src = this; a.addrs = addrs; a.rc = 0;
            r = a;
        } else if (tag == 248) {
            int n = (int) buf.getLong(off + 8);
            byte[] d = new byte[n * other]; buf.get(off + 24, d);
            Obj.SArr a = new Obj.SArr(d, n, other); a.rc = 0;
            r = a;
        } else if (tag == 249) {
            int size = (int) buf.getLong(off + 8);
            int len = (int) buf.getLong(off + 24);
            byte[] d = new byte[size - 1]; buf.get(off + 32, d);
            Obj.Str s = new Obj.Str(d, size - 1, len); s.rc = 0;
            r = s;
        } else if (tag == 250) {
            int alloc = buf.getInt(off + 8), size = buf.getInt(off + 12);
            long dp = buf.getLong(off + 16);
            int n = Math.abs(size);
            int doff = (int) (dp - base);
            byte[] mag = new byte[n * 8];
            for (int i = 0; i < n; i++) {
                long limb = buf.getLong(doff + 8 * i);
                for (int k = 0; k < 8; k++) mag[mag.length - 1 - (8 * i + k)] = (byte) (limb >>> (8 * k));
            }
            BigInteger v = new BigInteger(1, mag);
            if (size < 0) v = v.negate();
            Obj.Big b = new Obj.Big(v); b.rc = 0;
            r = b;
        } else if (tag == 251) {
            // Thunk: m_value, m_closure
            long v = buf.getLong(off + 8);
            Obj.Thunk t = new Obj.Thunk(decode(v), null); t.rc = 0;
            r = t;
        } else if (tag == 252) {
            long v = buf.getLong(off + 8);
            Obj.Task t = new Obj.Task(decode(v)); t.rc = 0;
            r = t;
        } else if (tag == 253) {
            Obj.Ref f = new Obj.Ref(decode(buf.getLong(off + 8))); f.rc = 0;
            r = f;
        } else {
            throw new IllegalStateException("olean 에서 예상하지 못한 객체 tag " + tag + " @" + off + " in " + path);
        }
        cache.put(addr, r);
        return r;
    }
}
