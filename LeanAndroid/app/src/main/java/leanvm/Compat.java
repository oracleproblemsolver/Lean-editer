package leanvm;

import java.io.*;
import java.nio.file.*;

/** 안드로이드(API 30+)에도 있는 API 만 쓰기 위한 도우미 */
public final class Compat {
    public static Path path(String first, String... more) { return Paths.get(first, more); }
    public static String readString(Path p) throws IOException { return new String(Files.readAllBytes(p), java.nio.charset.StandardCharsets.UTF_8); }
    public static int cmpUnsigned(byte[] a, int aFrom, int aTo, byte[] b, int bFrom, int bTo) {
        int n = Math.min(aTo - aFrom, bTo - bFrom);
        for (int i = 0; i < n; i++) { int x = a[aFrom + i] & 0xff, y = b[bFrom + i] & 0xff; if (x != y) return x < y ? -1 : 1; }
        return Integer.compare(aTo - aFrom, bTo - bFrom);
    }
    public static boolean eqRange(byte[] a, int aFrom, int aTo, byte[] b, int bFrom, int bTo) {
        if (aTo - aFrom != bTo - bFrom) return false;
        for (int i = 0; i < aTo - aFrom; i++) if (a[aFrom + i] != b[bFrom + i]) return false;
        return true;
    }
    public static long multiplyHigh(long x, long y) {
        long x1 = x >> 32, x2 = x & 0xFFFFFFFFL, y1 = y >> 32, y2 = y & 0xFFFFFFFFL;
        long z2 = x2 * y2, t = x1 * y2 + (z2 >>> 32), z1 = t & 0xFFFFFFFFL, z0 = t >> 32;
        z1 += x2 * y1;
        return x1 * y1 + z0 + (z1 >> 32);
    }
    public static int readN(InputStream in, byte[] b, int off, int len) throws IOException {
        int n = 0;
        while (n < len) { int r = in.read(b, off + n, len - n); if (r < 0) break; n += r; }
        return n;
    }
}
