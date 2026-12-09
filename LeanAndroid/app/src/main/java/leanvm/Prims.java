package leanvm;

import java.io.*;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;

/** C 로 구현된 Lean 런타임 기본 함수들의 Java 구현 (Lean 4.15 runtime 소스 기준) */
public final class Prims {
    public interface Fn { Object apply(Object[] a); }
    final Interp I;
    public final HashMap<String, Fn> table = new HashMap<>();
    public PrintStream out = System.out, err = System.err;
    public InputStream in = System.in;
    public long heartbeats = 0;
    public Eval evalFallback;
    /** 오류로 중단된 뒤 표준 입출력 바꿔치기를 원래대로 */
    public Runnable resetStreams = () -> {};
    public final java.util.HashMap<String, Olean> oleanCache = new java.util.HashMap<>();
    public final java.util.List<Object> regions = new java.util.ArrayList<>();
    public String appPath = "/opt/leanvm/bin/lean";
    public boolean initializing = true;

    Prims(Interp I) { this.I = I; RT.install(this); }

    static final Object UNIT = Obj.box(0);
    public static Object ok(Object v) { return new Obj.Ctor(0, new Object[]{v, UNIT}, null); }
    public Object ioErr(String msg) { return new Obj.Ctor(1, new Object[]{I.call("IO.userError", Obj.Str.of(msg)), UNIT}, null); }

    /** extern 호출: irrelevant 인자를 걸러서 기본 함수에 넘긴다 */
    public Object invoke(String c, IR.Decl d, Object[] args) {
        Fn f = table.get(c);
        if (f == null) throw new Interp.LeanError("아직 구현되지 않은 기본 함수: " + c + " (" + d.name + ")");
        int n = 0;
        for (IR.Param p : d.params) if (p.ty != IR.IRR) n++;
        Object[] a;
        if (n == args.length) a = args;
        else {
            a = new Object[n]; int k = 0;
            for (int i = 0; i < d.params.length; i++) if (d.params[i].ty != IR.IRR) a[k++] = args[i];
        }
        return f.apply(a);
    }

    public void def(String name, Fn f) { table.put(name, f); }

    // ----- 자주 쓰는 변환 -----
    public static long u(Object o) { return (Long) o; }
    public static Obj.Str str(Object o) { return (Obj.Str) o; }
    public static Object bool(boolean b) { return b ? 1L : 0L; }
    public static Object natLong(long v) { return Nat.ofUnsigned(v); }
    public static long natToU64(Object o) { return o instanceof Long l ? l : ((Obj.Big) o).v.longValue(); }
    public static int idx(Object o) { return o instanceof Long l && l < Integer.MAX_VALUE ? (int) (long) l : Integer.MAX_VALUE; }

    public void panic(String msg) { err.println("PANIC: " + msg); }

    public Object thunkGet(Obj.Thunk t) {
        if (t.value == null) { Object c = t.closure; t.closure = null; t.value = I.apply(c, Obj.box(0)); }
        return t.value;
    }
}
