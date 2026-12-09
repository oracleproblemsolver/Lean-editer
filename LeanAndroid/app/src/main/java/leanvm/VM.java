package leanvm;

import java.nio.file.*;
import java.util.*;

/** 모듈을 불러와 인터프리터를 준비한다 */
public final class VM {
    public final Loader L = new Loader();
    public Interp I;

    public VM(Path lib, String... mods) throws Exception {
        L.searchPath.add(lib);
        for (String m : mods) L.load(m);
        L.loadIR();
        HashMap<String, String> exp = new HashMap<>();
        for (Olean f : L.modules.values()) {
            Obj.Arr es = Loader.extEntries(f, "Lean.exportAttr");
            if (es == null) continue;
            for (int i = 0; i < es.size; i++) {
                Obj.Ctor p = (Obj.Ctor) es.get(i);
                exp.put(Dump.name(p.get(1)), Dump.name(p.get(0)));
            }
        }
        I = new Interp(L.irDecls, exp);
        for (Olean f : L.modules.values()) I.prims.oleanCache.put(Compat.path(f.path).toAbsolutePath().normalize().toString(), f);
    }

    public Pack pack;
    public Path initLib;

    /** 묶음 파일 + Init olean 폴더로 (Lean 설치 불필요) */
    public VM(Pack pack, Path initLib) {
        this.pack = pack; this.initLib = initLib;
        L.searchPath.add(initLib);
        I = new Interp(new Interp.LazyDecls(pack), pack.exports);
    }

    public static void runBig(Runnable r) throws InterruptedException {
        Throwable[] err = {null};
        Thread t = new Thread(null, () -> { try { r.run(); } catch (Throwable e) { err[0] = e; } }, "lean", Long.getLong("leanvm.stackMB", 1024) << 20);
        t.start(); t.join();
        if (err[0] != null) { if (err[0] instanceof RuntimeException re) throw re; throw new RuntimeException(err[0]); }
    }

    public static void main(String[] a) throws Exception {
        runBig(() -> {
            VM vm; try { vm = new VM(Compat.path(a[0]), "Init"); } catch (Exception e) { throw new RuntimeException(e); }
            Interp I = vm.I;
            System.out.println("toDigits 12345 = " + I.call("String.mk", I.call("Nat.toDigits", 10L, 12345L)));
            System.out.println("toDigits 2^100 = " + I.call("String.mk", I.call("Nat.toDigits", 10L, Nat.of(java.math.BigInteger.ONE.shiftLeft(100)))));
            System.out.println("subscript = " + I.call("Nat.toSubscriptString", 2026L));
            Object s = Obj.Str.of("hello world, 린 증명");
            System.out.println("String.toUpper = " + I.call("String.toUpper", s));
            Object parts = I.call("String.splitOn", Obj.Str.of("a,b,,c"), Obj.Str.of(","));
            System.out.println("splitOn length = " + I.call("List.lengthTR", parts));
        });
    }
}
