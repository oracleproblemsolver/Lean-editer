package leanvm;

import java.nio.file.*;
import java.util.*;

/** Lean 실행 파일 시작 시와 같은 모듈 초기화 */
public final class Boot {
    public static int initAll(VM vm, boolean verbose) {
        Interp I = vm.I;
        List<String[]> io = new ArrayList<>();
        if (vm.pack != null) {
            for (String[] t : vm.pack.inits) { if (t[1] != null) I.initFns.put(t[0], t[1]); io.add(t); }
            return runInits(vm, io, verbose);
        }
        for (var e : vm.L.modules.entrySet()) {
            for (String ext : new String[]{"Lean.regularInitAttr", "Lean.builtinInitAttr"}) {
                Obj.Arr es = Loader.extEntries(e.getValue(), ext);
                if (es == null) continue;
                List<String[]> mine = new ArrayList<>();
                for (int i = 0; i < es.size; i++) {
                    Obj.Ctor p = (Obj.Ctor) es.get(i);
                    String decl = Dump.name(p.get(0)), fn = Dump.name(p.get(1));
                    if (fn.isEmpty()) mine.add(new String[]{decl, null, e.getKey()});
                    else { I.initFns.put(decl, fn); mine.add(new String[]{decl, fn, e.getKey()}); }
                }
                sortBySource(e.getValue(), mine);
                io.addAll(mine);
            }
        }
        return runInits(vm, io, verbose);
    }

    static int runInits(VM vm, List<String[]> io, boolean verbose) {
        Interp I = vm.I;
        int fails = 0;
        List<String[]> pending = io;
        for (int round = 0; round < 3 && !pending.isEmpty(); round++) {
            List<String[]> again = new ArrayList<>();
            for (String[] t : pending) {
                try {
                    if (t[1] == null) {
                        IR.Decl d = I.decls.get(t[0]);
                        if (d == null) continue;
                        Obj.Ctor r = (Obj.Ctor) I.call(d, new Object[]{Obj.box(0)});
                        if (r.tag != 0) throw new Interp.LeanError(I.ioErrorText(r.get(0)));
                    } else {
                        IR.Decl d = I.decls.get(t[0]);
                        if (d != null) I.constant(d);
                    }
                } catch (RuntimeException ex) {
                    again.add(t);
                    if (round == 2) { fails++; if (verbose) System.err.println("초기화 실패 [" + t[2] + "] " + t[0] + ": " + ex); }
                }
            }
            pending = again;
        }
        vm.I.prims.initializing = false;
        return fails;
    }

    /** 진짜 Lean 의 모듈 초기화 순서(= 소스 위치 순서)를 declRangeExt 로 복원 */
    static void sortBySource(Olean f, List<String[]> entries) {
        HashMap<String, long[]> pos = new HashMap<>();
        Obj.Arr rs = Loader.extEntries(f, "Lean.declRangeExt");
        if (rs != null) for (int i = 0; i < rs.size; i++) {
            Obj.Ctor p = (Obj.Ctor) rs.get(i);
            Obj.Ctor range = (Obj.Ctor) ((Obj.Ctor) p.get(1)).get(0);
            Obj.Ctor ps = (Obj.Ctor) range.get(0);
            pos.put(Dump.name(p.get(0)), new long[]{Nat.big(ps.get(0)).longValue(), Nat.big(ps.get(1)).longValue()});
        }
        HashMap<String, long[]> key = new HashMap<>();
        for (String[] t : entries) {
            String d = t[0];
            long[] r = pos.get(d);
            int sub = 0;
            if (r == null) {
                String b = d.replaceAll("^_regBuiltin\\.", "").replaceAll("_\\d+$", "");
                while (r == null) {
                    r = pos.get(b);
                    if (r != null) break;
                    String nb = b.replaceAll("\\.(declRange|docString|formatter|parenthesizer)$", "");
                    if (nb.equals(b)) break;
                    sub++;
                    b = nb;
                }
            }
            long hyg = 0;
            java.util.regex.Matcher m = java.util.regex.Pattern.compile("_hyg\\.(\\d+)").matcher(d);
            if (m.find()) hyg = Long.parseLong(m.group(1));
            key.put(d, r == null ? new long[]{-1, hyg, 0} : new long[]{r[0], r[1], sub});
        }
        entries.sort((x, y) -> {
            long[] a = key.get(x[0]), b = key.get(y[0]);
            for (int i = 0; i < 3; i++) if (a[i] != b[i]) return Long.compare(a[i], b[i]);
            return x[0].compareTo(y[0]);
        });
    }

    public static void main(String[] a) throws Exception {
        VM.runBig(() -> {
            try {
                long t0 = System.currentTimeMillis();
                VM vm = new VM(Compat.path(a[0]), "Init", "Lean");
                long t1 = System.currentTimeMillis();
                int f = initAll(vm, true);
                long t2 = System.currentTimeMillis();
                System.out.println("load " + (t1 - t0) + "ms, init " + (t2 - t1) + "ms, fails " + f);
            } catch (Exception e) { throw new RuntimeException(e); }
        });
    }
}
