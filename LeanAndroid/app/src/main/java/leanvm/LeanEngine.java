package leanvm;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;

/**
 * 앱이 쓰는 진입점. 진짜 Lean 4.15 프런트엔드를 JVM 위에서 실행한다.
 * 필요한 파일 (오프라인):
 *   <root>/lean-ir.bin          Lean 엔진 코드 묶음
 *   <root>/lib/lean/Init/...    Init 라이브러리 (.olean)
 */
public final class LeanEngine {
    private final VM vm;
    private final Interp I;
    public final long bootMs;
    public final Session session;

    public LeanEngine(File root) throws IOException {
        long t0 = System.currentTimeMillis();
        Pack pack = new Pack(new File(root, "lean-ir.bin").toPath());
        vm = new VM(pack, new File(root, "lib/lean").toPath());
        I = vm.I;
        I.prims.appPath = new File(root, "bin/lean").getAbsolutePath();
        int fails = Boot.initAll(vm, false);
        if (fails > 0) System.err.println("[leanvm] 초기화 실패 " + fails + "개");
        Obj.Ctor r = (Obj.Ctor) I.call("Lean.initSearchPath", Obj.Str.of(root.getAbsolutePath()), Obj.box(0), Obj.box(0));
        if (r.tag != 0) throw new IOException("검색 경로 설정 실패: " + I.ioErrorText(r.get(0)));
        session = new Session(I);
        bootMs = System.currentTimeMillis() - t0;
    }

    /** 편집기용: {"diagnostics":[{severity,line,col,endLine,endCol,message}],"ms","done"} */
    public String checkForEditor(String src) { return session.check(src, "proof.lean"); }
    /** 편집기용: 커서(줄, UTF-16 열)의 목표 */
    public String goalsAt(int line, int col) { return session.goals(line, col); }

    /** 결과: JSON {"ok":bool,"ms":n,"messages":[Lean --json 형식...]} */
    public synchronized String check(String src, String fileName, long timeoutMs) {
        ByteArrayOutputStream bo = new ByteArrayOutputStream();
        PrintStream ps = new PrintStream(bo, true);
        PrintStream oldOut = I.prims.out;
        I.prims.out = ps;
        long t0 = System.currentTimeMillis();
        String error = null;
        boolean ok = false;
        try {
            Kernel.TypeCheckerDeadline.T.get()[0] = timeoutMs > 0 ? t0 + timeoutMs : 0;
            Object opts = I.call("Lean.Options.empty");
            Object mainMod = I.call("String.toName", Obj.Str.of("Main"));
            Obj.Ctor r = (Obj.Ctor) I.call("Lean.Elab.runFrontend", Obj.Str.of(src), opts, Obj.Str.of(fileName), mainMod, 1024L, Obj.box(0), 1L, Obj.box(0));
            if (r.tag != 0) error = I.ioErrorText(r.get(0));
            else ok = (Long) Interp.unbox(IR.U8, ((Obj.Ctor) r.get(0)).get(1)) != 0;
        } catch (Throwable e) {
            error = "엔진 내부 오류: " + e;
            Interp.csp = 0; I.prims.resetStreams.run(); Interp.deadline = 0;
        } finally {
            I.prims.out = oldOut;
        }
        ps.flush();
        String out = new String(bo.toByteArray(), StandardCharsets.UTF_8);
        StringBuilder sb = new StringBuilder("{\"ok\":").append(ok && error == null).append(",\"ms\":").append(System.currentTimeMillis() - t0);
        if (error != null) sb.append(",\"error\":").append(jstr(error));
        sb.append(",\"messages\":[");
        boolean first = true;
        for (String line : out.split("\n")) {
            line = line.trim();
            if (!line.startsWith("{")) continue;
            if (!first) sb.append(',');
            first = false;
            sb.append(line);
        }
        sb.append("]}");
        return sb.toString();
    }

    public static String jstrPublic(String s) { return jstr(s); }
    static String jstr(String s) {
        StringBuilder sb = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            switch (c) {
                case '"': sb.append("\\\""); break;
                case '\\': sb.append("\\\\"); break;
                case '\n': sb.append("\\n"); break;
                case '\r': break;
                case '\t': sb.append("\\t"); break;
                default: if (c < 0x20) sb.append(String.format("\\u%04x", (int) c)); else sb.append(c);
            }
        }
        return sb.append('"').toString();
    }

    public static void main(String[] a) throws Exception {
        VM.runBig(() -> {
            try {
                LeanEngine e = new LeanEngine(new File(a[0]));
                System.err.println("[leanvm] 부팅 " + e.bootMs + "ms");
                for (int i = 1; i < a.length; i++) {
                    if (Interp.PROF != null && i == a.length - 1) Interp.PROF.clear();
                    if (a[i].startsWith("goal:")) { String[] lc = a[i].substring(5).split(","); System.out.println(e.goalsAt(Integer.parseInt(lc[0]), Integer.parseInt(lc[1]))); continue; }
                    String src = Compat.readString(Compat.path(a[i]));
                    System.out.println(System.getenv("OLDCHECK") != null ? e.check(src, Compat.path(a[i]).getFileName().toString(), 60000) : e.checkForEditor(src));
                }
                if (Interp.PROF != null) Interp.PROF.entrySet().stream().sorted((p, q) -> Long.compare(q.getValue()[0], p.getValue()[0])).limit(40).forEach(en -> System.err.println(en.getValue()[0] + " " + en.getKey()));
                java.lang.Runtime rt = java.lang.Runtime.getRuntime(); System.gc();
                System.err.println("[leanvm] 힙 " + ((rt.totalMemory() - rt.freeMemory()) >> 20) + "MB");
            } catch (Exception ex) { throw new RuntimeException(ex); }
        });
    }
}
