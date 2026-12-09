package leanvm;

import java.nio.charset.StandardCharsets;
import java.util.*;

/**
 * 편집기용 세션: 진짜 Lean 4.15 의 parseHeader → processHeader → processCommands 를 그대로 실행한다.
 *  - import 부분이 같으면 이전에 읽은 환경을 다시 쓴다 (폰에서 매번 Init 을 다시 읽지 않도록).
 *  - 정보 트리(InfoTree)를 보관해서 커서 위치의 증명 목표를 Lean 서버와 같은 방식으로 계산한다.
 */
public final class Session {
    final Interp I;
    String cachedHeader;
    Object cachedEnv, cachedHeaderMsgs;
    // 마지막 검사 결과
    String lastSrc;
    Object lastFileMap; List<Object> lastTrees;

    Session(Interp I) { this.I = I; }

    // ---- 증분 검사: 바뀌지 않은 앞부분 명령은 다시 돌리지 않는다 ----
    static final class Snap { int end; Object ps, cs; List<Object> msgs, trees; Snap(int e, Object p, Object c, List<Object> m, List<Object> t) { end = e; ps = p; cs = c; msgs = m; trees = t; } }
    final ArrayList<Snap> snaps = new ArrayList<>();
    byte[] snapSrc;
    static final boolean DBG = System.getenv("LEANVM_INCRDBG") != null;
    static final boolean NO_INCR = System.getenv("LEANVM_NOINCR") != null;
    public int lastReused; // 디버그: 다시 쓴 명령 묶음 수

    static final Set<String> CMD = new HashSet<>(Arrays.asList(
        "def", "theorem", "lemma", "abbrev", "instance", "example", "structure", "class", "inductive", "axiom", "opaque",
        "namespace", "section", "end", "open", "variable", "universe", "set_option", "#eval", "#check", "#print", "#reduce",
        "#synth", "#guard", "#check_failure", "attribute", "export", "mutual", "private", "protected", "noncomputable", "partial", "unsafe",
        "macro", "macro_rules", "syntax", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "elab", "elab_rules",
        "declare_syntax_cat", "local", "scoped", "@[", "/--", "/-!"));

    /** 명령이 시작되는 줄의 바이트 위치들 (머리 뒤, 확실한 곳만) */
    static ArrayList<Integer> splitPoints(byte[] b, int from) {
        ArrayList<Integer> r = new ArrayList<>();
        int i = 0, n = b.length, nest = 0, mutual = 0;
        boolean inStr = false;
        boolean prevBlocks = true; // 바로 앞 줄 때문에 여기서 끊으면 안 되는가
        boolean docActive = false;
        while (i < n) {
            int ls = i, le = i;
            while (le < n && b[le] != '\n') le++;
            boolean startsInCode = nest == 0 && !inStr;
            String word = null;
            if (startsInCode && ls < le && b[ls] != ' ' && b[ls] != '\t' && b[ls] != '\r') {
                int w = ls;
                if (b[ls] == '@' && ls + 1 < le && b[ls + 1] == '[') word = "@[";
                else if (le - ls >= 3 && b[ls] == '/' && b[ls + 1] == '-' && (b[ls + 2] == '-' || b[ls + 2] == '!')) word = new String(b, ls, 3, StandardCharsets.UTF_8);
                else { while (w < le && b[w] != ' ' && b[w] != '\t' && b[w] != '\r' && b[w] != '(') w++; word = new String(b, ls, w - ls, StandardCharsets.UTF_8); }
            }
            boolean blank = startsInCode && isBlank(b, ls, le);
            if (word != null && CMD.contains(word)) {
                if (ls >= from && mutual == 0 && !prevBlocks) r.add(ls);
                if (word.equals("mutual")) mutual++;
                else if (word.equals("end") && mutual > 0) mutual--;
            }
            // 줄 훑기: 주석/문자열 상태
            boolean docTouched = docActive;
            int j = ls;
            while (j < le) {
                byte c = b[j];
                if (inStr) { if (c == '\\') j++; else if (c == '"') inStr = false; j++; continue; }
                if (nest > 0) {
                    if (c == '-' && j + 1 < le && b[j + 1] == '/') { nest--; j += 2; continue; }
                    if (c == '/' && j + 1 < le && b[j + 1] == '-') { nest++; j += 2; continue; }
                    j++; continue;
                }
                if (c == '-' && j + 1 < le && b[j + 1] == '-') break;
                if (c == '/' && j + 1 < le && b[j + 1] == '-') {
                    if (j + 2 < le && b[j + 2] == '-') { docActive = true; docTouched = true; }
                    nest++; j += 2; continue;
                }
                if (c == '"') { inStr = true; j++; continue; }
                if (c == '\'' && j + 2 < le && b[j + 2] == '\'') { j += 3; continue; } // 'c' 문자
                j++;
            }
            if (nest == 0) docActive = false;
            if (!blank) {
                String t = new String(b, ls, le - ls, StandardCharsets.UTF_8).trim();
                boolean modOnly = word != null && t.equals(word) && (word.equals("private") || word.equals("protected") || word.equals("noncomputable") || word.equals("partial") || word.equals("unsafe"));
                prevBlocks = nest > 0 || inStr || docTouched || "@[".equals(word) || t.endsWith(" in") || t.equals("in") || modOnly || ls < from;
            }
            i = le + 1;
        }
        return r;
    }
    Object cachedEnvUsed;

    /** 명령들을 묶음 단위로 실행하고, 묶음마다 상태를 저장해 둔다. 앞부분이 같으면 저장된 상태에서 이어서 한다. */
    List<Object> outMsgs, outTrees;
    List<Object> msgsOf(Object cs) { Object m = field(cs, "Lean.Elab.Command.State.messages"); List<Object> l = list(call("Lean.MessageLog.toList", m)); for (Object o : l) Interp.inc(o); return l; }
    List<Object> treesOf(Object cs) {
        Object t = field(field(cs, "Lean.Elab.Command.State.infoState"), "Lean.Elab.InfoState.trees");
        List<Object> l = list(I.apply(call("Lean.PersistentArray.toList", Obj.box(0)), inc(t)));
        for (Object o : l) Interp.inc(o);
        return l;
    }
    static List<Object> cat(List<Object> a, List<Object> b) { ArrayList<Object> r = new ArrayList<>(a); r.addAll(b); return r; }

    void runCommands(String src, byte[] sb, int hb, Object inputCtx, Object parserState, Object env, Object msgs, Object opts, boolean freshEnv) {
        if (NO_INCR) {
            Object cmdState = call("Lean.Elab.Command.mkState", env, msgs, opts);
            Object fstate = io("Lean.Elab.IO.processCommands", inputCtx, parserState, cmdState);
            Object cs = field(fstate, "Lean.Elab.Frontend.State.commandState");
            outMsgs = msgsOf(cs); outTrees = treesOf(cs);
            return;
        }
        ArrayList<Integer> pts = splitPoints(sb, hb);
        // 다시 쓸 수 있는 저장 상태 고르기
        int keep = 0;
        if (!freshEnv && snapSrc != null && !snaps.isEmpty()) {
            int common = 0, m = Math.min(snapSrc.length, sb.length);
            while (common < m && snapSrc[common] == sb[common]) common++;
            HashSet<Integer> ptSet = new HashSet<>(pts);
            for (int k = 0; k < snaps.size(); k++) {
                Snap sn = snaps.get(k);
                if (sn.end <= common && ptSet.contains(sn.end)) keep = k + 1; else break;
            }
        }
        // 머리 메시지가 바뀌었을 수 있으므로 저장 상태는 머리 메시지가 같은 경우에만 쓴다 (환경이 같으면 같음)
        while (snaps.size() > keep) snaps.remove(snaps.size() - 1);
        lastReused = keep;
        Object ps, cs;
        int start;
        List<Object> accM, accT;
        if (keep > 0) { Snap sn = snaps.get(keep - 1); ps = sn.ps; cs = sn.cs; start = sn.end; accM = sn.msgs; accT = sn.trees; }
        else { ps = parserState; cs = call("Lean.Elab.Command.mkState", env, msgs, opts); Interp.inc(cs); start = -1; accM = new ArrayList<>(); accT = new ArrayList<>(); }
        ArrayList<Integer> ends = new ArrayList<>();
        for (int p : pts) if (p > start && p > hb) ends.add(p);
        ends.add(sb.length);
        for (int ei = 0; ei < ends.size(); ei++) {
            int end = ends.get(ei);
            boolean last = ei == ends.size() - 1;
            Object ctx = last ? inputCtx : call("Lean.Parser.mkInputContext", Obj.Str.of(new String(sb, 0, end, StandardCharsets.UTF_8)), Obj.Str.of(fileNameOf(inputCtx)), 1L);
            Object fstate = io("Lean.Elab.IO.processCommands", ctx, ps, cs);
            Object ncs = ((Obj.Ctor) fstate).get(0), nps = ((Obj.Ctor) fstate).get(1);
            List<Object> nm = msgsOf(ncs);
            if (!last && endsAtEof(nm)) {
                // 이 자리에서 끊으면 안 되는 경우: 이 묶음 시작부터 끝까지 한 번에 다시
                Object c2 = ((Obj.Ctor) io("Lean.Elab.IO.processCommands", inputCtx, ps, cs)).get(0);
                outMsgs = cat(accM, msgsOf(c2)); outTrees = cat(accT, treesOf(c2));
                while (snaps.size() > 0 && snaps.get(snaps.size() - 1).end > start) snaps.remove(snaps.size() - 1);
                snapSrc = sb;
                return;
            }
            accM = cat(accM, nm); accT = cat(accT, treesOf(ncs));
            if (DBG) System.err.println("[incr] chunk ->" + end + " msgs=" + list(call("Lean.MessageLog.toList", field(ncs, "Lean.Elab.Command.State.messages"))).size() + " pos=" + Prims.idx(field(nps, "Lean.Parser.ModuleParserState.pos")) + " trees=" + ((Obj.Ctor) field(field(ncs, "Lean.Elab.Command.State.infoState"), "Lean.Elab.InfoState.trees")).get(2));
            Interp.inc(ncs, 2); Interp.inc(nps, 2);
            cs = ncs; ps = nps;
            if (!last) snaps.add(new Snap(end, nps, ncs, accM, accT));
        }
        snapSrc = sb;
        outMsgs = accM; outTrees = accT;
    }

    String fileNameOf(Object inputCtx) { return String.valueOf(((Obj.Ctor) inputCtx).get(1)); }

    /** 이번 묶음에서 새로 생긴 메시지 중 '입력의 끝' 오류가 있는가 */
    boolean endsAtEof(List<Object> nl) {
        for (int i = 0; i < nl.size(); i++) {
            String js = call("Lean.Json.compress", io("Lean.Message.toJson", nl.get(i))).toString();
            if (js.contains("end of input")) return true;
        }
        return false;
    }

    static boolean isBlank(byte[] b, int s, int e) { for (int i = s; i < e; i++) if (b[i] != ' ' && b[i] != '\t' && b[i] != '\r') return false; return true; }

    Object call(String fn, Object... a) { for (Object o : a) Interp.inc(o); return I.call(fn, a); }
    Object io(String fn, Object... a) {
        Object[] b = Arrays.copyOf(a, a.length + 1); b[a.length] = Obj.box(0);
        for (Object o : a) Interp.inc(o);
        Obj.Ctor r = (Obj.Ctor) I.call(fn, b);
        if (r.tag != 0) throw new RuntimeException(I.ioErrorText(r.get(0)));
        return r.get(0);
    }
    /** 구조체 필드 번호 (Lean 4.15 소스의 필드 순서; 스칼라 필드는 제외) */
    static final Map<String, Integer> FIELD = new HashMap<>();
    static {
        FIELD.put("Lean.Parser.ModuleParserState.pos", 0);
        FIELD.put("Lean.Elab.Frontend.State.commandState", 0);
        FIELD.put("Lean.Elab.Command.State.messages", 1);
        FIELD.put("Lean.Elab.Command.State.infoState", 6);
        FIELD.put("Lean.Elab.InfoState.trees", 1);
        FIELD.put("Lean.Parser.InputContext.fileMap", 2);
        FIELD.put("Lean.Elab.TacticInfo.mctxBefore", 1);
        FIELD.put("Lean.Elab.TacticInfo.goalsBefore", 2);
        FIELD.put("Lean.Elab.TacticInfo.mctxAfter", 3);
        FIELD.put("Lean.Elab.TacticInfo.goalsAfter", 4);
        FIELD.put("Lean.Elab.ContextInfo.toCommandContextInfo", 0);
        FIELD.put("Lean.Elab.CommandContextInfo.mctx", 2);
    }
    Object field(Object obj, String f) { return ((Obj.Ctor) obj).get(FIELD.get(f)); }

    static List<Object> list(Object l) { ArrayList<Object> r = new ArrayList<>(); while (l instanceof Obj.Ctor c) { r.add(c.get(0)); l = c.get(1); } return r; }

    public synchronized String check(String src, String fileName) {
        long t0 = System.currentTimeMillis();
        StringBuilder out = new StringBuilder();
        try {
            Object opts = I.call("Lean.Options.empty");
            Object inputCtx = call("Lean.Parser.mkInputContext", Obj.Str.of(src), Obj.Str.of(fileName), 1L);
            Obj.Ctor ph = (Obj.Ctor) io("Lean.Parser.parseHeader", inputCtx);
            Object header = ph.get(0);
            Obj.Ctor rest = (Obj.Ctor) ph.get(1);
            Object parserState = rest.get(0), msgs = rest.get(1);
            // import 부분(머리) 텍스트
            Object pos = field(parserState, "Lean.Parser.ModuleParserState.pos");
            int hb = Prims.idx(pos);
            byte[] sb = src.getBytes(StandardCharsets.UTF_8);
            String headText = new String(sb, 0, Math.min(hb, sb.length), StandardCharsets.UTF_8).replaceAll("(?s)/-.*?-/|--[^\n]*", "").trim();
            Object env, msgs2;
            if (headText.equals(cachedHeader) && cachedEnv != null) {
                env = cachedEnv;
                msgs2 = msgs;
            } else {
                Obj.Ctor hr = (Obj.Ctor) io("Lean.Elab.processHeader", header, opts, msgs, inputCtx, 1024L, 0L);
                env = hr.get(0); msgs2 = hr.get(1);
                // 머리에 오류가 없을 때만 저장
                if (!((Long) Interp.unbox(IR.U8, call("Lean.MessageLog.hasErrors", msgs2)) != 0)) {
                    Interp.inc(env, 2);
                    cachedHeader = headText; cachedEnv = env;
                }
            }
            boolean freshEnv = env != cachedEnvUsed;
            cachedEnvUsed = env;
            runCommands(src, sb, hb, inputCtx, parserState, env, msgs2, opts, freshEnv);
            List<Object> trees = outTrees;
            Object fmap = field(inputCtx, "Lean.Parser.InputContext.fileMap");
            Interp.inc(fmap, 2);
            lastSrc = src; lastTrees = trees; lastFileMap = fmap;
            // 메시지 → 편집기 JSON
            out.append("{\"done\":true,\"mode\":\"Lean 4.15 (기기 안)\",\"diagnostics\":[");
            boolean first = true;
            for (Object m : outMsgs) {
                Object j = io("Lean.Message.toJson", m);
                String js = call("Lean.Json.compress", j).toString();
                Map<String, Object> o = MiniJson.obj(js);
                String sev = String.valueOf(o.get("severity"));
                int sv = sev.equals("error") ? 1 : sev.equals("warning") ? 2 : 3;
                Map<String, Object> p = MiniJson.asObj(o.get("pos")), ep = MiniJson.asObj(o.get("endPos"));
                int line = MiniJson.num(p, "line") - 1, col = utf16Col(src, line, MiniJson.num(p, "column"));
                int eline = ep != null ? MiniJson.num(ep, "line") - 1 : line, ecol = ep != null ? utf16Col(src, eline, MiniJson.num(ep, "column")) : col;
                if (!first) out.append(',');
                first = false;
                out.append("{\"severity\":").append(sv).append(",\"line\":").append(line).append(",\"col\":").append(col)
                   .append(",\"endLine\":").append(eline).append(",\"endCol\":").append(ecol)
                   .append(",\"message\":").append(LeanEngine.jstr(String.valueOf(o.get("data")))).append('}');
            }
            out.append("],\"ms\":").append(System.currentTimeMillis() - t0).append('}');
            return out.toString();
        } catch (Throwable e) {
            Interp.csp = 0; I.prims.resetStreams.run(); Interp.deadline = 0;
            return "{\"error\":" + LeanEngine.jstr("엔진 오류: " + e) + ",\"ms\":" + (System.currentTimeMillis() - t0) + "}";
        }
    }

    /** Lean 의 column(코드포인트) → 편집기의 UTF-16 열 */
    static int utf16Col(String src, int line, int cpCol) {
        int start = 0;
        for (int i = 0; i < line; i++) { int nl = src.indexOf('\n', start); if (nl < 0) return cpCol; start = nl + 1; }
        int i = start, cps = 0;
        while (i < src.length() && cps < cpCol && src.charAt(i) != '\n') { i += Character.charCount(src.codePointAt(i)); cps++; }
        return i - start;
    }

    /** 커서 위치(줄, UTF-16 열)의 증명 목표 → {"goals":[...]} */
    public synchronized String goals(int line, int col) {
        if (lastSrc == null) return "{}";
        try {
            // 바이트 위치
            int start = 0;
            for (int i = 0; i < line; i++) { int nl = lastSrc.indexOf('\n', start); if (nl < 0) break; start = nl + 1; }
            int off = Math.min(lastSrc.length(), start + col);
            int bytePos = lastSrc.substring(0, off).getBytes(StandardCharsets.UTF_8).length;
            List<String> goals = new ArrayList<>();
            boolean any = false;
            for (Object t : lastTrees) {
                for (Object r : list(call("Lean.Elab.InfoTree.goalsAt?", lastFileMap, t, Obj.box(bytePos)))) {
                    any = true;
                    Obj.Ctor gr = (Obj.Ctor) r;
                    Object ci = gr.get(0), ti = gr.get(1);
                    boolean useAfter = gr.sc != null && gr.sc[0] != 0;
                    Object mctx = field(ti, useAfter ? "Lean.Elab.TacticInfo.mctxAfter" : "Lean.Elab.TacticInfo.mctxBefore");
                    Object gs = field(ti, useAfter ? "Lean.Elab.TacticInfo.goalsAfter" : "Lean.Elab.TacticInfo.goalsBefore");
                    Object ci2 = withMctx(ci, mctx);
                    for (Object g : list(gs)) goals.add(ppGoal(ci2, g));
                }
                if (any) break;
            }
            if (!any) return "{}";
            StringBuilder sb = new StringBuilder("{\"goals\":[");
            for (int i = 0; i < goals.size(); i++) { if (i > 0) sb.append(','); sb.append(LeanEngine.jstr(goals.get(i))); }
            return sb.append("]}").toString();
        } catch (Throwable e) {
            Interp.csp = 0;
            return "{\"error\":" + LeanEngine.jstr("목표를 계산하지 못했습니다: " + e) + "}";
        }
    }
    static Object inc(Object o) { Interp.inc(o); return o; }

    static Object withIdx(Object obj, int k, Object v) {
        Obj.Ctor c = (Obj.Ctor) obj;
        Object[] objs = new Object[c.numObjs()];
        for (int i = 0; i < objs.length; i++) { objs[i] = c.get(i); Interp.inc(objs[i]); }
        objs[k] = v; Interp.inc(v);
        return new Obj.Ctor(c.tag, objs, c.sc == null ? null : c.sc.clone());
    }
    /** ContextInfo 의 mctx 바꾸기 (mctx 는 toCommandContextInfo 안에 있음) */
    Object withMctx(Object ci, Object mctx) {
        Object cci = field(ci, "Lean.Elab.ContextInfo.toCommandContextInfo");
        return withIdx(ci, 0, withIdx(cci, FIELD.get("Lean.Elab.CommandContextInfo.mctx"), mctx));
    }

    String ppGoal(Object ci, Object mvarId) {
        IR.Decl pp = I.decl("Lean.Meta.ppGoal");
        Object act = new Obj.Closure(pp, pp.params.length, new Object[]{inc(mvarId)});
        Object run = call("Lean.Elab.ContextInfo.runMetaM", Obj.box(0));
        Object lctx = I.call("Lean.LocalContext.empty");
        Obj.Ctor r = (Obj.Ctor) I.apply(run, inc(ci), inc(lctx), act, Obj.box(0));
        if (r.tag != 0) return "(목표 표시 실패: " + I.ioErrorText(r.get(0)) + ")";
        Object fmt = r.get(0);
        return call("Std.Format.pretty", fmt, Obj.box(120), Obj.box(0), Obj.box(0)).toString();
    }
}
