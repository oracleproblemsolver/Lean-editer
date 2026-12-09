package kr.leanj.editor;

import android.app.Activity;
import android.content.Intent;
import android.net.Uri;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.webkit.JavascriptInterface;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.widget.Toast;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.zip.ZipEntry;
import java.util.zip.ZipInputStream;

import leanvm.LeanEngine;

/**
 * LeanJ 편집기 (안드로이드, 완전 오프라인).
 * 검사기는 진짜 Lean 4.15 의 엘라보레이터·택틱·커널을 JVM 위에서 그대로 실행하는 LeanVM 이다.
 * 처음 실행할 때 앱에 들어 있는 Lean 데이터(lean-data.zip)를 앱 전용 폴더에 풀어 둔다.
 */
public class MainActivity extends Activity {
    private WebView web;
    private final Handler ui = new Handler(Looper.getMainLooper());
    /** Lean 은 재귀가 깊으므로 큰 스택의 스레드 하나에서만 실행한다 */
    private final ExecutorService exec = Executors.newSingleThreadExecutor(r -> new Thread(null, r, "lean", 256L * 1024 * 1024));
    private volatile LeanEngine engine;
    private volatile String bootError;
    private ValueCallback<Uri[]> fileCallback;
    private String pendingSaveText;
    private static final int REQ_OPEN = 1, REQ_SAVE = 2;
    private static final String DATA_VERSION = "lean-4.15.0-leanvm-1";

    @Override protected void onCreate(Bundle b) {
        super.onCreate(b);
        web = new WebView(this);
        setContentView(web);
        WebSettings s = web.getSettings();
        s.setJavaScriptEnabled(true);
        s.setDomStorageEnabled(true);
        s.setAllowFileAccess(false);
        web.addJavascriptInterface(new Bridge(), "LeanJBridge");
        web.setWebChromeClient(new WebChromeClient() {
            @Override public boolean onShowFileChooser(WebView v, ValueCallback<Uri[]> cb, FileChooserParams p) {
                fileCallback = cb;
                Intent i = new Intent(Intent.ACTION_OPEN_DOCUMENT);
                i.addCategory(Intent.CATEGORY_OPENABLE);
                i.setType("*/*");
                startActivityForResult(i, REQ_OPEN);
                return true;
            }
        });
        exec.submit(this::boot);
        try (InputStream in = getAssets().open("editor.html")) {
            String html = new String(readAll(in), StandardCharsets.UTF_8)
                .replace("<head>", "<head><script>window.__NATIVE__=true;window.__ENGINE__='lean'</script>");
            web.loadDataWithBaseURL("https://leanj.local/", html, "text/html", "utf-8", null);
        } catch (Exception e) {
            web.loadData("편집기를 불러오지 못했습니다: " + e, "text/plain; charset=utf-8", "utf-8");
        }
    }

    /** 데이터 풀기 + Lean 시작 (검사 스레드에서) */
    private void boot() {
        try {
            File root = new File(getFilesDir(), "lean");
            File ver = new File(root, "VERSION");
            String have = ver.exists() ? new String(readAll(new FileInputStream(ver)), StandardCharsets.UTF_8).trim() : "";
            if (!have.equals(DATA_VERSION)) {
                toast("처음 실행: Lean 데이터를 준비합니다 (1~2분)");
                deleteTree(root);
                unzip(openDataParts(), root);
            }
            engine = new LeanEngine(root);
            toast("Lean 4.15 준비 완료 (" + engine.bootMs / 1000.0 + "초)");
        } catch (Throwable t) {
            bootError = "Lean 을 시작하지 못했습니다: " + t;
        }
    }

    private void toast(String m) { ui.post(() -> Toast.makeText(this, m, Toast.LENGTH_LONG).show()); }

    private static void unzip(InputStream in, File dest) throws IOException {
        File tmp = new File(dest.getParentFile(), dest.getName() + ".tmp");
        deleteTree(tmp);
        try (ZipInputStream z = new ZipInputStream(new BufferedInputStream(in, 1 << 16))) {
            ZipEntry e;
            byte[] buf = new byte[1 << 16];
            while ((e = z.getNextEntry()) != null) {
                File f = new File(tmp, e.getName());
                if (!f.getCanonicalPath().startsWith(tmp.getCanonicalPath())) throw new IOException("잘못된 경로: " + e.getName());
                if (e.isDirectory()) { f.mkdirs(); continue; }
                f.getParentFile().mkdirs();
                try (OutputStream o = new BufferedOutputStream(new FileOutputStream(f), 1 << 16)) {
                    int n; while ((n = z.read(buf)) > 0) o.write(buf, 0, n);
                }
            }
        }
        if (!tmp.renameTo(dest)) throw new IOException("데이터 폴더를 만들지 못했습니다");
    }
    private static void deleteTree(File f) {
        if (!f.exists()) return;
        File[] cs = f.listFiles();
        if (cs != null) for (File c : cs) deleteTree(c);
        f.delete();
    }
    static byte[] readAll(InputStream in) throws IOException {
        ByteArrayOutputStream bo = new ByteArrayOutputStream();
        byte[] b = new byte[1 << 14]; int n;
        while ((n = in.read(b)) > 0) bo.write(b, 0, n);
        in.close();
        return bo.toByteArray();
    }
    static String jstr(String s) { return leanvm.LeanEngine.jstrPublic(s); }

    private void resolve(int id, int status, String body) {
        String js = "window.__bridgeResolve(" + id + "," + status + "," + jstr(body) + ")";
        ui.post(() -> web.evaluateJavascript(js, null));
    }

    final class Bridge {
        @JavascriptInterface public void call(int id, String path, String body) {
            exec.submit(() -> {
                try {
                    switch (path) {
                        case "/api/ping": resolve(id, 204, ""); break;
                        case "/api/initial": resolve(id, 200, "{}"); break;
                        case "/api/lean/status":
                            if (engine == null) resolve(id, 200, "{\"installed\":false,\"error\":" + jstr(bootError == null ? "Lean 을 준비하는 중입니다" : bootError) + "}");
                            else resolve(id, 200, "{\"installed\":true,\"engine\":\"lean\",\"version\":\"4.15.0 (기기 안, 오프라인)\",\"mathlib\":false,\"project\":\"\"}");
                            break;
                        case "/api/check":
                            if (engine == null) { resolve(id, 200, "{\"error\":" + jstr(bootError == null ? "Lean 을 준비하는 중입니다" : bootError) + "}"); break; }
                            resolve(id, 200, engine.checkForEditor(body));
                            break;
                        case "/api/goal": {
                            Matcher ml = Pattern.compile("\"line\"\\s*:\\s*(\\d+)").matcher(body), mc = Pattern.compile("\"col\"\\s*:\\s*(\\d+)").matcher(body);
                            if (engine == null || !ml.find() || !mc.find()) { resolve(id, 200, "{}"); break; }
                            resolve(id, 200, engine.goalsAt(Integer.parseInt(ml.group(1)), Integer.parseInt(mc.group(1))));
                            break;
                        }
                        default: resolve(id, 404, "앱에서는 지원하지 않는 기능입니다");
                    }
                } catch (Throwable t) {
                    resolve(id, 500, String.valueOf(t));
                }
            });
        }

        /** 저장: 시스템 파일 선택기로 위치를 고름 */
        @JavascriptInterface public void save(String name, String text) {
            pendingSaveText = text;
            ui.post(() -> {
                Intent i = new Intent(Intent.ACTION_CREATE_DOCUMENT);
                i.addCategory(Intent.CATEGORY_OPENABLE);
                i.setType("text/plain");
                i.putExtra(Intent.EXTRA_TITLE, name);
                startActivityForResult(i, REQ_SAVE);
            });
        }
    }

    @Override protected void onActivityResult(int req, int res, Intent data) {
        super.onActivityResult(req, res, data);
        if (req == REQ_OPEN && fileCallback != null) {
            fileCallback.onReceiveValue(res == RESULT_OK && data != null && data.getData() != null ? new Uri[]{data.getData()} : null);
            fileCallback = null;
        } else if (req == REQ_SAVE && res == RESULT_OK && data != null && data.getData() != null && pendingSaveText != null) {
            try (OutputStream o = getContentResolver().openOutputStream(data.getData(), "wt")) {
                o.write(pendingSaveText.getBytes(StandardCharsets.UTF_8));
                Toast.makeText(this, "저장했습니다", Toast.LENGTH_SHORT).show();
            } catch (Exception e) {
                Toast.makeText(this, "저장 실패: " + e.getMessage(), Toast.LENGTH_LONG).show();
            }
            pendingSaveText = null;
        }
    }

    @Override public void onBackPressed() {
        if (web.canGoBack()) web.goBack(); else super.onBackPressed();
    }

    /** lean-data.zip 은 25MB 보다 작게 lean-data.zip.001, .002 ... 로 나뉘어 있다. 차례로 이어 붙여 읽는다. */
    private InputStream openDataParts() throws java.io.IOException {
        java.util.Vector<InputStream> parts = new java.util.Vector<>();
        String[] names = getAssets().list("");
        java.util.List<String> list = new java.util.ArrayList<>();
        if (names != null) for (String n : names) if (n.startsWith("lean-data.zip.")) list.add(n);
        java.util.Collections.sort(list);
        if (list.isEmpty()) return getAssets().open("lean-data.zip");
        for (String n : list) parts.add(getAssets().open(n));
        return new java.io.SequenceInputStream(parts.elements());
    }
}
