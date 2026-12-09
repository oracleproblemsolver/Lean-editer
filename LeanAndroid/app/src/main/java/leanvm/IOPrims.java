package leanvm;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.nio.file.attribute.*;
import java.util.*;
import static leanvm.Prims.*;

/** IO 기본 함수: 파일, 표준 입출력, 시간, 환경 */
final class IOPrims {
    /** 열린 파일 핸들 */
    static final class Handle {
        RandomAccessFile raf; InputStream in; OutputStream out; boolean eof;
        PushbackInputStream pin() { if (!(in instanceof PushbackInputStream)) in = new PushbackInputStream(in, 1); return (PushbackInputStream) in; }
    }

    static void install(Prims P) {
        moduleData(P);
        Obj.External stdout = new Obj.External(hOut(P, true)), stderr = new Obj.External(hOut(P, false));
        Handle hi = new Handle(); hi.in = P.in;
        Obj.External stdin = new Obj.External(hi);
        Interp.markPersistent(stdout); Interp.markPersistent(stderr); Interp.markPersistent(stdin);
        // C 런타임과 같이 핸들을 Lean 의 IO.FS.Stream.ofHandle 로 감싼 스트림을 쓴다 (처음 요청 시)
        Obj.Ref[] cur = {new Obj.Ref(null), new Obj.Ref(null), new Obj.Ref(null)};
        Object[] handles = {stdout, stderr, stdin};
        java.util.function.IntFunction<Object> stream = i -> {
            if (cur[i].value == null) {
                Object st = P.I.call(P.I.exportImpl.get("lean_stream_of_handle"), handles[i]);
                Interp.markPersistent(st);
                cur[i].value = st;
            }
            return cur[i].value;
        };
        P.resetStreams = () -> { cur[0].value = null; cur[1].value = null; cur[2].value = null; };
        P.def("lean_get_stdout", a -> ok(inc(stream.apply(0))));
        P.def("lean_get_stderr", a -> ok(inc(stream.apply(1))));
        P.def("lean_get_stdin", a -> ok(inc(stream.apply(2))));
        P.def("lean_get_set_stdout", a -> { Object o = stream.apply(0); cur[0].value = a[0]; return ok(o); });
        P.def("lean_get_set_stderr", a -> { Object o = stream.apply(1); cur[1].value = a[0]; return ok(o); });
        P.def("lean_get_set_stdin", a -> { Object o = stream.apply(2); cur[2].value = a[0]; return ok(o); });
        P.def("lean_io_prim_handle_put_str", a -> {
            Handle h = (Handle) ((Obj.External) a[0]).value; Obj.Str s = str(a[1]);
            try { h.out.write(s.bytes, 0, s.size); return ok(UNIT); } catch (IOException e) { return P.ioErr(e.toString()); }
        });
        P.def("lean_io_prim_handle_write", a -> {
            Handle h = (Handle) ((Obj.External) a[0]).value; Obj.SArr s = (Obj.SArr) a[1];
            try { h.out.write(s.data, 0, s.size); return ok(UNIT); } catch (IOException e) { return P.ioErr(e.toString()); }
        });
        P.def("lean_io_prim_handle_flush", a -> { Handle h = (Handle) ((Obj.External) a[0]).value; try { if (h.out != null) h.out.flush(); } catch (IOException e) { } return ok(UNIT); });
        P.def("lean_io_prim_handle_is_tty", a -> ok(0L));
        P.def("lean_io_prim_handle_lock", a -> ok(UNIT));
        P.def("lean_io_prim_handle_try_lock", a -> ok(1L));
        P.def("lean_io_prim_handle_unlock", a -> ok(UNIT));
        P.def("lean_io_prim_handle_rewind", a -> { Handle h = (Handle) ((Obj.External) a[0]).value; try { if (h.raf != null) h.raf.seek(0); } catch (IOException e) { return P.ioErr(e.toString()); } return ok(UNIT); });
        P.def("lean_io_prim_handle_truncate", a -> { Handle h = (Handle) ((Obj.External) a[0]).value; try { if (h.raf != null) h.raf.setLength(h.raf.getFilePointer()); } catch (IOException e) { return P.ioErr(e.toString()); } return ok(UNIT); });
        P.def("lean_io_prim_handle_mk", a -> { // (fn, mode)
            String fn = a[0].toString(); int mode = (int) (long) (Long) a[1]; // 0 read 1 write 2 writeNew 3 readWrite 4 append
            try {
                Handle h = new Handle();
                File f = new File(fn);
                switch (mode) {
                    case 0 -> { if (!f.exists()) return fileErr(P, fn, "no such file or directory (error code: 2)"); h.raf = new RandomAccessFile(f, "r"); h.in = new BufferedInputStream(new FileInputStream(h.raf.getFD())); }
                    case 1 -> { h.out = new BufferedOutputStream(new FileOutputStream(f)); }
                    case 2 -> { if (f.exists()) return fileErr(P, fn, "already exists (error code: 17)"); h.out = new BufferedOutputStream(new FileOutputStream(f)); }
                    case 3 -> { h.raf = new RandomAccessFile(f, "rw"); h.in = new FileInputStream(h.raf.getFD()); h.out = new FileOutputStream(h.raf.getFD()); }
                    default -> { h.out = new BufferedOutputStream(new FileOutputStream(f, true)); }
                }
                return ok(new Obj.External(h));
            } catch (IOException e) { return fileErr(P, fn, e.getMessage()); }
        });
        P.def("lean_io_prim_handle_read", a -> {
            Handle h = (Handle) ((Obj.External) a[0]).value; int n = (int) Math.min((Long) a[1], 1 << 24);
            try { byte[] b = new byte[n]; int r = Compat.readN(h.in, b, 0, n); return ok(new Obj.SArr(b, r, 1)); } catch (IOException e) { return P.ioErr(e.toString()); }
        });
        P.def("lean_io_prim_handle_get_line", a -> {
            Handle h = (Handle) ((Obj.External) a[0]).value;
            try {
                ByteArrayOutputStream bo = new ByteArrayOutputStream(); int c;
                while ((c = h.in.read()) >= 0) { bo.write(c); if (c == '\n') break; }
                byte[] b = bo.toByteArray(); return ok(RT.mkStr(b, 0, b.length));
            } catch (IOException e) { return P.ioErr(e.toString()); }
        });
        P.def("lean_io_mono_ms_now", a -> ok(Nat.of(System.nanoTime() / 1000000)));
        P.def("lean_io_mono_nanos_now", a -> ok(Nat.of(System.nanoTime())));
        P.def("lean_io_get_num_heartbeats", a -> ok(Nat.of(Interp.heartbeats)));
        P.def("lean_io_add_heartbeats", a -> { Interp.heartbeats += Prims.natToU64(a[0]); return ok(UNIT); });
        P.def("lean_io_getenv", a -> { String v = System.getenv(a[0].toString()); return ok(v == null ? Obj.box(0) : new Obj.Ctor(1, new Object[]{Obj.Str.of(v)}, null)); });
        P.def("lean_io_app_path", a -> ok(Obj.Str.of(P.appPath)));
        P.def("lean_io_current_dir", a -> ok(Obj.Str.of(System.getProperty("user.dir"))));
        P.def("lean_io_process_get_current_dir", a -> ok(Obj.Str.of(System.getProperty("user.dir"))));
        P.def("lean_io_process_get_pid", a -> ok(Obj.box(1)));
        P.def("lean_io_get_tid", a -> ok(Obj.box(Thread.currentThread().getId())));
        P.def("lean_io_initializing", a -> ok(bool(P.initializing)));
        P.def("lean_io_check_canceled", a -> ok(0L));
        P.def("lean_io_cancel", a -> ok(UNIT));
        P.def("lean_io_get_task_state", a -> ok(Obj.box(2)));
        P.def("lean_io_wait", a -> { Object v = ((Obj.Task) a[0]).value; Interp.inc(v); return ok(v); });
        P.def("lean_io_wait_any", a -> { Object l = a[0]; Object v = ((Obj.Task) ((Obj.Ctor) l).get(0)).value; Interp.inc(v); return ok(v); });
        // BaseIO.asTask / mapTask / bindTask: BaseIO 는 실패하지 않으므로 값 그대로
        P.def("lean_io_as_task", a -> { Obj.Ctor r = (Obj.Ctor) P.I.apply(a[0], UNIT); return ok(new Obj.Task(r.get(0))); });
        P.def("lean_io_map_task", a -> { Object v = ((Obj.Task) a[1]).value; Interp.inc(v); Obj.Ctor r = (Obj.Ctor) P.I.apply(a[0], v, UNIT); return ok(new Obj.Task(r.get(0))); });
        P.def("lean_io_bind_task", a -> { Object v = ((Obj.Task) a[0]).value; Interp.inc(v); return P.I.apply(a[1], v, UNIT); });
        P.def("lean_io_promise_new", a -> ok(new Obj.Task(null)));
        P.def("lean_io_promise_resolve", a -> { ((Obj.Task) a[1]).value = a[0]; return ok(UNIT); });
        P.def("lean_io_promise_result", a -> a[0]);
        P.def("lean_io_basemutex_new", a -> ok(new Obj.External(new Object())));
        P.def("lean_io_basemutex_lock", a -> ok(UNIT));
        P.def("lean_io_basemutex_unlock", a -> ok(UNIT));
        P.def("lean_io_condvar_new", a -> ok(new Obj.External(new Object())));
        P.def("lean_io_condvar_notify_all", a -> ok(UNIT));
        P.def("lean_io_condvar_notify_one", a -> ok(UNIT));
        P.def("lean_io_condvar_wait", a -> ok(UNIT));
        P.def("lean_io_timeit", a -> P.I.apply(a[1], UNIT));
        P.def("lean_io_allocprof", a -> P.I.apply(a[1], UNIT));
        P.def("lean_io_exit", a -> { throw new ExitException((int) (long) (Long) a[0]); });
        P.def("lean_io_get_random_bytes", a -> { int n = (int) (long) (Long) a[0]; byte[] b = new byte[n]; new Random().nextBytes(b); return ok(new Obj.SArr(b, n, 1)); });
        P.def("lean_io_realpath", a -> { try { return ok(Obj.Str.of(Compat.path(a[0].toString()).toRealPath().toString())); } catch (IOException e) { return fileErr(P, a[0].toString(), "no such file or directory (error code: 2)"); } });
        P.def("lean_io_remove_file", a -> { try { Files.delete(Compat.path(a[0].toString())); return ok(UNIT); } catch (IOException e) { return fileErr(P, a[0].toString(), e.toString()); } });
        P.def("lean_io_remove_dir", a -> { try { Files.delete(Compat.path(a[0].toString())); return ok(UNIT); } catch (IOException e) { return fileErr(P, a[0].toString(), e.toString()); } });
        P.def("lean_io_create_dir", a -> { try { Files.createDirectory(Compat.path(a[0].toString())); return ok(UNIT); } catch (FileAlreadyExistsException e) { return fileErr(P, a[0].toString(), "already exists (error code: 17)"); } catch (IOException e) { return fileErr(P, a[0].toString(), e.toString()); } });
        P.def("lean_io_rename", a -> { try { Files.move(Compat.path(a[0].toString()), Compat.path(a[1].toString()), StandardCopyOption.REPLACE_EXISTING); return ok(UNIT); } catch (IOException e) { return fileErr(P, a[0].toString(), e.toString()); } });
        P.def("lean_chmod", a -> ok(UNIT));
        P.def("lean_io_create_tempfile", a -> {
            try {
                File f = File.createTempFile("tmp", "");
                Handle h = new Handle(); h.raf = new RandomAccessFile(f, "rw"); h.in = new FileInputStream(h.raf.getFD()); h.out = new FileOutputStream(h.raf.getFD());
                return ok(new Obj.Ctor(0, new Object[]{new Obj.External(h), Obj.Str.of(f.getAbsolutePath())}, null));
            } catch (IOException e) { return P.ioErr(e.toString()); }
        });
        P.def("lean_io_read_dir", a -> {
            try (DirectoryStream<Path> ds = Files.newDirectoryStream(Compat.path(a[0].toString()))) {
                ArrayList<Object> es = new ArrayList<>();
                for (Path p : ds) es.add(new Obj.Ctor(0, new Object[]{Obj.Str.of(a[0].toString()), Obj.Str.of(p.getFileName().toString())}, null));
                return ok(new Obj.Arr(es.toArray(), es.size()));
            } catch (IOException e) { return fileErr(P, a[0].toString(), "no such file or directory (error code: 2)"); }
        });
        P.def("lean_io_metadata", a -> {
            try {
                BasicFileAttributes at = Files.readAttributes(Compat.path(a[0].toString()), BasicFileAttributes.class);
                Object acc = sysTime(at.lastAccessTime().toMillis()), mod = sysTime(at.lastModifiedTime().toMillis());
                long ty = at.isDirectory() ? 0 : at.isRegularFile() ? 1 : at.isSymbolicLink() ? 2 : 3;
                Obj.Ctor md = new Obj.Ctor(0, new Object[]{acc, mod}, new byte[9]);
                md.setU64(0, at.size()); md.setU8(8, (int) ty);
                return ok(md);
            } catch (IOException e) { return fileErr(P, a[0].toString(), "no such file or directory (error code: 2)"); }
        });
    }
    static void moduleData(Prims P) {
        P.def("lean_read_module_data", a -> {
            try {
                String key = Compat.path(a[0].toString()).toAbsolutePath().normalize().toString();
                Olean f = P.oleanCache.get(key);
                if (f == null) { f = new Olean(Compat.path(key)); P.oleanCache.put(key, f); }
                Object root = f.root();
                return ok(new Obj.Ctor(0, new Object[]{root, Interp.box(IR.USIZE, (long) P.regions.size())}, null));
            } catch (IOException e) { return P.ioErr("failed to read module data '" + a[0] + "': " + e.getMessage()); }
        });
        P.def("lean_compacted_region_is_memory_mapped", a -> 1L);
        P.def("lean_compacted_region_free", a -> ok(UNIT));
    }
    static Object inc(Object o) { Interp.inc(o); return o; }
    static Object sysTime(long ms) { Obj.Ctor t = new Obj.Ctor(0, new Object[]{Nat.iof(ms / 1000)}, new byte[4]); t.setU32(0, (int) ((ms % 1000) * 1000000)); return t; }
    static Object fileErr(Prims P, String fn, String msg) {
        // IO.Error.noFileOrDirectory (filename) (osCode) (details) 등 대신 userError 로 단순화
        return P.ioErr(msg + "\n  file: " + fn);
    }
    static Object ioResultToExcept(Object r) {
        Obj.Ctor c = (Obj.Ctor) r;
        return new Obj.Ctor(c.tag == 0 ? 1 : 0, new Object[]{c.get(0)}, null);
    }
    static Handle hOut(Prims P, boolean out) { Handle h = new Handle(); h.out = new OutputStream() { public void write(int b) { (out ? P.out : P.err).write(b); } public void write(byte[] b, int o, int l) { (out ? P.out : P.err).write(b, o, l); } public void flush() { (out ? P.out : P.err).flush(); } }; return h; }

    static final class ExitException extends RuntimeException { final int code; ExitException(int c) { super("exit " + c); code = c; } }
}
