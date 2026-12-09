package leanvm;

import java.io.IOException;
import java.nio.file.*;
import java.util.*;

/** olean 모듈 그래프 로더 */
public final class Loader {
    public final List<Path> searchPath = new ArrayList<>();
    public final LinkedHashMap<String, Olean> modules = new LinkedHashMap<>();
    public final HashMap<String, IR.Decl> irDecls = new HashMap<>();

    public Path find(String mod) {
        String rel = mod.replace('.', '/') + ".olean";
        for (Path p : searchPath) { Path f = p.resolve(rel); if (Files.exists(f)) return f; }
        return null;
    }

    /** 모듈과 그 의존성을 위상 순서로 읽는다 */
    public void load(String mod) throws IOException {
        if (modules.containsKey(mod)) return;
        Path p = find(mod);
        if (p == null) throw new IOException("모듈을 찾을 수 없습니다: " + mod);
        Olean f = new Olean(p);
        modules.put(mod, null); // 순환 방지 표시
        Obj.Ctor md = (Obj.Ctor) f.root();
        Obj.Arr imps = (Obj.Arr) md.get(0);
        for (int i = 0; i < imps.size; i++) {
            Obj.Ctor imp = (Obj.Ctor) imps.get(i);
            load(Dump.name(imp.get(0)));
        }
        modules.remove(mod);
        modules.put(mod, f);
    }

    public static Obj.Arr extEntries(Olean f, String ext) {
        Obj.Arr ents = (Obj.Arr) ((Obj.Ctor) f.root()).get(4);
        for (int i = 0; i < ents.size; i++) {
            Obj.Ctor p = (Obj.Ctor) ents.get(i);
            if (Dump.name(p.get(0)).equals(ext)) return (Obj.Arr) p.get(1);
        }
        return null;
    }

    public void loadIR() {
        for (Olean f : modules.values()) {
            Obj.Arr ds = extEntries(f, "Lean.IR.declMapExt");
            if (ds == null) continue;
            for (int i = 0; i < ds.size; i++) {
                IR.Decl d = IR.decl(ds.get(i));
                irDecls.put(d.name, d);
            }
        }
    }
}
