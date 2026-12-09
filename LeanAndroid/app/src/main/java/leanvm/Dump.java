package leanvm;

import java.nio.file.*;

public final class Dump {
    public static String name(Object o) {
        if (o instanceof Long) return "";
        Obj.Ctor c = (Obj.Ctor) o;
        String p = name(c.get(0));
        String s = c.tag == 1 ? c.get(1).toString() : String.valueOf(c.get(1));
        return p.isEmpty() ? s : p + "." + s;
    }

    public static void show(StringBuilder sb, Object o, int depth, int maxArr) {
        if (o instanceof Long) { sb.append('#').append(o); return; }
        if (o instanceof Obj.Str) { sb.append('"').append(o).append('"'); return; }
        if (o instanceof Obj.Big) { sb.append(o); return; }
        if (depth <= 0) { sb.append("…"); return; }
        if (o instanceof Obj.Arr a) {
            sb.append("#[").append(a.size).append(": ");
            for (int i = 0; i < Math.min(a.size, maxArr); i++) { if (i > 0) sb.append(", "); show(sb, a.get(i), depth - 1, maxArr); }
            if (a.size > maxArr) sb.append(", …");
            sb.append(']');
            return;
        }
        if (o instanceof Obj.Ctor c) {
            // Name 추정
            if ((c.tag == 1 || c.tag == 2) && c.numObjs() == 2 && (c.get(0) instanceof Long || isName(c.get(0))) && (c.get(1) instanceof Obj.Str || c.tag == 2)) {
                sb.append('`').append(name(c)); return;
            }
            sb.append("(c").append(c.tag);
            for (int i = 0; i < c.numObjs(); i++) { sb.append(' '); show(sb, c.get(i), depth - 1, maxArr); }
            if (c.sc != null) { sb.append(" sc["); for (byte b : c.sc) sb.append(String.format("%02x", b)); sb.append(']'); }
            sb.append(')');
            return;
        }
        sb.append(o.getClass().getSimpleName());
    }

    static boolean isName(Object o) {
        while (o instanceof Obj.Ctor c && (c.tag == 1 || c.tag == 2) && c.numObjs() == 2) o = c.get(0);
        return o instanceof Long l && l == 0;
    }

    public static void main(String[] a) throws Exception {
        Olean f = new Olean(Compat.path(a[0]));
        System.out.println("version=" + f.leanVersion + " githash=" + f.githash);
        Obj.Ctor md = (Obj.Ctor) f.root();
        System.out.println("ModuleData fields=" + md.numObjs());
        for (int i = 0; i < md.numObjs(); i++) {
            StringBuilder sb = new StringBuilder();
            show(sb, md.get(i), Integer.parseInt(a.length > 1 ? a[1] : "3"), 4);
            System.out.println(i + ": " + (sb.length() > 1500 ? sb.substring(0, 1500) : sb));
        }
        Obj.Arr ents = (Obj.Arr) md.get(4);
        for (int i = 0; i < ents.size; i++) {
            Obj.Ctor p = (Obj.Ctor) ents.get(i);
            System.out.println("ext " + name(p.get(0)) + " : " + ((Obj.Arr) p.get(1)).size);
        }
    }
}
