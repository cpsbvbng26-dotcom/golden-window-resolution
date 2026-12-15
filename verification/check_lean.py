#!/usr/bin/env python3
"""The shape of lean/, checked without building it.

The build itself (lake build, then lake env lean Audit.lean) runs in the `lean` job of
.github/workflows/verify.yml. This check is the part that needs no Lean:

1. The root file lean/GoldenWindow.lean imports every module in lean/GoldenWindow/, so that
   `lake build` builds all of them. (Before 2026-12-15 it imported Basic only, and the three
   files of §4 were not built.)
2. The `axiom` declarations in the Lean sources are exactly the names in the axiom table of
   lean/README.md, and exactly the names in `expectedDeclared` of lean/Audit.lean.
   The column of axioms in the table of proved results is, row by row, the union of what
   `expectedDeps` of lean/Audit.lean lists for the theorems of that row, and every theorem of
   that table is in `expectedDeps` and the other way round. (Audit.lean checks `expectedDeps`
   against `#print axioms`; this check ties the README to it.)
3. No `sorry` or `admit` outside comments and strings, and none of the ways around the kernel's check
   (`native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`) in lean/ or in Submission.lean.
4. Every Lean name in the table of proved results in lean/README.md is declared as a theorem;
   a row marked proved names at least one, and a row that is not proved names none.
5. The versions: lean-toolchain is Lean v4.15.0, lakefile.lean requires Mathlib at v4.15.0,
   lake-manifest.json pins Mathlib with that input revision, and lean/README.md states both.
6. The counts that lean/README.md writes in words: the files the root imports and the axioms
   of the table.
7. No path of a particular machine (a home directory or /tmp) anywhere in lean/.
8. The root project (2026-12-15), which puts Submission.lean at the root for MathDB: lean-toolchain and
   lake-manifest.json are byte-identical to those in lean/; lakefile.lean requires Mathlib at the same
   version, takes GoldenWindow from srcDir "lean" and has a Submission library; Submission.lean imports
   GoldenWindow, has no sorry or admit, every theorem it uses from GoldenWindow exists, and it says that
   Tδ is not defined and that its statements are about S.

  python3 verification/check_lean.py           # the check
  python3 verification/check_lean.py --break   # breaks each of 1-7 in memory; each must fail
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
VERSION = "v4.15.0"
KANJI = {1: "一", 2: "二", 3: "三", 4: "四", 5: "五", 6: "六", 7: "七", 8: "八", 9: "九"}


def read(rel):
    with open(os.path.join(LEAN, rel), encoding="utf-8") as f:
        return f.read()


def load():
    mods = sorted(fn[:-5] for fn in os.listdir(os.path.join(LEAN, "GoldenWindow")) if fn.endswith(".lean"))
    d = {
        "root": read("GoldenWindow.lean"),
        "mods": {m: read(os.path.join("GoldenWindow", m + ".lean")) for m in mods},
        "audit": read("Audit.lean"),
        "readme": read("README.md"),
        "toolchain": read("lean-toolchain"),
        "lakefile": read("lakefile.lean"),
        "manifest": read("lake-manifest.json"),
        "other": {},
        "r_toolchain": open(os.path.join(ROOT, "lean-toolchain"), encoding="utf-8").read(),
        "r_manifest": open(os.path.join(ROOT, "lake-manifest.json"), encoding="utf-8").read(),
        "r_lakefile": open(os.path.join(ROOT, "lakefile.lean"), encoding="utf-8").read(),
        "submission": open(os.path.join(ROOT, "Submission.lean"), encoding="utf-8").read(),
    }
    for dp, dns, fns in os.walk(LEAN):
        dns[:] = [x for x in dns if x != ".lake"]
        for fn in fns:
            rel = os.path.relpath(os.path.join(dp, fn), LEAN)
            try:
                d["other"][rel] = read(rel)
            except UnicodeDecodeError:
                pass
    return d


def strip_comments(src):
    """Lean source without comments (nested /- -/ and --) and string literals."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def section(md, heading):
    m = re.search(r"^## " + re.escape(heading) + r"\n(.*?)(?=^## |\Z)", md, re.S | re.M)
    return m.group(1) if m else ""


def table_first_cells(block):
    rows = [ln for ln in block.splitlines() if ln.startswith("|") and not ln.startswith("| ---")]
    return [ln.split("|")[1].strip() for ln in rows[1:]]


def problems(d):
    out = []
    mods = d["mods"]
    code = {m: strip_comments(s) for m, s in mods.items()}
    scode_sub = strip_comments(d["submission"])

    # 1. the root imports every module
    imported = set(re.findall(r"^import GoldenWindow\.(\w+)\s*$", d["root"], re.M))
    for m in sorted(set(mods) - imported):
        out.append(f"lean/GoldenWindow.lean: does not import GoldenWindow.{m}, so lake build skips it")
    for m in sorted(imported - set(mods)):
        out.append(f"lean/GoldenWindow.lean: imports GoldenWindow.{m}, which does not exist")

    # 2. axioms: sources = README table = Audit.lean
    declared = sorted(n for s in code.values() for n in re.findall(r"^\s*axiom\s+([\w.']+)", s, re.M))
    table = sorted(c.strip("`") for c in table_first_cells(section(d["readme"], "axiom として置いた結果")))
    m = re.search(r"def expectedDeclared[^\[]*\[(.*?)\]", d["audit"], re.S)
    audit = sorted(n.split(".")[-1] for n in re.findall(r"`GoldenWindow\.([\w.']+)", m.group(1))) if m else []
    if declared != table:
        out.append(f"lean/README.md: the axiom table {table} is not the axioms declared in the sources {declared}")
    if declared != audit:
        out.append(f"lean/Audit.lean: expects the axioms {audit}, the sources declare {declared}")

    # 3. no sorry / admit
    for m, s in code.items():
        for w in ("sorry", "admit"):
            if re.search(r"(?<![\w.'])" + w + r"(?![\w'])", s):
                out.append(f"lean/GoldenWindow/{m}.lean: contains `{w}` outside comments")

    # 3b. no escape hatches that let code bypass the kernel's check
    for m, s in list(code.items()) + [("../Submission", scode_sub)]:
        for w in ("native_decide", "implemented_by", "extern", "opaque", "unsafe", "decide := true"):
            if re.search(r"(?<![\w.'])" + re.escape(w) + r"(?![\w'])", s):
                out.append(f"lean/GoldenWindow/{m}.lean: contains `{w}`")

    # 4. names in the table of proved results are theorems
    theorems = {n for s in code.values() for n in re.findall(r"^\s*theorem\s+([\w.']+)", s, re.M)}
    proved = section(d["readme"], "何を証明したか")
    rows = [ln for ln in proved.splitlines() if ln.startswith("|") and not ln.startswith("| ---")][1:]
    if not rows:
        out.append("lean/README.md: the table of proved results is missing")
    short = {"zStar": "zStar_spec", "dim": "known_lu_steiner_zou_dimension_formula",
             "measureZero": "known_lu_steiner_zou_measure_zero", "reduction": "survivorS_eq_image_survivorK"}
    deps = {}
    m = re.search(r"def expectedDeps[^\[]*\[(.*?)\]\)\]", d["audit"], re.S)
    for name, lst in re.findall(r"\(`GoldenWindow\.([\w.']+),\s*\[(.*?)\]\)", (m.group(0) if m else "")):
        deps[name.split(".")[-1]] = {short.get(a, a) for a in re.findall(r"`([\w.']+)", lst)}
    if not deps:
        out.append("lean/Audit.lean: expectedDeps is missing or unreadable")
    cited = set()
    for ln in rows:
        cells = [c.strip() for c in ln.split("|")[1:-1]]
        if len(cells) != 4:
            out.append(f"lean/README.md: a row of the table of proved results does not have four cells: {cells[0] if cells else ln}")
            continue
        names = [n for n in re.findall(r"`([\w.']+)`", cells[1]) if not n.endswith(".lean")]
        proved = cells[2] == "証明済み"
        if proved and not names:
            out.append(f"lean/README.md: a row marked proved names no theorem: {cells[0]}")
        if not proved and names:
            out.append(f"lean/README.md: a row not marked proved names theorems: {cells[0]}")
        for n in names:
            cited.add(n)
            if n not in theorems:
                out.append(f"lean/README.md: `{n}` is not a theorem in the sources")
        col = set(re.findall(r"`([\w.']+)`", cells[3]))
        if not col and cells[3] != "なし":
            out.append(f"lean/README.md: the axiom cell of '{cells[0]}' is neither axioms nor なし")
        want = set().union(*(deps.get(n, set()) for n in names)) if names else set()
        if col != want:
            out.append(f"lean/README.md: the row '{cells[0]}' lists the axioms {sorted(col)}, Audit.lean's expectedDeps gives {sorted(want)}")
    for n in sorted(cited - set(deps)):
        out.append(f"lean/Audit.lean: `{n}` is in the README table but not in expectedDeps")
    for n in sorted(set(deps) - cited):
        out.append(f"lean/README.md: `{n}` is in expectedDeps of Audit.lean but not in the table")

    # 5. versions
    if d["toolchain"].strip() != "leanprover/lean4:" + VERSION:
        out.append(f"lean/lean-toolchain: {d['toolchain'].strip()!r}, expected leanprover/lean4:{VERSION}")
    if not re.search(r'require mathlib from git\s+"https://github\.com/leanprover-community/mathlib4\.git"\s*@\s*"' + re.escape(VERSION) + '"', d["lakefile"]):
        out.append(f"lean/lakefile.lean: Mathlib is not required at {VERSION}")
    try:
        pk = {p["name"]: p for p in json.loads(d["manifest"])["packages"]}
        if pk.get("mathlib", {}).get("inputRev") != VERSION:
            out.append(f"lean/lake-manifest.json: Mathlib inputRev is not {VERSION}")
    except (ValueError, KeyError, TypeError) as e:
        out.append(f"lean/lake-manifest.json: unreadable ({e})")
    v = VERSION[1:]
    for needle in (f"Lean は {v} です", f"Mathlib は {VERSION} です"):
        if needle not in d["readme"]:
            out.append(f"lean/README.md: does not say '{needle}'")

    # 6. counts written in words
    counts = [
        (len(mods), "`GoldenWindow.lean` が読み込む{}つのファイル"),
        (len(declared), "下の表の{}つ"),
    ]
    for k, pat in counts:
        if pat.format(KANJI.get(k, str(k))) not in d["readme"]:
            out.append(f"lean/README.md: does not say '{pat.format(KANJI.get(k, str(k)))}' (the count is {k})")

    # 8. the root project and Submission.lean
    if d["r_toolchain"] != d["toolchain"]:
        out.append("lean-toolchain: differs from lean/lean-toolchain")
    if d["r_manifest"] != d["manifest"]:
        out.append("lake-manifest.json: differs from lean/lake-manifest.json")
    rl = d["r_lakefile"]
    if not re.search(r'require mathlib from git\s+"https://github\.com/leanprover-community/mathlib4\.git"\s*@\s*"' + re.escape(VERSION) + '"', rl):
        out.append(f"lakefile.lean: Mathlib is not required at {VERSION}")
    if not re.search(r'lean_lib GoldenWindow where\s+srcDir := "lean"', rl):
        out.append('lakefile.lean: GoldenWindow is not taken from srcDir "lean"')
    if not re.search(r"^lean_lib Submission\b", rl, re.M):
        out.append("lakefile.lean: no Submission library")
    sub = d["submission"]
    scode = strip_comments(sub)
    if not re.search(r"^import GoldenWindow\s*$", sub, re.M):
        out.append("Submission.lean: does not import GoldenWindow")
    for w in ("sorry", "admit"):
        if re.search(r"(?<![\w.'])" + w + r"(?![\w'])", scode):
            out.append(f"Submission.lean: contains `{w}` outside comments")
    allnames = theorems | set(declared) | {n for s in code.values() for n in re.findall(r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+([\w.']+)", s, re.M)}
    for n in re.findall(r":=\s*\(?\s*([A-Za-z_][\w'.]*)", scode):
        n = n.split(".")[-1]
        if n not in allnames:
            out.append(f"Submission.lean: uses `{n}`, which is not declared in lean/GoldenWindow")
    for needle in ("`Tδ` is not defined here", "every statement\nbelow is about `S`"):
        if needle.replace("\\n", "\n") not in sub:
            out.append(f"Submission.lean: does not say {needle!r}")

    # 7. no machine paths
    for rel, s in sorted(d["other"].items()):
        for pat in (r"~/", r"/tmp/", r"/home/", r"/root/", r"/Users/"):
            if re.search(re.escape(pat), s):
                out.append(f"lean/{rel}: contains a machine path ({pat})")
    return out


def break_test(d):
    def variant(**kw):
        e = {k: (dict(v) if isinstance(v, dict) else v) for k, v in d.items()}
        for k, f in kw.items():
            e[k] = f(e[k])
        return e

    def mod(name, f):
        def g(mods):
            mods = dict(mods)
            mods[name] = f(mods[name])
            return mods
        return g

    first_ax = re.search(r"^axiom\s+(\w+)", d["mods"]["Basic"], re.M).group(1)
    cases = [
        ("the root stops importing a §4 file", variant(root=lambda s: s.replace("import GoldenWindow.TheoremD\n", ""))),
        ("a new axiom in the sources", variant(mods=mod("TheoremD", lambda s: s + "\naxiom extra_assumption : (1 : Nat) = 2\n"))),
        ("an axiom dropped from the README table", variant(readme=lambda s: s.replace(f"| `{first_ax}` |", "| removed |"))),
        ("Audit.lean expects another axiom", variant(audit=lambda s: s.replace(f"`GoldenWindow.{first_ax}", "`GoldenWindow.other_axiom", 1))),
        ("the README drops an axiom from a row", variant(readme=lambda s: s.replace("| 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |", "| 証明済み | `zStar_spec` |", 1))),
        ("the README adds an axiom to a row", variant(readme=lambda s: s.replace("（`TheoremA.lean`） | 証明済み | なし |", "（`TheoremA.lean`） | 証明済み | `zStar_spec` |", 1))),
        ("expectedDeps changes a theorem's axioms", variant(audit=lambda s: s.replace("(`GoldenWindow.theoremC1_component, [`zStar])", "(`GoldenWindow.theoremC1_component, [])", 1))),
        ("expectedDeps drops a theorem of the table", variant(audit=lambda s: s.replace("   (`GoldenWindow.M_pos, []),\n", "", 1))),
        ("an unproved row names a theorem", variant(readme=lambda s: s.replace("| 定理 3.2 の Tδ（利得の集合）についての部分 | なし |", "| 定理 3.2 の Tδ（利得の集合）についての部分 | `M_pos` |", 1))),
        ("a sorry in a proof", variant(mods=mod("TheoremA", lambda s: s.replace(":= by", ":= by\n  sorry", 1)))),
        ("an admit in a proof", variant(mods=mod("TheoremBC", lambda s: s.replace(":= by", ":= by\n  admit", 1)))),
        ("the README names a theorem that is not there", variant(readme=lambda s: s.replace("`theoremA_two`", "`theoremA_one`", 1))),
        ("a proved row with no name", variant(readme=lambda s: s.replace("| `theoremD`（`TheoremD.lean`） | 証明済み |", "| なし | 証明済み |"))),
        ("another Lean version", variant(toolchain=lambda s: s.replace(VERSION, "v4.16.0"))),
        ("another Mathlib version in the lakefile", variant(lakefile=lambda s: s.replace(f'@ "{VERSION}"', '@ "master"'))),
        ("another Mathlib version in the manifest", variant(manifest=lambda s: s.replace(f'"inputRev": "{VERSION}"', '"inputRev": "master"'))),
        ("the README states another version", variant(readme=lambda s: s.replace(f"Lean は {VERSION[1:]} です", "Lean は 4.16.0 です"))),
        ("a module the README does not count", variant(mods=lambda m: {**m, "TheoremE": "import GoldenWindow.Basic\n"},
                                   root=lambda s: s + "import GoldenWindow.TheoremE\n")),
        ("a machine path in the README", variant(other=lambda o: {**o, "README.md": o["README.md"] + "\n~/workspace/lean-golden-window/\n"})),
        ("a /tmp path in a Lean file", variant(other=lambda o: {**o, "lakefile.lean": o["lakefile.lean"] + "\n-- /tmp/tarshim/tar\n"})),
        ("the root toolchain differs", variant(r_toolchain=lambda s: s.replace(VERSION, "v4.16.0"))),
        ("the root manifest differs", variant(r_manifest=lambda s: s.replace('"inputRev": "' + VERSION, '"inputRev": "master'))),
        ("the root lakefile takes GoldenWindow from elsewhere", variant(r_lakefile=lambda s: s.replace('srcDir := "lean"', 'srcDir := "src"'))),
        ("the root lakefile has no Submission library", variant(r_lakefile=lambda s: s.replace("lean_lib Submission where", "lean_lib Other where"))),
        ("native_decide in a proof", variant(mods=mod("TheoremD", lambda s: s.replace(":= by", ":= by\n  native_decide", 1)))),
        ("implemented_by in Submission.lean", variant(submission=lambda s: s + "\n@[implemented_by id] def f (n : Nat) : Nat := n\n")),
        ("a sorry in Submission.lean", variant(submission=lambda s: s.replace("  theorem_3_2_3_along_curve\n", "  sorry\n", 1))),
        ("Submission.lean uses a theorem that is not there", variant(submission=lambda s: s.replace("  theorem_3_2_3_along_curve\n", "  theorem_3_2_4_along_curve\n", 1))),
        ("Submission.lean drops the Tδ caveat", variant(submission=lambda s: s.replace("`Tδ` is not defined here", "`Tδ` is defined elsewhere"))),
    ]
    bad = 0
    for name, e in cases:
        caught = bool(problems(e))
        print(f"  {'caught' if caught else 'MISSED'}: {name}")
        bad += not caught
    clean = problems(d)
    if clean:
        print("  the unbroken tree fails:", *clean, sep="\n    ")
        bad += 1
    # strip_comments must keep code and drop comments
    sample = 'theorem t : True := by\n  -- sorry here is a comment\n  /- nested /- sorry -/ -/ trivial\n  "sorry"\n'
    if "sorry" in strip_comments(sample) or "trivial" not in strip_comments(sample):
        print("  MISSED: strip_comments")
        bad += 1
    print(f"{len(cases)} breaks, {bad} missed")
    return bad


def main():
    d = load()
    if "--break" in sys.argv[1:]:
        sys.exit(1 if break_test(d) else 0)
    out = problems(d)
    for p in out:
        print(p)
    if out:
        sys.exit(1)
    print(f"lean/: {len(d['mods'])} modules imported by the root, "
          f"{len(re.findall(r'(?m)^axiom ', d['mods']['Basic']))} axioms as listed, no sorry, versions {VERSION}")


if __name__ == "__main__":
    main()
