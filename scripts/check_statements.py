#!/usr/bin/env python3
"""Check that Challenge.lean copies the definitions word for word and states what Solution.lean proves.

Text comparison (whitespace-normalised where said so), run by verify.sh. Nothing here is a Lean check: the
kernel checks are `lake build`, `leanchecker` and the out-of-band axiom audit of scripts/lean_gate.py, and
the statement match between Challenge.lean and Solution.lean that a registry makes is
`lake comparator`. What this script adds is the link to the files of the project and to the upstream file:

  1. the thirteen definitions the statements reach (`HasBalancedSubsets`, `F`, `edgeCount`, `BalancedCard`,
     `winLo`, `winHi`, `subsets`, `adjacentPairs`, `Q`, `leafSize`, `minShift`, `leafBound`, `sumBound`) are
     identical in Challenge.lean and in the project file that declares them, in the same `variable` and
     `open scoped` context;
  2. the 71 statements (the 44 of v0.2.0, the 16 added in v0.3.0 and the 11 added in v0.4.0) are identical
     in Challenge.lean,
     Solution.lean and the backing `*_thm` theorems of the project files, each in the `variable` /
     `open scoped` context of its source file;
  3. the two upstream definitions are copied word for word: Erdos563/Upstream.lean repeats them from the
     pinned file FormalConjectures/ErdosProblems/563.lean (vendored under upstream/, byte for byte, its
     SHA-256 recorded in NOTICE), Erdos563/Definitions.lean repeats the same two definitions, and
     Challenge.lean repeats those of Erdos563/Definitions.lean (by 1); the pinned file still states
     `erdos_563` `by sorry` (open).

Seventeen negative controls at the end show that the comparison fails on a changed statement (in the
v0.1.1 statements, in a v0.3.0 statement and in a v0.4.0 statement), a missing
statement, a changed definition (`F`, `winLo`, `sumBound`), a dropped `variable` line (in an old section, in
a v0.3.0 section and in a v0.4.0 section), a dropped `open scoped` line,
a Solution that differs from the Challenge, a changed upstream definition (in Upstream.lean and in the
vendored file), a bridge theorem no longer proved by `rfl`, a changed digest in NOTICE, and an upstream
statement that is no longer open.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = "upstream/FormalConjectures-ErdosProblems-563.lean.txt"
UPSTREAM_LEAN = "Erdos563/Upstream.lean"
NS = "Erdos563Struct"
# definition -> the file that declares it
DEFINITIONS = {"HasBalancedSubsets": "Erdos563/Definitions.lean", "F": "Erdos563/Definitions.lean",
               "edgeCount": "Erdos563/Definitions.lean", "BalancedCard": "Erdos563/Definitions.lean",
               "winLo": "Erdos563/Propagation.lean", "winHi": "Erdos563/Propagation.lean",
               "subsets": "Erdos563/Variance.lean", "adjacentPairs": "Erdos563/Variance.lean",
               "Q": "Erdos563/Variance.lean", "leafSize": "Erdos563/Shift.lean",
               "minShift": "Erdos563/Shift.lean", "leafBound": "Erdos563/Shift.lean",
               "sumBound": "Erdos563/Shift.lean"}
# section of Challenge.lean / Solution.lean -> the source file whose public theorems it holds
SECTIONS = {"Definitions": "Erdos563/Definitions.lean", "DoubleCount": "Erdos563/DoubleCount.lean",
            "Structural": "Erdos563/Structural.lean", "Propagation": "Erdos563/Propagation.lean",
            "Ramsey": "Erdos563/Ramsey.lean", "Table": "Erdos563/Table.lean",
            "Symmetric": "Erdos563/Symmetric.lean", "Eight": "Erdos563/Eight.lean",
            "Regimes": "Erdos563/Regimes.lean", "Variance": "Erdos563/Variance.lean",
            "Subcritical": "Erdos563/Subcritical.lean", "ShiftSplit": "Erdos563/Shift.lean",
            "Shift": "Erdos563/Shift.lean"}
N_THEOREMS = 71


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def blank_comments(text):
    """Comments replaced by spaces (newlines kept): declarations are found in code only."""
    return re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)


def contexts(text):
    """Per line of comment-blanked `text`: (tuple of `variable` lines in scope, tuple of `open scoped` lines
    in scope).  Sections and namespaces push a scope that `end` pops; `variable`/`open scoped` lines hold
    until their scope ends."""
    code = blank_comments(text)
    stack, cur, out = [], {"name": None, "vars": [], "opens": []}, []
    for line in code.split("\n"):
        s = line.strip()
        out.append((tuple(v for d in stack + [cur] for v in d["vars"]), tuple(o for d in stack + [cur] for o in d["opens"])))
        m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|private|meta)\s+)*section(?:\s+(\w+))?$", s)
        if m:
            stack.append(cur)
            cur = {"name": m.group(1), "vars": [], "opens": []}
        elif re.match(r"^namespace\s+[\w.]+$", s):
            stack.append(cur)
            cur = {"name": s.split()[1], "vars": [], "opens": []}
        elif re.match(r"^end(?:\s+[\w.]+)?$", s):
            name = s.split()[1] if " " in s else ""
            if name:
                if any(d["name"] == name for d in stack + [cur]):
                    while stack and (cur["name"] != name):
                        cur = stack.pop()
                    if cur["name"] == name and stack:
                        cur = stack.pop()
            elif stack:
                cur = stack.pop()
        elif s.startswith("variable ") or re.match(r"^variable\b", s):
            cur["vars"].append(s)
        elif s.startswith("open scoped "):
            cur["opens"].append(s)
    return out


def decl_positions(text):
    """{name: byte offset} of every top-level `def NAME` / `theorem NAME` (code only)."""
    code = blank_comments(text)
    out = {}
    for m in re.finditer(r"(?m)^(?:noncomputable |public |private |protected )*(?:def|theorem) ([A-Za-z_][\w']*)(?![\w'])", code):
        out.setdefault(m.group(1), []).append(m.start())
    assert all(len(v) == 1 for v in out.values()), {k: v for k, v in out.items() if len(v) > 1}
    return {k: v[0] for k, v in out.items()}


def context_at(text, offset):
    line = text.count("\n", 0, offset)
    return contexts(text)[line]


def def_block(text, name):
    """A definition from `kw def NAME` to the next blank line (multi-line bodies included), normalised."""
    lines = blank_comments(text).split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(r"^(?:noncomputable )?def " + re.escape(name) + r"(?![\w'])", l)]
    assert len(starts) == 1, f"definition {name}: {len(starts)} declaration lines"
    j = starts[0] + 1
    while j < len(lines) and lines[j].strip():
        j += 1
    return norm(" ".join(lines[starts[0]:j]))


def theorem_stmt(text, name):
    """The statement text of `theorem NAME` (up to the first ` :=`), normalised."""
    code = blank_comments(text)
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"(?![\w'])(.*?):=", code, re.S)
    assert m, f"theorem {name} not found"
    return norm(m.group(1))


def theorems(text, pattern):
    return {m.group(1): norm(m.group(2)) for m in re.finditer(pattern, text, re.S | re.M)}


def upstream_def(text, kw_name):
    """The non-blank lines of one definition, from its `def` line to the next blank line (exact text)."""
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(r"^" + re.escape(kw_name) + r"(?![\w'])", l)]
    assert len(starts) == 1, (kw_name, starts)
    j = starts[0] + 1
    while j < len(lines) and lines[j].strip():
        j += 1
    return [l for l in lines[starts[0]:j] if l.strip()]


def upstream_status(upstream_text):
    """(statement of erdos_563 up to `:=`, the proof word that follows it) from the vendored file."""
    code = blank_comments(upstream_text)
    m = re.search(r"theorem\s+erdos_563\s*:(.*?)\:=", code, re.S)
    assert m, "the vendored file does not state `theorem erdos_563`"
    after = code[m.end():m.end() + 40]
    m2 = re.match(r"\s*by\s+sorry\b", after)          # the pinned file proves it `by sorry`
    proof = "by sorry" if m2 else norm(after.split("\n")[0])
    return norm(m.group(1)), proof


def check(challenge_text, solution_text, upstream_text, notice_text, upstream_lean=None, root=ROOT, report=True):
    say = print if report else (lambda *a, **k: None)
    comparator = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    names = [n[len(NS + "."):] for n in comparator["theorem_names"]]
    assert len(names) == len(set(names)) == N_THEOREMS, len(names)
    src = {f: (root / f).read_text(encoding="utf-8") for f in SECTIONS.values()}
    if upstream_lean is None:
        upstream_lean = (root / UPSTREAM_LEAN).read_text(encoding="utf-8")

    # 1. the thirteen definitions the statements reach: Challenge.lean == source file (text, variable, open)
    pos_c = decl_positions(challenge_text)
    for name, source in DEFINITIONS.items():
        assert def_block(src[source], name) == def_block(challenge_text, name), f"Challenge.lean: definition {name} differs from {source}"
        pc, ps = pos_c[name], decl_positions(src[source])[name]
        assert context_at(challenge_text, pc) == context_at(src[source], ps), (name, "context", context_at(challenge_text, pc), context_at(src[source], ps))
    say(f"PASS: the {len(DEFINITIONS)} definitions are identical in Challenge.lean and the project files, "
        f"in the same `variable` and `open scoped` context")

    # 3. the upstream definitions: vendored file == Upstream.lean == Definitions.lean; digest; still open
    statement, proof = upstream_status(upstream_text)
    assert proof == "by sorry", f"the vendored upstream file no longer states erdos_563 as open: proof `{proof}`"
    assert "∃ (c : ℝ), 0 < c ∧ Tendsto (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop (nhds c)" in statement, statement
    digest = hashlib.sha256(upstream_text.encode("utf-8")).hexdigest()
    want = re.search(r"SHA-256:\s*([0-9a-f]{64})", notice_text)
    assert want and want.group(1) == digest, "NOTICE does not record the digest of the vendored upstream file"
    for kw_name, name, bridge_thm in (("def HasBalancedSubsets", "HasBalancedSubsets", "upstream_hasBalancedSubsets"),
                                      ("noncomputable def F", "F", "upstream_F")):
        up_lines = upstream_def(upstream_text, kw_name)
        assert up_lines == upstream_def(upstream_lean, kw_name), f"{UPSTREAM_LEAN}: `{kw_name}` differs from the pinned upstream file"
        assert norm(" ".join(up_lines)) == def_block(src["Erdos563/Definitions.lean"], name), \
            f"Erdos563/Definitions.lean: `{name}` differs from the pinned upstream file"
        m = re.search(r"(?m)^theorem " + bridge_thm + r"\s*:(.*?):=", blank_comments(upstream_lean), re.S)
        assert m, f"{UPSTREAM_LEAN}: `{bridge_thm}` not found"
        want_stmt = "@Erdos563Struct.HasBalancedSubsets = @Erdos563.HasBalancedSubsets" if name == "HasBalancedSubsets" \
            else "Erdos563Struct.F = Erdos563.F"
        assert norm(m.group(1)) == want_stmt, f"{UPSTREAM_LEAN}: `{bridge_thm}` does not state `{want_stmt}`"
        assert norm(blank_comments(upstream_lean)[m.end():m.end() + 12]).startswith("rfl"), f"{UPSTREAM_LEAN}: `{bridge_thm}` is not proved by `rfl`"
    say(f"PASS: `HasBalancedSubsets` and `F` are the definitions of the pinned upstream file, word for word, in "
        f"{UPSTREAM_LEAN} and Erdos563/Definitions.lean; the pinned file states erdos_563 as `sorry`; "
        f"its SHA-256 {digest[:16]}… is the one in NOTICE")

    # 2. the statements: Challenge.lean == Solution.lean == backing theorem, in the context of their file
    c = theorems(challenge_text, r"^theorem (\w+) (.*?):= by\n  sorry$")
    s = theorems(solution_text, r"^theorem (\w+) (.*?) :=")
    assert sorted(c) == sorted(names), f"Challenge.lean states {sorted(set(c) ^ set(names))} differently"
    assert sorted(s) == sorted(names), f"Solution.lean proves {sorted(set(s) ^ set(names))} differently"
    pos_s, pos_src = decl_positions(solution_text), {f: decl_positions(t) for f, t in src.items()}
    for name in names:
        home = [f for f in sorted(set(SECTIONS.values())) if name + "_thm" in pos_src[f]]
        assert len(home) == 1, (name, "backing theorem in", home)
        b = theorem_stmt(src[home[0]], name + "_thm")
        assert c[name] == s[name] == b, (name, c[name], s[name], b)
        ctx = context_at(src[home[0]], pos_src[home[0]][name + "_thm"])
        assert context_at(challenge_text, pos_c[name]) == ctx, (name, "Challenge context")
        assert context_at(solution_text, pos_s[name]) == ctx, (name, "Solution context")
    say(f"PASS: the {len(names)} statements are identical in Challenge.lean, Solution.lean and the backing "
        f"theorems, in the `variable` / `open scoped` context of their source files")


def main():
    texts = {"challenge": (ROOT / "Challenge.lean").read_text(encoding="utf-8"),
             "solution": (ROOT / "Solution.lean").read_text(encoding="utf-8"),
             "upstream": (ROOT / UPSTREAM).read_text(encoding="utf-8"),
             "notice": (ROOT / "NOTICE").read_text(encoding="utf-8"),
             "upstream_lean": (ROOT / UPSTREAM_LEAN).read_text(encoding="utf-8")}
    check(texts["challenge"], texts["solution"], texts["upstream"], texts["notice"], texts["upstream_lean"])
    if "--no-controls" in sys.argv:
        return
    # negative controls: each changed copy must be rejected
    F_LINE = "noncomputable def F (n : ℕ) (α : ℝ) : ℕ :=\n  sInf {m | ∃ (G : SimpleGraph (Fin n)), HasBalancedSubsets n m α G}"
    controls = [
        ("a changed statement (two_le_F: 2 ≤ F -> 3 ≤ F)",
         {"challenge": lambda t: t.replace("theorem two_le_F (hn : 1 ≤ n) : 2 ≤ F n α := by", "theorem two_le_F (hn : 1 ≤ n) : 3 ≤ F n α := by", 1)}),
        ("a missing statement (seventeen_le_F dropped)",
         {"challenge": lambda t: re.sub(r"(?m)^/-- The statement of `seventeen_le_F_thm`.*?\ntheorem seventeen_le_F .*?\n  sorry\n\n", "", t, count=1, flags=re.S)}),
        ("a changed definition (F: sInf -> sSup)",
         {"challenge": lambda t: t.replace(F_LINE, F_LINE.replace("sInf", "sSup"), 1)}),
        ("a changed definition (winLo: the ceiling rounding)",
         {"challenge": lambda t: t.replace("+ (m + i - 1) - 1) / (m + i - 1)", "+ (m + i - 1) - 2) / (m + i - 1)", 1)}),
        ("a dropped variable line (Challenge: α no longer a section variable of Structural)",
         {"challenge": lambda t: t.replace("section Structural\n\nvariable {n : ℕ} {α : ℝ}", "section Structural\n\nvariable {n : ℕ}", 1)}),
        ("a dropped open line (Challenge: no `open scoped Classical` in the Ramsey section)",
         {"challenge": lambda t: t.replace("section Ramsey\n\nvariable {n : ℕ} {α : ℝ}\n\nopen scoped Classical\n", "section Ramsey\n\nvariable {n : ℕ} {α : ℝ}\n", 1)}),
        ("Solution differing from Challenge (F_half: F n (1/2) -> F n (1/3))",
         {"solution": lambda t: t.replace("theorem F_half : F n (1 / 2) = n + 1 :=", "theorem F_half : F n (1 / 3) = n + 1 :=", 1)}),
        ("a changed upstream definition (Upstream.lean: 1 - α -> 1 + α)",
         {"upstream_lean": lambda t: t.replace("< (1 - α) * (X.card.choose 2 : ℝ)\n\nopen scoped Classical in", "< (1 + α) * (X.card.choose 2 : ℝ)\n\nopen scoped Classical in", 1)}),
        ("a bridge theorem no longer proved by rfl",
         {"upstream_lean": lambda t: t.replace("theorem upstream_F : Erdos563Struct.F = Erdos563.F := rfl", "theorem upstream_F : Erdos563Struct.F = Erdos563.F := by sorry", 1)}),
        ("a changed upstream definition (vendored file: 1 - α -> 1 + α)",
         {"upstream": lambda t: t.replace("edgeFinset.card : ℝ) < (1 - α)", "edgeFinset.card : ℝ) < (1 + α)", 1)}),
        ("a changed digest in NOTICE",
         {"notice": lambda t: re.sub(r"(SHA-256:\s*)([0-9a-f]{8})", r"\g<1>00000000", t, count=1)}),
        ("an upstream statement that is no longer open",
         {"upstream": lambda t: t.replace("atTop (nhds c) := by\n  sorry", "atTop (nhds c) := by\n  exact err", 1)}),
        ("a changed v0.3.0 statement (F_gt_of_floor_two_delta: 10 ≤ m -> 11 ≤ m)",
         {"challenge": lambda t: t.replace("    (m : ℕ) (hm : 10 ≤ m) (hmfloor : m = Nat.floor (2 / (1 - 2 * α)))\n",
                                           "    (m : ℕ) (hm : 11 ≤ m) (hmfloor : m = Nat.floor (2 / (1 - 2 * α)))\n", 1)}),
        ("a dropped variable line in a v0.3.0 section (Challenge: n no longer a section variable of Variance)",
         {"challenge": lambda t: t.replace("section Variance\n\nvariable {n : ℕ}\n", "section Variance\n\n", 1)}),
        ("a changed v0.4.0 statement (F_gt_of_shift: 2 ^ (2 * m - t - 2) -> 2 ^ (2 * m - t - 1))",
         {"challenge": lambda t: t.replace("    (hn : 2 ^ (2 * m - t - 2) ≤ n) : m < F n α := by",
                                           "    (hn : 2 ^ (2 * m - t - 1) ≤ n) : m < F n α := by", 1)}),
        ("a changed v0.4.0 definition (sumBound: binom t r -> binom (t + 1) r)",
         {"challenge": lambda t: t.replace("t.choose r * leafBound k (b - minShift k r)", "(t + 1).choose r * leafBound k (b - minShift k r)", 1)}),
        ("a dropped variable line in a v0.4.0 section (Challenge: G no longer a section variable of ShiftSplit)",
         {"challenge": lambda t: t.replace("section ShiftSplit\n\nvariable {n : ℕ}\n\nvariable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]\n", "section ShiftSplit\n\nvariable {n : ℕ}\n\n", 1)}),
    ]
    for label, mutate in controls:
        which = next(iter(mutate))
        changed = dict(texts)
        changed[which] = mutate[which](changed[which])
        assert changed[which] != texts[which], f"control did not change anything: {label}"
        try:
            check(changed["challenge"], changed["solution"], changed["upstream"], changed["notice"], changed["upstream_lean"], report=False)
        except AssertionError:
            print(f"PASS: negative control rejected ({label})")
        else:
            raise AssertionError(f"negative control NOT rejected: {label}")
    print(f"PASS: all {len(controls)} negative controls rejected")


if __name__ == "__main__":
    main()
