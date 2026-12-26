"""Verify every link in the declaration index against Lean's own source ranges."""

from pathlib import Path
import re
import sys

WIRE = "FourierEndpoint.WireNetwork."
OAI = "OAI.LinearAlgebra."
OPENAI_NAMES = {
    "matrix_spectral_plane": OAI + "SpectralBooks.",
    "tangentPlane_fourierPlaneLaws": OAI + "FiniteFourier.",
    "exists_rectangle_point": OAI + "FiniteFourier.",
    "fourier_rectanglePrice": OAI + "FiniteFourier.",
}
REPO = "https://github.com/meteosimaji/lower-bounds-for-unlayered-bounded-depth-linear-circuits"
UPSTREAM = "https://github.com/openai/math"
ENTRY = re.compile(
    r"\\(lean|oai)at\{([A-Za-z][A-Za-z0-9_/]*)\}\{([1-9][0-9]*)\}"
    r"\{\\\1ref\{([^{}]+)\}\}"
)


def locations(text, modules):
    root = modules.parent.parent
    proof = (root / "PROOF-REVISION").read_text().strip()
    if not re.fullmatch(r"[a-f0-9]{40}", proof):
        raise SystemExit("invalid proof revision")
    scripts = modules.parent
    check = (scripts / "check.sh").read_text()
    revisions = re.findall(r"^OAI_REV=([a-f0-9]{40})$", check, re.M)
    if len(revisions) != 1:
        raise SystemExit("expected one pinned upstream revision")
    for kind, project, rev in [("lean", REPO, proof), ("oai", UPSTREAM, revisions[0])]:
        expected = (r"\newcommand{\%sat}[3]{\href{%s/blob/%s/lean/#1.lean\#L#2}{#3}}"
                    % (kind, project, rev))
        if text.count(expected) != 1:
            raise SystemExit(f"wrong {kind} source URL template")
    index = text.split(r"\appendix")
    if len(index) != 2:
        raise SystemExit("expected one declaration appendix")
    rows = ENTRY.findall(index[1])
    for suffix in ("ref", "at"):
        if len(rows) != len(re.findall(r"\\(?:lean|oai)" + suffix + r"\s*\{", text)):
            raise SystemExit("a declaration must have one complete file-and-line link")
    result = {}
    external = set()
    for kind, path, number, raw in rows:
        name = raw.replace(r"\_", "_")
        if not re.fullmatch(r"[A-Za-z]\w*(?:\.[A-Za-z]\w*)*", name):
            raise SystemExit(f"malformed Lean name in article: {name}")
        if kind == "oai":
            if name not in OPENAI_NAMES:
                raise SystemExit(f"unexpected OpenAI declaration: {name}")
            external.add(name)
            full = OPENAI_NAMES[name] + name
        else:
            full = WIRE + name
        if full in result:
            raise SystemExit(f"duplicate Lean index entry: {full}")
        result[full] = (path.replace("/", "."), int(number))
    if external != set(OPENAI_NAMES) or len(result) != 139:
        raise SystemExit(f"expected 139 entries including the four OpenAI declarations, got {len(result)}")
    return result


def generate(tex, modules):
    indexed = locations(tex.read_text(encoding="utf-8"), modules)
    lines = []
    for mod in modules.read_text(encoding="utf-8").splitlines():
        if not re.fullmatch(r"Wire\w+", mod):
            raise SystemExit(f"invalid module name: {mod}")
        lines.append(f"import {mod}")
    for name in sorted(indexed):
        lines.extend([f"#check {name}", f"#print axioms {name}"])
    lines.extend(["", "open Lean", "run_cmd do", "  let env ← getEnv",
                  "  let entries : List (Name × String × Nat) := ["])
    lines.append(",\n".join(
        f'    (``{name}, "{mod}", {line})'
        for name, (mod, line) in sorted(indexed.items())
    ) + "]")
    lines.append('''  for (n, mod, line) in entries do
    let some i := env.getModuleIdxFor? n | throwError "no module for {n}"
    let some src ← findDeclarationRanges? n | throwError "no source location for {n}"
    let actual := env.header.moduleNames[i.toNat]!.toString
    let pos := src.selectionRange.pos.line
    unless actual == mod && pos == line do
      throwError "wrong index link for {n}, expected {actual} at line {pos}"
  IO.println s!"Verified {entries.length} source links against Lean."''')
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    paper, order, target = map(Path, sys.argv[1:])
    target.write_text(generate(paper, order), encoding="utf-8")
