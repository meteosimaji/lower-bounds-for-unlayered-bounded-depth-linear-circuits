#!/usr/bin/env bash
# Rebuild the pinned dependencies and all 285 paper modules in an empty work area.
# Requirements: elan, git, Python 3, Bash, sufficient disk, and a normal local
# filesystem for Lean compiled artifacts. No public repository is created.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
WORK=${WORK:-$ROOT/_build}
MODE=article
if [[ ${1:-} == --proof-only ]]; then
  MODE=proof
  shift
fi
if [[ $# -ne 0 && ( $# -ne 2 || "$1" != "--prebuilt" || -z "$2" ) ]]; then
  echo "usage: bash scripts/check.sh [--proof-only] [--prebuilt DEPENDENCY_LEAN_PATH]" >&2
  exit 2
fi
JOBS=${JOBS:-2}
[[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || { echo "JOBS must be a positive integer" >&2; exit 2; }

# The manifest is emitted from the selected committed source by export.sh.
python3 - "$ROOT" "$MODE" <<'PY'
from pathlib import Path
import hashlib
import re
import subprocess
import sys

root = Path(sys.argv[1])
proof_only = sys.argv[2] == "proof"
entries = set()
entries_raw = (root / "SHA256SUMS").read_text().splitlines()
for line in entries_raw:
    digest, rel = line.split("  ", 1)
    p = Path(rel)
    if not re.fullmatch(r"[a-f0-9]{64}", digest) or p.is_absolute() or ".." in p.parts:
        raise SystemExit(f"invalid manifest entry: {rel}")
    if rel in entries:
        raise SystemExit(f"duplicate manifest entry: {rel}")
    entries.add(rel)
    file = root / p
    if not file.is_file() or file.is_symlink() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"hash mismatch: {rel}")
mods = (root / "scripts/modules.txt").read_text().splitlines()
if len(mods) != 285 or len(set(mods)) != 285 or not all(re.fullmatch(r"Wire\w+", m) for m in mods):
    raise SystemExit("expected 285 unique Wire modules")
expected = {"README.md", ".gitignore", "lean/lean-toolchain", "lean/lakefile.toml",
            "lean/lake-manifest.json", "scripts/check.sh", "scripts/modules.txt",
            "scripts/oai-roots.txt", "scripts/verify_axioms.py", "VERSION",
            "scripts/build_oai_closure.py", "lean/LICENSE",
            "SOURCE-REVISION"} | {f"lean/{m}.lean" for m in mods}
if proof_only:
    expected.add("PROOF-ONLY")
else:
    expected.update({"PROOF-REVISION", "paper/paper.tex", "scripts/paper_references.py"})
    if (root / "paper/paper.pdf").exists():
        expected.add("paper/paper.pdf")
if entries != expected:
    raise SystemExit(f"unexpected inventory: missing={expected-entries}, extra={entries-expected}")
if not re.fullmatch(r"[a-f0-9]{40}", (root / "SOURCE-REVISION").read_text().strip()):
    raise SystemExit("invalid source revision")
version = (root / "VERSION").read_text().strip()
if not re.fullmatch(r"v\d+\.\d+\.\d+", version):
    raise SystemExit("invalid manuscript version")
if proof_only:
    if (root / "PROOF-ONLY").read_text().strip() != version:
        raise SystemExit("incorrect proof version")
else:
    proof = (root / "PROOF-REVISION").read_text().strip()
    if not re.fullmatch(r"[a-f0-9]{40}", proof):
        raise SystemExit("invalid proof revision")
    url = "https://github.com/meteosimaji/lower-bounds-for-unlayered-bounded-depth-linear-circuits/tree/"
    tex = (root / "paper/paper.tex").read_text()
    if (set(re.findall(re.escape(url) + r"([^/}]+)", tex)) != {proof}
            or url + proof + "/lean}" not in tex or url + proof + "}" not in tex
            or version not in tex):
        raise SystemExit("the manuscript must cite the exact version and proof commit")
    # A full checkout also contains the proof snapshot. Archives and shallow
    # clones can still be checked from their own manifests.
    if (root / ".git").exists():
        def git(*args):
            return subprocess.check_output(["git", "-C", str(root), *args])
        if git("rev-parse", "--is-shallow-repository").strip() == b"false":
            git("merge-base", "--is-ancestor", proof, "HEAD")
            pinned = git("show", f"{proof}:SHA256SUMS").decode().splitlines()
            def inputs(lines):
                files = (line.split("  ", 1) for line in lines)
                return {path: digest for digest, path in files
                        if (path.startswith(("lean/", "scripts/")) or path == "VERSION")
                        and path != "scripts/paper_references.py"}
            if inputs(pinned) != inputs(entries_raw):
                raise SystemExit("proof inputs differ from the cited commit")
            print("verified the proof commit and its input manifest")
actual = {p.stem for p in (root / "lean").glob("*.lean")}
if actual != set(mods):
    raise SystemExit(f"unexpected Lean modules: missing={set(mods)-actual}, extra={actual-set(mods)}")
# Check all project imports are earlier in the ordered module list, and all
# non-Mathlib external imports are among the explicitly selected OAI roots.
oai = set((root / "scripts/oai-roots.txt").read_text().splitlines())
seen = set()
for m in mods:
    path = root / "lean" / f"{m}.lean"
    if f"lean/{m}.lean" not in entries:
        raise SystemExit(f"missing module hash: {m}")
    for name in re.findall(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(\S+)", path.read_text(), re.M):
        if name.startswith("Wire"):
            if name not in seen:
                raise SystemExit(f"missing or out-of-order import: {m} -> {name}")
        elif name.startswith("OAI."):
            if name not in oai:
                raise SystemExit(f"missing OAI root: {m} -> {name}")
        elif name != "Mathlib" and not name.startswith("Mathlib."):
            raise SystemExit(f"unexpected import: {m} -> {name}")
    seen.add(m)
print("source hashes and 285-module dependency order checked")
PY

mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd -P)
shopt -s dotglob nullglob
existing=("$WORK"/*)
[ "${#existing[@]}" -eq 0 ] || { echo "WORK must be empty: $WORK" >&2; exit 2; }
mkdir "$WORK/out" "$WORK/logs" "$WORK/tmp" "$WORK/cache"
export TMPDIR="$WORK/tmp"
export MATHLIB_CACHE_DIR="$WORK/cache/mathlib"
export XDG_CACHE_HOME="$WORK/cache/xdg"

cd "$ROOT/lean"
lean --version | tee "$WORK/logs/lean-version.log"
grep -q 'version 4\.34\.1,.*commit 5045d0056413266e57c625dcd7c365b10e377c52,' "$WORK/logs/lean-version.log"

if [[ $# -eq 2 ]]; then
  BASE=$2
  python3 - "$ROOT/scripts/oai-roots.txt" "$BASE" <<'PYTHON'
import os
import sys
from pathlib import Path

dirs = [Path(d) for d in sys.argv[2].split(os.pathsep)]
for d in dirs:
    if not d.is_absolute() or any(d.glob("Wire*.olean")):
        raise SystemExit(f"expected absolute dependency-only search path, found {d}")
for name in ["Mathlib", *Path(sys.argv[1]).read_text().splitlines()]:
    path = Path(*name.split(".")).with_suffix(".olean")
    if not any((d / path).is_file() for d in dirs):
        raise SystemExit(f"missing prebuilt dependency: {name}")
print("Reusing caller-supplied dependencies. This mode does not verify their source revisions.")
PYTHON
else
mkdir "$WORK/base"
# Copies of the exact lockfile and toolchain live in the fresh base workspace.
cp "$ROOT/lean/lean-toolchain" "$ROOT/lean/lakefile.toml" \
   "$ROOT/lean/lake-manifest.json" "$WORK/base/"
cd "$WORK/base"
lake exe cache get 2>&1 | tee "$WORK/logs/mathlib-cache.log"
# Some upstream files import Mathlib (the root module), not just submodules.
lake build Mathlib 2>&1 | tee "$WORK/logs/mathlib-build.log"
cmp "$ROOT/lean/lake-manifest.json" "$WORK/base/lake-manifest.json"
python3 - "$WORK/base" <<'PY'
from pathlib import Path
import json
import subprocess
import sys

base = Path(sys.argv[1])
lock = json.loads((base / "lake-manifest.json").read_text())
for p in lock["packages"]:
    checkout = base / lock["packagesDir"] / p["name"]
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if head != p["rev"]:
        raise SystemExit(f"dependency revision mismatch: {checkout}: {head}")
print("all nine Mathlib workspace revisions checked")
PY
BASE=$(lake env printenv LEAN_PATH)

OAI_REV=3344da59991ed94f9ba711217b29c1d760badfa6
FPT_REV=770940ddf9878cf61952ed53d910b92bca841838
LEMMATA_REV=a2dd430f283febd755a6ee6932d0b0fdabfb330c
fetch() {  # fresh checkout <dir> <url> <rev> [sparse path]
  git init -q "$1"
  git -C "$1" remote add origin "$2"
  if [ -n "${4:-}" ]; then
    git -C "$1" config core.sparseCheckout true
    printf '%s\n' "$4" > "$1/.git/info/sparse-checkout"
  fi
  git -C "$1" fetch -q --depth 1 origin "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  [ "$(git -C "$1" rev-parse HEAD)" = "$3" ]
}
fetch "$WORK/oai" https://github.com/openai/math.git "$OAI_REV" "/lean/"
fetch "$WORK/fpt" https://github.com/harfe/fixed-point-theorems-lean4.git "$FPT_REV"
fetch "$WORK/lemmata" https://github.com/ZIB-IOL/lemmata.git "$LEMMATA_REV"
git -C "$WORK/fpt" apply --check "$WORK/oai/lean/patches/fixed-point-theorems-lean4341.patch"
git -C "$WORK/fpt" apply "$WORK/oai/lean/patches/fixed-point-theorems-lean4341.patch"
git -C "$WORK/lemmata" apply --check "$WORK/oai/lean/patches/lemmata-lean4341.patch"
git -C "$WORK/lemmata" apply "$WORK/oai/lean/patches/lemmata-lean4341.patch"

oai_roots=()
while IFS= read -r m; do
  [[ "$m" =~ ^OAI\.[[:alnum:]_.]+$ ]] || { echo "invalid upstream root: $m" >&2; exit 1; }
  oai_roots+=("$m")
done < "$ROOT/scripts/oai-roots.txt"
python3 "$ROOT/scripts/build_oai_closure.py" --oai "$WORK/oai/lean" --fpt "$WORK/fpt" \
  --lemmata "$WORK/lemmata/lean" --base-path "$BASE" --out "$WORK/oai-out" --jobs "$JOBS" \
  "${oai_roots[@]}" 2>&1 | tee "$WORK/logs/oai-build.log"

BASE="$BASE:$WORK/oai-out"
fi

export LEAN_PATH="$WORK/out:$BASE"
count=0
while IFS= read -r m; do
  echo "== $m"
  lean --root="$ROOT/lean" --trust=0 -DautoImplicit=false -DwarningAsError=true \
    -o "$WORK/out/$m.olean" "$ROOT/lean/$m.lean" 2>&1 | tee "$WORK/logs/$m.log"
  count=$((count + 1))
done < "$ROOT/scripts/modules.txt"
[ "$count" -eq 285 ]
audit=("$ROOT/lean" "$ROOT/scripts/modules.txt" "$WORK/logs")
if [[ "$MODE" == article ]]; then
  python3 "$ROOT/scripts/paper_references.py" "$ROOT/paper/paper.tex" \
    "$ROOT/scripts/modules.txt" "$WORK/tmp/PaperReferences.lean"
  lean --root="$WORK/tmp" --trust=0 -DautoImplicit=false -DwarningAsError=true \
    "$WORK/tmp/PaperReferences.lean" 2>&1 | tee "$WORK/logs/PaperReferences.log"
  audit+=("$WORK/tmp/PaperReferences.lean")
fi
python3 "$ROOT/scripts/verify_axioms.py" "${audit[@]}" 2>&1 | tee "$WORK/logs/axiom-audit.log"
printf 'PASS: %d strict Lean module builds and complete declared-axiom audit. Logs: %s\n' "$count" "$WORK/logs"
