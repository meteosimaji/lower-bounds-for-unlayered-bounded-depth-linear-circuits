"""Require one permitted Lean axiom report for each source audit command."""
import re
import sys
from pathlib import Path

source_dir, modules_file, logs = map(Path, sys.argv[1:4])
allowed = {"propext", "Classical.choice", "Quot.sound"}
total = 0
with_axioms = 0
without_axioms = 0
report = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))\s*$",
    re.M,
)

def check(module, source, output):
    global total, with_axioms, without_axioms
    requested = re.findall(r"^\s*#print axioms\s+(\S+)", source, re.M)
    results = report.findall(output)
    if len(results) != len(requested):
        raise SystemExit(
            f"{module}: expected {len(requested)} axiom reports, got {len(results)}"
        )
    remaining = list(results)
    for name in requested:
        matching = [i for i, (actual, _, _) in enumerate(remaining)
                    if actual == name or actual.endswith("." + name)]
        if len(matching) != 1:
            raise SystemExit(f"{module}: missing or ambiguous axiom report: {name}")
        actual, axioms, no_axioms = remaining.pop(matching[0])
        observed = {part.strip() for part in axioms.split(",") if part.strip()}
        if observed - allowed:
            raise SystemExit(f"{module}: unexpected axioms in {actual}: {observed - allowed}")
        total += 1
        if no_axioms or not observed:
            without_axioms += 1
        else:
            with_axioms += 1
    if remaining:
        raise SystemExit(f"{module}: unmatched axiom reports")

for module in modules_file.read_text().splitlines():
    check(module, (source_dir / f"{module}.lean").read_text(), (logs / f"{module}.log").read_text())

if total != 1217:
    raise SystemExit(f"expected 1217 declared audit commands for this source set, got {total}")
print(f"checked {total} axiom reports ({with_axioms} nonempty, {without_axioms} empty); "
      "only propext, Classical.choice, Quot.sound permitted")

if len(sys.argv) == 5:
    extra = Path(sys.argv[4])
    before = total
    check(extra.stem, extra.read_text(), (logs / (extra.stem + ".log")).read_text())
    if not total > before:
        raise SystemExit("no Lean references checked")
    print(f"checked {total-before} distinct indexed declarations and their axioms after importing all modules")
