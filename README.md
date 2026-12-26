# Lower Bounds for Unlayered Bounded-Depth Linear Circuits

Ritsuki Kawada, National Institute of Technology, Gunma College, Japan

This is the Lean proof snapshot for manuscript version v1.0.0. The paper
cites this commit in its bibliography and in the index of Lean declarations.
The [module list](scripts/modules.txt) gives the build order. The last
module, [WireArticleAudit](lean/WireArticleAudit.lean), checks the axioms
of the results on character tables, support matrices and partial match.

## Reproduction

Use Bash, Git, Python 3 and elan on a local filesystem. From this directory run

```sh
WORK=/path/to/empty-directory JOBS=2 bash scripts/check.sh --proof-only
```

The script checks [SHA256SUMS](SHA256SUMS), the import order and pinned
dependencies, then builds all 285 modules with Lean 4.34.1 and
`--trust=0 -DautoImplicit=false -DwarningAsError=true`. The 1,217 axiom
reports may list only `propext`, `Classical.choice` and `Quot.sound`.
The default build uses [Mathlib and its lockfile](lean/lake-manifest.json)
and the [OpenAI Lean library](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)
with the two compatibility patches specified in [the build script](scripts/check.sh).
Allow space for the toolchain and compiled libraries.

With those dependencies already built, supply their absolute, dependency-only
Lean search path. This option trusts their revisions and recompiles all
285 project modules from source.

```sh
WORK=/path/to/another-empty-directory bash scripts/check.sh --proof-only --prebuilt "$DEPENDENCY_LEAN_PATH"
```

[VERSION](VERSION) identifies the manuscript version and
[SOURCE-REVISION](SOURCE-REVISION) records the source repository revision.
All project inputs needed for this check are included here. The
[license](lean/LICENSE) covers the code.
