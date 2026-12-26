# Lower Bounds for Unlayered Bounded-Depth Linear Circuits

Ritsuki Kawada · National Institute of Technology, Gunma College, Japan

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean proofs for v1.0.0](https://github.com/meteosimaji/lower-bounds-for-unlayered-bounded-depth-linear-circuits/tree/6534206c496312707a2e0242df3ecd23dcf52d3b/lean)

How much of a lower bound for layered linear circuits survives when
wires may skip levels? The paper gives a sharp answer for the spectral
price and applies it to Fourier matrices. It also gives lower bounds
for disjointness and partial match over arbitrary fields.

## Main results

Let $M$ be the matrix computed by a linear circuit of depth at most
$d\ge 2$ with $m$ inputs, $n$ outputs and $S$ wires. Over every field,
the spectral price $\Phi_d(M)$ satisfies

$$
d\Phi_d(M)\le S+(d-1)\min(m,n).
$$

The additive correction is optimal for every field, depth and pair of
dimensions. For a fixed assignment of levels, the correction can be
replaced by the sum of the ranks of the matrices of wires skipping
each interior level, with each rank capped at $\min(m,n)$. A single
partial permutation matrix admits equality examples for every
prescribed sequence of capped ranks.

For the character table of a finite abelian group of order $N$ over
an admissible field, write $E_d=(1+\sqrt{1+(d-1)^2})/d$. We obtain

$$
S\ge dN^{E_d}-(d-1)N.
$$

At depth two and $N\ge 2$, the stronger bound is $S\ge 2N^{E_2}-3N/4$.

If the product $QA$ has the support of disjointness on $b$ bits,
then $Q$ and $A$ together have at least $2(2.0002)^b$ nonzero entries
over any field. For an exact factorization of partial match on $n$
bits with half the bits specified, the product of the two mean degrees
is at least $2^{(\beta-o(1))n}$ with $\beta=0.09557529\ldots$.

## From the paper to the proofs

Appendix A links 139 declarations to their source lines. The links
use the [proof commit](https://github.com/meteosimaji/lower-bounds-for-unlayered-bounded-depth-linear-circuits/tree/6534206c496312707a2e0242df3ecd23dcf52d3b)
for the 135 declarations in this repository and the
[OpenAI library revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)
for the other four. [PROOF-REVISION](PROOF-REVISION) records the full
proof commit. The [v1.0.0 tag](https://github.com/meteosimaji/lower-bounds-for-unlayered-bounded-depth-linear-circuits/tree/v1.0.0)
contains the manuscript, the same Lean sources and the index checker.

## Reproducing the Lean checks

Install Bash, Git, Python 3 and [elan](https://github.com/leanprover/elan).
From the root of the v1.0.0 checkout, run

```sh
bash scripts/check.sh
```

The [script](scripts/check.sh) checks the [file hashes](SHA256SUMS) and
[module order](scripts/modules.txt), then builds the dependencies and
all 285 article modules with Lean 4.34.1. It uses
`--trust=0 -DautoImplicit=false -DwarningAsError=true`. The only
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The [audit](scripts/verify_axioms.py) checks 1,217 axiom reports
and separately checks the declarations in the index. The
[index checker](scripts/paper_references.py) verifies each cited
file and line against Lean's source locations.

The default build uses the [Mathlib lockfile](lean/lake-manifest.json)
and the OpenAI revision linked above, including its compatibility
patches for FixedPointTheorems and Lemmata. Allow space for the
toolchain and compiled libraries on a local filesystem. The work
directory defaults to `_build/` and must be empty or absent. To
choose another directory and set the number of parallel jobs for
the OpenAI dependencies, run

```sh
WORK=/path/to/new-directory JOBS=2 bash scripts/check.sh
```

If you already have compiled dependencies, you can supply an absolute
Lean search path containing only those dependencies. This mode trusts
their revisions and rebuilds all article modules and the index.

```sh
WORK=/path/to/another-new-directory bash scripts/check.sh --prebuilt "$DEPENDENCY_LEAN_PATH"
```

For the earlier proof commit alone, use `bash scripts/check.sh --proof-only`.

## Building the PDF

The [LaTeX source](paper/paper.tex) includes the figures and bibliography.
To build a separate copy with Tectonic 0.15.0, run

```sh
mkdir -p _build-paper
tectonic --keep-logs -o _build-paper paper/paper.tex
```

[VERSION](VERSION) identifies the manuscript version and
[SOURCE-REVISION](SOURCE-REVISION) records the source revision used
for the export. The [code license](lean/LICENSE) applies to the code.
