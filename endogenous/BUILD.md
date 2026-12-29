# Reproducing RCC v1.7.0

Verify the tag's SHA256SUMS.txt first, working from the repository root. Python 3.9 or newer, no optimization (-O disables assertions). No inference service or API credential. Prior study decisions are replayed from disk. The stock and analytic proof jobs are different.

## Stock core · 4.19.0

~~~sh
git clone --depth 1 --branch v1.7.0 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
sha256sum -c SHA256SUMS.txt    # on macOS: shasum -a 256 -c SHA256SUMS.txt
lean --version
python3 -B verify.py --export-audit ../new-audit17
python3 -B endogenous/examples.py
~~~

Use an unused export destination. A clean build compiles the previous 79 modules and all 13 additions in a new temporary directory. It checks 634 public declarations (536 inherited and 98 additions), exact printed types, source locations and hashes, direct imports, the axiom reports, project dependency closure and theorem back edges. There are 132 axiom-free declarations in that inventory. The whitelisted dependencies are propext, Classical.choice and Quot.sound. [Reports](evidence/axioms.json) · [graph](evidence/graph.json) · [historical dependencies actually used](evidence/legacy.json) · [checker](check.py) · [stock run](evidence/verification.txt).

The checker requires 104 rejection controls including 18 new witness/negation pairs. [Inputs](controls.json) · [rejections](evidence/rejections.json). Counting lemmas is not counting independent findings. The new finite computations use direct truth-table enumeration, forward and backward coding, probe search and a queue simulation; no model is called. The 486 source cases include repeated targets and two initial budget choices with a slack wire; they are sanity checks, not an exhaustive study of every code structure.

## Joint analytic target · 4.37.1

Use Linux with Git, Bash, Python, elan and network access for the initial build. The pinned toolchain is given in [nairne/lean-toolchain](../nairne/lean-toolchain). Allow several GB and enough time for library acquisition and compilation. The full dependency build is not bundled. From the checkout root:

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
(cd nairne && sha256sum -c SHA256SUMS)
RCC17_JOINT=1 bash nairne/check.sh
~~~

This entry point retains the original Nairne check and reuses its trusted compiler/library setup. It writes build products in the checkout; use a disposable checkout. With an already prepared project, set MATVEEV_DIR to the absolute path of the pinned checkout. The existing supplement workflow also runs the joint check for this repository. The [stock workflow](../.github/workflows/verify.yml) alone is **not** the analytic proof. The [4.37.1 workflow](../.github/workflows/nairne.yml) retains its historical name.

The pinned upstream is [Matveev, revision 75e0bc9](https://github.com/jcobosmeta/lean-matveev-theorem/tree/75e0bc940574298e3fdd1cf77934328d544fe1ee). The script checks that revision and uses Lake to build Matveev.StatementCheck. For a standalone run from that dependency directory with its library path initialized, after a successful build, use:

~~~sh
lake env python3 -I -B /absolute/path/to/rcc-lean/endogenous/joint.py "$(lake env which lean)"
~~~

The wrapper uses a fresh directory and the prepared LEAN_PATH. Use absolute library paths (as in the primary command). [joint.py](joint.py) rebuilds the 1.6 elementary core via the unchanged [assembly procedure](../rate/prepare.py), the Numeric and Series modules and the analytic theorem. In the native build it imports Matveev.StatementCheck directly instead of the grouped Layer6. It groups TreeSlots, EClasses, EWire, ECoherent, EOriginCost and EPayment as Transfer17; only local imports and audit print lines are removed for this group. It then compiles [Joint.lean](Joint.lean) and audits the exact four result names. Success requires:

~~~text
PASS: RCC17 closed origin and delivery laws
~~~

The [local 4.37.1 transcript](evidence/analytic.txt) instead uses the previously built grouped Matveev objects, whose public olean digests were checked against [v1.6](../rate/evidence/analytic.json). The RCC source, including the old analytic result, is re-elaborated. The different VerifiedRate source digest in the native Linux route is expected **only** for the import substitution. Both routes check the dependency and the final axiom sets. See [input receipt](evidence/joint.json) and the attached Linux transcript on the release. No combined count conflates duplicated proofs across toolchains. No claim that the stock dependency graph lists all Mathlib internals. Lean's transitive axiom inspection on the analytic targets includes imported dependencies; compiled libraries, the kernel and their provenance remain trust assumptions.

To regenerate the English PDF use `cd paper && tectonic --untrusted endogenous.tex`. Container metadata need not be byte-identical. The release archive has a manifest of its own. A checksum checks identity, not authorship, mathematical priority or deployed behavior.
