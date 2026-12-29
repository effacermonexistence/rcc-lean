# Two builds, two proof boundaries

## A. Stock regression suite

From the release root use Lean 4.19.0 and Python 3.9+ with assertions enabled. Verify SHA256SUMS.txt, then run:

~~~sh
python3 -B verify.py --export-audit ../new-stock-audit
~~~

The destination must be new. This includes all earlier tests, 10 extra modules, 55 new public stock declarations, 12 further type-rejection pairs and two finite check scripts. The 536-entry stock inventory includes the **conditional** inequality, auxiliary lemmas and examples, not a full proof of the logarithmic input. This is the build run by the existing GitHub workflow. The offline replay of previous studies does not issue new model requests.

For the separate, optional binary shortening experiment run `python3 -B rate/extensions.py --four` from the root. This recomputes clique certificates for three and four deletions; compare [the recorded counts](evidence/extensions.txt). It is outside the stock theorem count and workflow. The 29-column upper certificate and the two-deletion checks are in the stock run.

## B. Closed analytic proof

The second toolchain is deliberately separate. The upstream Matveev formalization used here depends on Lean 4.37.1 and Mathlib v4.37.1, not the historical stock version. Need: the official Lean 4.37.1 distribution including Lake, curl, Git, Python 3.9+, sufficient free disk space for the toolchain, Mathlib artifacts and local builds, and initial access to the public dependencies. Use an empty working directory outside the checkout. No token, account or paid inference service is needed.

~~~sh
# Start in the RCC checkout with a matching native toolchain available.
src="$PWD"
tmp="$(mktemp -d)"
git clone https://github.com/jcobosmeta/lean-matveev-theorem "$tmp/Matveev"
cd "$tmp/Matveev"
git checkout --detach 75e0bc940574298e3fdd1cf77934328d544fe1ee
lean --version
# Resolve the package manifest and populate the corresponding trusted library cache.
# With elan, run this inside the dependency project, not at the old RCC toolchain.
lake exe cache get Matveev.StatementCheck
# Use the actual binary path, not a version-switching proxy.
python3 -B "$src/rate/reproduce.py" "$tmp/Matveev" "$tmp/full" \
    --lean "$(lean --print-prefix)/bin/lean"
~~~

Do not use optimized Python (-O). For an existing verified Mathlib artifact directory, use `--artifacts /path/to/lib/lean` once per dependency root instead of the default Lake paths. The script builds from an empty destination. It does not overwrite a previous proof. A different cache/OS may require adjustments to the dependency setup; the exact source and toolchain pins and conclusion must not change.

### How the recorded build was made

On macOS we used a disposable official Lean archive, the pinned source archive and exact manifest revisions. We built the Mathlib cache client, used the official cache's download mode for the 3,905 linked artifacts, and unpacked public oleans and interpreter artifacts locally. The routine for a direct Lean invocation on this host was a shell wrapper, not a rebuild of the upstream default target. [reproduce.py](reproduce.py) consolidates those steps after dependency acquisition. The recorded check compiled the target dependency closure, **not every independent theorem of the external repository**. Neither the external challenge stubs nor a theorem statement masquerading as an axiom are imports. The public inputs and logs document the actual scope.

[prepare.py](prepare.py) concatenates 11 stock source bodies into RateCore. It removes local import lines and repeated audit print commands and adds a module wrapper. Exactly one redundant `dsimp at mult` tactic from the historical Deadline source is removed because the new Lean version already reduced that expression. The original file remains unchanged.

[bundle.py](bundle.py) groups the 160 external source files needed by StatementCheck into a separate HeightPrelude module plus seven dependency layers to avoid repeated loading of Mathlib. It preserves the theorem bodies and adds section boundaries; it is not a byte-identical recreation of the upstream import environment. WeightedLength keeps its original import context. A [pinned manifest](upstream.json) records original source hashes and the assembled hashes. The dependency project is [jcobosmeta/lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem/tree/75e0bc940574298e3fdd1cf77934328d544fe1ee), Apache-2.0. Its authors and license are separate from RCC. Mathlib and the external libraries retain their own terms. The repository does not redistribute their compiled libraries.

The final module imports the analytic and elementary lanes together. [VerifiedRate](math/VerifiedRate.lean) applies the exact upstream theorem by name and type. No numerical approximation to the constant is supplied. The checked types include the real finite inequality, the common-budget/summable equivalence and the old zero-extra schedule. The expected axiom set is contained in propext, Classical.choice and Quot.sound. The stock graph covers the stock modules; it does not pretend to inventory every constant of Mathlib. Axioms for the final analytic conclusions are separately printed and checked. No result depends on a model's assessment of a proof.

### What a failure would look like

A missing dependency, failed tactic, unexpected axiom, altered source, version mismatch or failed negative control blocks a successful check. A substitution of a free spacing premise for the imported proof would leave only the stock conditional result. To challenge the actual mathematics check the schedule representation, observation time, feasible paths, integer normalization, the direction of the application of the logarithmic inequality, or the sum indices. To challenge priority give a prior theorem with the same admissible path class and the required quantifier and cost mapping.
