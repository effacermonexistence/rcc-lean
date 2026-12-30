# Causal service while information arrives

Ben Bae · Lua (AI collaborator) · Omar AGI. Local, unpublished mathematical study.

[Korean report and formula](REPORT.ko.md) · [Index](INDEX.md) · [Build](evidence/build.log) · [Numerical checks](evidence/finite.json)

One of N distinct lanes has B units of pending work. One pulse either serves one lane for free or all lanes for one unit of irreversible loss, with common budget H. Service saturates at zero. The hidden world stops accumulating costs on completion. The controller observes only the tick/bit history of a fixed binary revelation tree. Bits are reliable, forks consume no ticks and service cannot change the revelation path.

- **Execution:** every policy is a function of previously observed events. protectiveness uses Drain.Code.useful, the predecessor's successful physical prefix condition. An uninformative terminal fork models several indistinguishable lanes. Equivalent recursive choices are proved in Tree.physical.
- **Normal form:** swap and leading move a shared pulse before the next private pulse by displacing that private action down each continuation. The uniform loss cap is essential. After trimming min(B,H) initial ticks on each path without dropping observations, each tip requires max(B-H,0) private services. Debt is additive at forks and decreases by one, saturating at zero, at ticks. Distinct tips ensure each private tick can lower debt by at most one; settle finds a productive choice. See Debt and CutsR.
- **Reduction:** after normalizing, make one left vertex per required unit at each tip and one right vertex per service tick. A unit can use any tick on its root path. This is a matching problem. Copies of a tip share their neighborhood, so a worst deficiency cut may take all its copies or none. The direct Lean cut proof does not need a matching library. Compare [Hall formalization](https://arxiv.org/abs/2101.00127) and [observation-based games](https://arxiv.org/pdf/0706.2619). For a delayed single signal, the sum of positive-part group deficits is minimized by integer balancing, an ordinary convexity argument. The contribution here is the particular reduction, sharp timing tests and formalized combination. No historical priority is asserted.
- **Scope:** fixed deterministic revelation, not channel authentication or safe deployment. Delay.exactCode optimizes over up to K nonempty groups of identical-cost lanes represented by their sizes. Group order is immaterial for equal loads. The three-bit example concerns a particular balanced schedule, not an optimum over all possible timing designs. The closed displayed formula follows from the equivalent Lean list bill. Check Results for the strict thresholds.

The prior RCC-RSI-Quiescence.zip has SHA-256 66e8cbd07a6b1e0c1275dd248d0bcc115710cbd5eef2690d82ca6cb383284c24. Its 50 modules are included unchanged and indexed in evidence/inputs.json. Compilation on macOS ARM64, Lean 4.19.0, 7 new modules, 55 new named theorem/lemma declarations, 762 explicit names including dependencies, 21 accepted terms and 21 inverted types rejected. The transitive axiom report permits only standard Lean axioms. No independent Linux run. Empty logs reflect silent compilation.

Use actual Lean 4.19.0 bin first on PATH, Python 3.12 and a fresh directory:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
t="$(mktemp -d)"
python3 -Bu verify.py "$t/build"
cmp "$t/build/logs/INDEX.json" evidence/logs/INDEX.json
python3 -B finite.py > "$t/check.json"
cmp "$t/check.json" evidence/finite.json
```

The independent finite recursion considers every productive private or shared action before splitting. It evaluates partitions of up to five lanes, B=1..3, H=0..3 and 0..4 pre/post ticks, plus threshold searches on eight lanes. It tests the best code by enumerating shapes, not the formula's proof.

Staging note: after compiling lean/Results.lean the driver reuses the temporary Results.lean filename for a #check probe importing the built Results.olean. The source hash is in build.log and INDEX.json; evidence/logs/Results.lean is the generated probe, not the proof source. The original file under lean/ remains unchanged.
