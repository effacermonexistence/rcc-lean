# Reproduction and falsification

## 1. Inputs

Frozen research: [RCC v1.8.0 at 573500af](https://github.com/effacermonexistence/rcc-lean/tree/573500af82302f4cf9cb842994eca4438d4d2f4d), containing the v1.6 weighted proof and v1.7 transport. ZIP in [reference](reference/rcc-lean-1.8.0.zip); public asset SHA-256 `6d58de37ed7113e2468d3ff82089217006072f63d2019f52e6d397b31143c1ff`. The [previous private study](reference/earlier/README.md) is retained separately with its original checksums. It is **not** the independent file called `Selector.lean`.

Independent B: [archive](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/676d4979bf794ed618fec30f5908f994c685e5d6/selector-review/RCC-Selector-Lean.zip) · [report](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/676d4979bf794ed618fec30f5908f994c685e5d6/selector-review/RCC-Independent-Audit.ko.md), both from commit `676d4979bf794ed618fec30f5908f994c685e5d6`. [Actual download digests](evidence/frozen.txt). All seven ZIP members were examined. The six embedded checksums matched, including the standalone Korean report. The original compiler source is [here](original/Selector.lean); the ZIP and standalone report remain unmodified. The two supplied digests verify byte identity to the named files, not authorship or publication priority.

Run commands from this package root. Use Python 3.9+ **with assertions enabled**. Local reads suffice for inventory and the 4.19 replay with Lean installed. Use an empty folder for any fresh download:

~~~sh
# macOS; on Linux use sha256sum --strict -c SHA256SUMS.txt
shasum -a 256 -c SHA256SUMS.txt
python3 -B checks/package_inventory.py
# Optional network re-download to separate files
python3 -B checks/obtain.py "$(mktemp -d)"
~~~

## 2. Lean 4.19.0

With the 4.19.0 toolchain active and visible on PATH:

~~~sh
tmp="$(mktemp -d)"
lean --version
python3 -B checks/check419.py "$tmp/419"
python3 -B checks/literal.py
python3 -B checks/A-ATTACK0.py
python3 -B checks/B-PRIOR0.py
python3 -B checks/B-PRIOR1.py
~~~

The runner uses a fresh working tree and temporary home, runs the original `verify.sh` and `check.py`, then recompiles the independent module and the transitive stock imports. It checks the original log from the **second line onward**: the Linux and macOS compiler platform identifiers differ. The earlier private selector is compiled under filename `AuditSelect.lean` and its decoder imports that module; its namespace is unchanged. This prevents shadowing the independent `Selector.lean`, which remains byte-identical. It builds the new bridges and separation in that common environment. The C emission and sample use distinct entry points. This is evidence that executable terms were generated, not a proof of the optimizing compiler.

- [Unmodified verifier output](evidence/verifiedB.log) · [Second build](evidence/lean419/build.txt) · [Original negative controls](evidence/lean419/original.log) · [Additional rejections](evidence/lean419/counter.log) · [Digit probe](evidence/lean419/Probes.log).
- [Axiom inventory](evidence/lean419/theorems.json) and [raw joint output](evidence/lean419/Index419.log). 90 source-named B declarations including 41 theorems; 92 audit declarations including 62 theorems at 4.19. The axiom command follows transitive dependencies. The inventory counts explicit top-level definitions, structures, abbreviations and theorems; it does not count generated recursors separately. Source scans and dependencies found no unverified axioms or proof holes.
- The original arithmetic negatives check first cut 5 instead of 4 and decoded rank 6 instead of 7. Additional controls force a failed reserve and failed online feasibility to typecheck as positive claims, and repeat one arithmetic rejection. These are regression tests, not a consistency proof. [Independent integer checks](evidence/literal.json) · [Extensions](evidence/extensions.txt).
- Practical limitation: the tests do not run the third-block exhaustive demo search. Its trial count is calculated from the interval cardinalities. Integer exactness is separate from throughput.

## 3. Lean 4.37.1 / Mathlib

[Actual clean-build receipt](evidence/lean437/build.txt) · [Joint declaration index](evidence/lean437/theorems437.json) · [Final signatures](evidence/lean437/EndToEnd.log). Compiler 6be762c4573d, Apple ARM. We compiled the released scalar and packet proof bodies, the corrected port of the **unchanged algorithms**, and the full new proofs against the grouped library dependencies. The initial failed direct port is deliberately preserved as [a rejected build](evidence/port-first.log); do not import any of its diagnostics as successful dependencies. Lean 4.37.1 needed the seed simplifier to unfold `H` explicitly, and the demo monotonicity proof did not need `dsimp`. [The adapter](checks/port.py) applies just those two tactic edits plus module headers and import redirection. The raw archive has not been patched. Some compatibility modules have warnings (including deprecated tactics); the final three analytic modules, independent port and joint import passed without warnings. The two empty Mathlib module logs denote silent exit 0; see the status lines in the build receipt.

**Library boundary.** Local compilation used all eight grouped HeightPrelude/Layer roots checked against the released digests, 3,905 public cache objects and the two hash-checked supplemental Mathlib modules. Matveev revision `75e0bc940574298e3fdd1cf77934328d544fe1ee`, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. This includes a fresh compilation of `VerifiedRate`, not a fresh proof build of the third-party Matveev library. Two local 4.37.1 builds yielded identical successful module logs and joint dependency inventories. The original 4.19 file was separately reproduced; compilation of its 4.37 port is not substituted for that check.

**Portable native alternative** (not rerun here): in an isolated machine with the pinned 4.37.1 toolchain, Git and Lake, build the actual library using the [upstream procedure](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/BUILD.md). For example after obtaining the pinned Matveev project and its dependencies:

~~~sh
# Set MATVEEV_DIR to the pinned project checkout, with a matching lean-toolchain.
test "$(git -C "$MATVEEV_DIR" rev-parse HEAD)" = 75e0bc940574298e3fdd1cf77934328d544fe1ee
(cd "$MATVEEV_DIR" && lake exe cache get && lake build Matveev.StatementCheck \
  Mathlib.Analysis.PSeries Mathlib.Analysis.SpecialFunctions.Log.Base)
export LEAN_PATH="$(cd "$MATVEEV_DIR" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')"
export PATH="$(cd "$MATVEEV_DIR" && dirname "$(lake env which lean)"):$PATH"
tmp="$(mktemp -d)"
python3 -B checks/check437.py "$tmp/437"
~~~

The runner verifies the 409-file release manifest before assembly. Without `--grouped` it selects the public native assembly, i.e. `Matveev.StatementCheck` instead of `Layer6`, with the matching released source digest. If the historical grouped build is available, point `GROUP_DIR` to the eight pinned public modules, `MATH_DIR` to the specified Mathlib checkout, `MATH_ARTS` to the corresponding compiler module mapping, `LEAN_PATH` to those roots and the unpacked cache, and append `--grouped`. The package does not redistribute compilers, dependencies, absolute account paths or credentials. No Git push or CI trigger is required.

## 4. How to read the checks

The [merged index](evidence/INDEX.json) carries per-toolchain file hashes, source positions and exact dependency lists. 170 names occur in both inventories, with 39 changed dependency sets (including 23 from B). Their union has 200 names: 90 from B and 110 from this work, of which 41 and 77 are theorem declarations respectively. Never add the two compiler counts as independent theorems. Dependencies in the final inventories are subsets of `propext`, `Classical.choice` and `Quot.sound`. `Classical.choice` recorded on proof-carrying data is not itself a runtime input. Conversely no axiom listing proves that arbitrary user functions are computable. The finite encoding formulas, [C emission](evidence/lean419/emit.txt), and [actual prefix check](evidence/lean419/Probes.log) supply the complementary evidence.

Tests to challenge: (i) find equal record prefixes producing different required digits in the same full model; (ii) break the virtual-row bound without changing the numerator or using an invalid box; (iii) find monotone surplus and unbounded $W_h/K_h$; (iv) for the new run inequality show an unbounded ratio to $K_h+\sqrt{K_h}B$ **without** violating cumulative monotonicity; (v) disprove a sharp-order preview assertion under the same clock and state accounting. Counterexamples that remove access to future source digits, supply free private side information, change full branching or loosen deadlines test a different model.

Earlier work remains intact. No new public release, issue, external review request, push or contact was made. The three independent AI assignments covered arithmetic/complexity, weighted converse/counterexamples and computability/prior art. Cross-reading was subsequent; the primary compiler runs and synthetic joint audit were performed separately. Agreement is not an extra proof. Full priority, a formally verified Turing-machine translation, sharp constants and unrestricted computation-aware tradeoffs remain open.
