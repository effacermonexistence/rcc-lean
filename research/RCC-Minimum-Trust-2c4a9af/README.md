# RCC · Minimum trust for effective intervention

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
Independent mathematical study · 2026-12-29 · Local review copy, not a new release

[한국어 연구 보고서](REPORT.ko.md) · [English paper](Paper.pdf) · [TeX](Paper.tex) · [Assumptions and counterexamples](AUDIT.md) · [Reductions and originality](ORIGINALITY.md) · [Theorem index](INDEX.md)

The distinction is between **a reliable individual** and **a restriction on collective failure**. The first is not universally necessary. With persistent stop authority, a behavior indistinguishable from normal execution through the entire deadline must be excluded. Effects must actually be constrained; a displayed stop flag alone is not a certificate.

## Review path

| Question | Entry point |
|---|---|
| Did the original theorem pass independently? | [Release input](original/RCC-Safety-Design-Lean.zip), [original note](original/RCC-Safety-Design.ko.md), [input hashes](evidence/inputs.log), [replay](evidence/replay.log) |
| Does the contract by itself imply a real halt? | [Paper compliance counterexample](lean/Challenge.lean), [one-way projection](lean/TransferProof.lean) |
| What is necessary and sufficient in a specified distributed plant? | [Execution and certificate](lean/JointTrust.lean), [local policy, probes and labels](lean/SeparationCost.lean), [authority, Team and variable resources](lean/Connections.lean) |
| Can every device miss the same stop? | [Two-step independent latches](lean/Omissions.lean) |
| What if people do not notice or issue a command? | [First intervention](lean/HumanDecision.lean) |
| What do extra votes or shared machinery buy? | [Physical response](lean/Panel.lean), [correlated masks](lean/Correlation.lean) |
| What is the exact price of supporting multiple regimes? | [Packing](lean/Packing.lean), [common rule](lean/Regimes.lean), [extremal cases](lean/Optimal.lean) |
| Can an adaptive interrogation do better? | [Feedback converse](lean/Adaptive.lean), [counterexample and synchronized growth](lean/BoundaryCases.lean) |
| What resources suffice over the whole lifetime? | [Exact drain model](lean/Drain.lean), [static frontier](lean/Front.lean), [combined theorem](lean/TransferProof.lean) |

Read `Trust.Feedback.price` with `Changing.integrated`. Do not treat a regime label as an oracle for the current desired action. Read `Asymmetry.adaptive` before generalizing the feedback converse. A general plant's evolution is not the same as a binary panel with reset epochs.

## Provenance

- [Pinned input](https://github.com/effacermonexistence/rcc-lean/tree/2c4a9affe6d3a5ae35289239a1b33fde75b56a94/safety-design) was acquired through authenticated GitHub tree and zipball reads. The [standalone ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/2c4a9affe6d3a5ae35289239a1b33fde75b56a94/safety-design/RCC-Safety-Design-Lean.zip) was also downloaded separately and compared. All 41 files are preserved in `original/`. The ZIP has 38 members; README, the ZIP itself and its outer checksum are outside. SHA-256: `69be04b88b45e035def5afdbfe1fcb91277649adc82d6192390f968a0a556ef3`. [Git tree receipt](evidence/tree.json) · [commit](evidence/commit.json).
- `reference/` contains five unchanged [earlier observer sources](https://github.com/effacermonexistence/rcc-lean/tree/9a750ac6af178bf71beda831a903d22b804ea419/research/lua-observers) (Causal, Gate, Examples, Coalition, Succession) and two prior local review modules (Fusion and Mixed), sourced from the earlier RCC-Observers-Review-9a750ac study. The original Team and Growth modules are byte-identical to their counterparts there. This is why no second copy of those two modules is needed. [Reference digests](reference/SHA256SUMS).
- `lean/` contains only this investigation's extensions, not upstream results. No branch, release, tag or product has been changed. No data in the supplied sample CSV files establish the safety of real devices or AI models. No new model inference experiment was used as proof.
- The first clean replay driver attempted Challenge before its import Omissions; correcting the driver order and rebuilding from a new empty directory resolved it. The historical source files did not change. [Final build](evidence/build.log) and [full axiom output](evidence/proofs/Everything.log) are fresh results, not copied original assertions.

## Reproduce locally

Use a real [Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0), Python 3.10+ (3.12.16 tested), Bash and standard hash utilities. No mathlib or third-party Python packages needed. Put the real Lean bin directory first in PATH, not a toolchain shim needing the existing user's HOME. The original scripts use `int.bit_count`, hence the Python version. Here the host was Apple ARM64, Lean commit 6caaee842e94. [Compiler receipt](evidence/compiler.log) records the digest of [this platform's tool archive](https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-darwin_aarch64.zip), not a hash for Linux. Linux was the source log's platform.

From the unpacked review directory:

```bash
set -euo pipefail
if command -v sha256sum >/dev/null; then
  sha256sum -c SHA256SUMS.txt
else
  shasum -a 256 -c SHA256SUMS.txt
fi
python3 -B checks/receipt.py
tmp="$(mktemp -d)"
python3 -Bu checks/verify.py "$tmp/replay" | tee "$tmp/build.log"
cmp "$tmp/replay/logs/INDEX.json" evidence/proofs/INDEX.json
cmp "$tmp/replay/logs/modules.json" evidence/proofs/modules.json
```

The first check validates recorded evidence and reruns the independent finite experiments. The second command series **actually recompiles** the package in a fresh directory. It runs each unmodified original check, compares the replay after the compiler banner, builds 24 original modules (including Audit), seven comparison modules and 16 new modules with warnings treated as errors, then runs both declaration audits and controls. Supplying an already existing target directory is refused. Tectonic is optional for rebuilding `Paper.tex` into a new output folder.

To fetch a separate unmodified original for comparison, not needed offline:

```bash
dir="$(mktemp -d)"
base=https://raw.githubusercontent.com/effacermonexistence/rcc-lean
rev=2c4a9affe6d3a5ae35289239a1b33fde75b56a94
curl -qfsSL --proto '=https' "$base/$rev/safety-design/RCC-Safety-Design-Lean.zip" -o "$dir/input.zip"
cmp "$dir/input.zip" original/RCC-Safety-Design-Lean.zip
```

## Falsify and inspect

- [Every explicitly named item](evidence/proofs/INDEX.json), [statements](evidence/proofs/Statements.log), [module hashes](evidence/proofs/modules.json), [paired positive](evidence/proofs/Positive.lean) and [incorrect inversions](evidence/proofs/Negative.lean). The latter must fail with twelve named type mismatches. The other seven controls are inside the original script suite. Empty per-module logs mean Lean had no messages. Kernel-generated auxiliaries are not separately counted.
- [Finite checks](checks/finite.py) and [results](evidence/finite.json): rederive 1,200 original and 2,800 generalized maximum times, enumerate response-driven schedulers and their transcripts for the listed small dimensions, independently optimize regime partitions by raw support intersection, compare time-varying queue prefixes with suffix bounds and test first-call consistency on a two-step horizon. Finite checks are implementation cross-checks, not substitutes for proofs.
- [Constructive restricted solver](checks/synthesize.py) and [results](evidence/construct.json): greedily select cut points and disjoint interval witnesses. Each regime receives a tag for its cut point. Cycle through the routes in the first C slots and count ones. This is reference code, not verified production control software. Storage for tag mapping, counters and trusted signaling is separate from the route scheduler's k states.
- To challenge the model, try a common physical path of length D with all hypotheses of `Trust.Goal.Holds`, a causal finite-state probe separating both worlds at the cap boundary, or a feasible common table with fewer tags than a disjoint family. A different support class, extra clock, moving tag within a batch, or omitted effect is a change to the experiment, often an important one. Report it as such. Historical priority requires separate evidence.

