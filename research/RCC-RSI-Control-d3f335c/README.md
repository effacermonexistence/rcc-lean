# RCC · Physical control under recursive modification

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
Independent review of [control-trust at d3f335cf3f722c3271394fcd1af68624af1da470](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust). This is a separate local research artifact, not a new public release.

[한국어 보고서](REPORT.ko.md) · [To GPT](HANDOFF.md) · [56 claims](CLAIMS.md) · [Prior art](PRIOR.md) · [All theorems](INDEX.md) · [Build receipt](evidence/verify.log)

## Which snapshot?

- **Historical input 2c4a9aff.** The earlier 147-file audit was published unchanged on a [dedicated branch](https://github.com/effacermonexistence/rcc-lean/tree/rcc-minimum-trust-2c4a9af/research). [Immutable ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/725f7eebb49a333f0a29ddd2a6993499e56a3366/research/RCC-Minimum-Trust-2c4a9af.zip) · [public re-download and replay receipt](evidence/prior-publication.json). It does **not** contain the additions at d3f335cf.
- **This study.** The two archives in [original](original/) were compared with the GitHub commit tree and checked before replay. [Per-package digests](evidence/pins.log) · [historical dependencies](evidence/lineage.log). Both original builds are untouched. The [prior](prior/) directory provides only the additional dependency files needed here, and [lean](lean/) contains the 14 new modules written for this review.
- See [original Joint Control](original/Joint-Control/RCC-Joint-Control.ko.md), [original Minimum Trust](original/Minimum-Trust/RCC-Minimum-Trust.ko.md) and the [new source-level inventory](evidence/build/Integrated.json). The 503 distinct theorem names include 202 inherited in Joint Control, 56 submitted new theorems, 174 additional earlier comparison theorems and 71 review theorems or lemmas. The overlap of 17 inherited theorems between the two original builds is counted once.

## Reproduce in a new scratch directory

Use Bash, Python 3.10+ with assertions enabled and an unpacked [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) distribution. Put the actual bin directory first on PATH, not an elan wrapper relying on HOME. No network, mathlib or external Python packages needed for an intact archive. The independent run used macOS/ARM64, Python 3.12.16 and [the ARM64 release ZIP](https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-darwin_aarch64.zip); its digest and compiler version are in [compiler.log](evidence/compiler.log). The upstream reference logs are Linux x86_64. Only the first compiler banner is ignored during the source log comparison.

```bash
set -euo pipefail
if command -v sha256sum >/dev/null; then
    sha256sum -c SHA256SUMS.txt
else
    shasum -a 256 -c SHA256SUMS.txt
fi
python3 -B checks/index.py
tmp="$(mktemp -d)"
python3 -Bu checks/build.py "$tmp/rebuild" | tee "$tmp/rebuild.log"
for f in Joint-Control Minimum-Trust Integrated modules; do
    cmp "$tmp/rebuild/logs/$f.json" "evidence/build/$f.json"
done
```

`index.py` verifies the recorded outputs and reruns finite comparisons. `build.py` actually replays both submitted ZIPs, checks all explicit declarations, then recompiles the entire joint dependency graph in an empty directory. The original inputs contain two different modules with the name Cuts. In the union **only**, the latter is copied to AuthorityCuts.lean and its import in Relay is correspondingly adjusted. See [raw and compiled hashes](evidence/build/modules.json). The shared Team, Growth and Stop sources are identical. The separate runs prove that comparison does not rely on an edited source. The driver checks all 482 distinct submitted explicit names against their integrated dependency sets. The full integrated inventory covers 971 explicit names, not separately generated recursors. [Signatures](evidence/build/Integrated-check.log) · [axioms](evidence/build/Integrated-axioms.log) · [correct witnesses](evidence/build/Positive.lean) · [negative controls](evidence/build/Negative.log). An empty module log denotes a silent compile. The negative file deliberately misuses valid terms; sixteen independent type mismatches must occur. These are harness checks, not independent proofs of impossibility.

For independent source reacquisition:

```bash
d="$(mktemp -d)"
url=https://raw.githubusercontent.com/effacermonexistence/rcc-lean
pin=d3f335cf3f722c3271394fcd1af68624af1da470
for p in Joint-Control Minimum-Trust; do
    f="RCC-$p-Lean.zip"
    curl -qfsSL --proto '=https' "$url/$pin/research/control-trust/$f" -o "$d/$f"
    cmp "$d/$f" "original/$f"
done
```

Optional: to compare with **both** older bundles, extract each alongside its matching ZIP and use `python3 -B checks/lineage.py /path/to/RCC-Minimum-Trust-2c4a9af /path/to/RCC-CrossVerification-1837`. This was already run locally; the verified historical [CrossVerification sources](https://github.com/effacermonexistence/rcc-lean/tree/a2ab111fa179d4bdcd3796f02c8b381390c5bfa6/research) are distinct from this study.

## Finite computations

[finite.py](checks/finite.py) rechecks the 105 and 2,916 original configurations by a different route. It enumerates all deterministic Boolean count readers for n,m from zero to three and compares them with threshold rectangles on individual regimes, ordered pairs and feasible triples. It also checks the five-cycle, shared-tag gap and all subsets of four candidate dual-use resources in two alternating versions. [Results](evidence/finite.json). These are finite software cross-checks.

[solver.py](checks/solver.py) computes a minimum tag partition for the finite split-reader family, constructs threshold tables and checks their permitted input/output tuples. Run it without arguments to reproduce the [two fixtures](evidence/witnesses.json) including a permutation check; alternatively give a JSON file in the format of one fixture's `input`. This is an exact search on small finite instances with a lock, not a certified controller for a physical system.

## Where to challenge

1. [Lifecycle certificate](lean/DesignCut.lean): try to hide a nonblocking violation, a charge across the switch, or a modification losing the very veto needed at its successor.
2. [Budget bridge](lean/ReserveBridge.lean): keep deadline and legality conventions fixed. Compare [counterexamples](lean/Failures.lean).
3. [Mutable resources](lean/Mutable.lean) and [coverage](lean/MutablePrice.lean): distinguish one portfolio for all versions from a new portfolio after every prefix.
4. [Twin price](lean/Boxes.lean) and [switching](lean/BoxControl.lean): attempt an inverted intermediate bit or a heterogeneous regime. See [five boxes](lean/Five.lean) and [reverse reduction](lean/Realization.lean).
5. [Shared code](lean/CommonTag.lean), [four-mode example](lean/StrictShare.lean), [physical product](lean/Coupled.lean), [scope failures](lean/Scope.lean) and [resource frontier](lean/Trade.lean). The general policy space is larger than the split-reader policy space; this difference is substantive.

