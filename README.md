# RCC Control Lab · independent audit and verified reference

Ben Bae · Lua (AI collaborator) · Omar AGI  
Research branch · no changes to the original branch or releases

**What this is.** An offline finite-game analyzer, not a model API wrapper. It computes the minimum fixed message width needed at each step for indefinite safety in a supplied finite game. It cannot establish that all relevant real behavior is in the input or that a safe policy makes progress.

**[Download the standalone HTML](lab/RCC-Control-Lab.html)** (choose Download raw file and open locally). No service, login or API key is required.

[한국어 검토 결과](REPORT.ko.md) · [Formal correspondence](THEORY.md) · [Adversarial study](independent/README.md) · [Browser audit](ui/README.ko.md) · [Related fault research](fault/REPORT.ko.md)

### Try an experiment

Download these JSON files and open them one at a time with **JSON 열기** in the standalone app. The public completion observation is identical in both hidden modes. Only sensor access or available repair actions change.

| Variant | Minimum bits per step | What changed |
|---|---:|---|
| [Selective repair](integration/models/repair-selective.json) | 1 | Pick left or right using the sensor |
| [Indistinguishable failures](integration/models/repair-aliased.json) | impossible | Both failures have the same sensor label |
| [Common repair](integration/models/repair-common.json) | 0 | One action now works for both |
| [Transition bottleneck](integration/models/repair-peak.json) | impossible | One missing path during the change |

The [six finite variants](integration/repair_game.py) are separate from the alternating infinite-time mathematical model. Ten additional [abstract OS-1 models](integration/models) compare exact branch reproduction, loss of decision context and optional holding. The [certificates](integration/certificates) contain both model and result. Source-level private fixtures are excluded. No operational OS-1 safety or automated physical correspondence is claimed.

### What changed

- Fixed stale result exposure during failed or delayed imports and ambiguity in sensor labels. The same five probes failed on both original layouts and passed after repair. [Final desktop and mobile run](ui/final/run.json), [desktop](ui/final/desktop-example-0.png), [mobile](ui/final/mobile-example-5.png).
- Fixed disconnected proof nodes after singleton pruning. The [four-state example](independent/orphan.json) reproduces the difference. No wrong finite-game price or policy was observed in 622,758 matched comparisons per build, including 615,752 enumerated small instances. This is bounded regression evidence, not a formal proof of the JS runtime.
- Added an independently executable Lean reference. [Correctness](proof/Algorithm.lean), [minimum alphabet and impossibility](proof/Minimum.lean), [pivot decomposition](proof/Partition.lean), [executable instances](proof/Execute.lean). [137 named declarations](evidence/lean/INDEX.json) include 36 inherited theorems and 43 additional theorems and lemmas, not a sum across overlapping ZIPs.
- Added an independent [receipt checker](check_result.py), [static menu adapter](independent/static.py), and [held-stop monitor](independent/stop.py) with [Lean proof](independent/StopReduction.lean). The default solver is a safety analyzer, not a liveness or physical attestation service. A resource refusal is not impossibility.
- Included [fault-envelope research](fault/README.md), [standalone math ZIP](integration/RCC-RSI-Fault-Invariant.zip), and [19/40/67 deadline replay](integration/deadlines.py). The latter is the specialized solver from [Cross-Authority](https://github.com/effacermonexistence/rcc-lean/tree/8291b2abdd26785c4a97a128ded64ba364b7ebc4), not a result from the 10-state Lab engine.

### Reproduce

Use Python 3.12, Node 20+ and the real Lean 4.19.0 distribution bin first on PATH. The proof and game checks run offline, without API requests. Use a fresh directory. On a Mac without sha256sum use shasum -a 256 for manifest verification and provide a sha256sum-compatible command on PATH for the automated driver.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
python3 -Bu verify.py --lean "$(command -v lean)" --full
python3 -B check_result.py integration/certificates/repair-selective.json
python3 lab/adapter.py | python3 -B independent/stop.py --emit --stop stop --off stopped --deadline 1 | node lab/cli.js
```

Without --full, the runner uses a prefix of the large generated comparison, not the full 622,758 instances. All other proof, static, stop, adversarial and mathematical checks still run. The full-suite receipts are [original](independent/audit.json) and [patched](evidence/audit.revised.json). [GitHub Linux run](https://github.com/effacermonexistence/rcc-lean/actions/runs/52641461376) covers the default lane, not Chromium or a second full enumeration. See [browser instructions](ui/README.ko.md) for offline Playwright tests using installed Chromium.

### Lineage and evidence boundaries

[Original version](https://github.com/effacermonexistence/rcc-lean/tree/dd2d3285167a954b48de3ffa7f8fee441cc5c7d3/research/control-lab) · [original SHA-256](originals/ROOT.sha256) · [Lab ZIP](originals/RCC-Control-Lab.zip) · [criterion ZIP](originals/RCC-Criterion-Information.zip) · [unknown paths ZIP](originals/RCC-Unknown-Paths.zip). The v0.1 ZIP omits the repository-level English README and checksum list; both are preserved separately. The modified HTML is built from the revised page and engine. Browser evidence marked patched predates the certificate pruning change; final covers the delivered combination. Legacy tests.log inside lab is inherited; use evidence/ for the audit.

The mathematical conclusions are conditional. The Boolean reference and the transformations were verified in Lean. Exhaustive and randomized comparisons check the JavaScript separately. Neither yields a general theorem about OS-1 or autonomous intelligence.
