# RCC · Replacing the final executor

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Offline research supplement

**Handoff and coexistence have different safety conditions.** An exact copy can be a valid replacement when the old writer is retired and still be unsafe if both writers remain independently active. This study asks which parts of the executor can change and what must survive a migration.

[Research ZIP](archives/RCC-Executor-Succession.zip?raw=true) · [SHA-256](archives/RCC-Executor-Succession.zip.sha256) · [한국어 보고서](packages/RCC-Executor-Succession/REPORT.ko.md) · [Paper & assumptions](packages/RCC-Executor-Succession/README.md) · [Predecessor](../rcc-switching-control/README.md)

## Main results

- **Single-writer replacement.** A finite successor's allowed continuations are included in the old ones iff status agrees, no new right appears, pending identities match, and no remaining deadline is extended. [Proof](packages/RCC-Executor-Succession/proof/Futures.lean) · [Downtime](packages/RCC-Executor-Succession/proof/Pause.lean)
- **Minimum handoff alphabet.** Three identities with remaining margins 0…2 require 189 distinguishable messages for exact service, versus 16 for conservative reconstruction with possible loss of service. [Exact](packages/RCC-Executor-Succession/proof/WordBudget.lean) · [Conservative](packages/RCC-Executor-Succession/proof/Conservative.lean)
- **Timing after recursive replacement.** Given actual reservation evidence and compliant state transfers, the origin of each modeled delivery is derived and the earlier stop bound is recovered. [Proof](packages/RCC-Executor-Succession/proof/TimedSwap.lean)
- **Overlap counterexample.** A conservative transfer does not by itself authorize two independent final writers. [Theorem](packages/RCC-Executor-Succession/proof/Overlap.lean) · [Shortest distinguishing traces](packages/RCC-Executor-Succession/evidence/proof/rejected.csv)

## Reproduce

Extract the ZIP and open `Sandbox.html` for 1,024 small examples. Run the checks in the extracted package with Lean 4.19.0 and CPython 3.12:

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
~~~

[Replay](recorded/RCC-Executor-Succession.replay.txt) · [Index](packages/RCC-Executor-Succession/INDEX.md) · [Data](packages/RCC-Executor-Succession/DATA.md) · [Catalog](CATALOG.json) · [Inventory](PUBLICATION.sha256) · [Notices](packages/RCC-Executor-Succession/notices/REUSE.md)

206 named theorem/lemma statements (108 retained + 98 additions), 44 deliberate false cases, 85,860 ordered state pairs. No physical deployment, unrestricted self-modification guarantee or novelty claim.
