# RCC · Independent adversarial challenge | private review

**[한국어 결론 및 미해결 5개 판정](AUDIT.ko.md) · [Verdicts across releases](CLAIMS.md) · [Reproduce](REPRODUCE.md)**

| Question | Read | Check |
|---|---|---|
| Which conclusions survive the change to real-time causality? | [Causality & exact replacement rate](CAUSAL.md) | [Countermodels](lean/Causality.lean) · [Frontier](lean/Frontier.lean) |
| 1 · Does a computable selector exist for every feasible irregular clock? | [Same-K construction](SELECTOR.md) | [Explicit left inverse](lean/Decode.lean) · [Wire](lean/Selector.lean) |
| 2 · How little preamble and memory suffice at fixed preview? | [Exact layers, computability limits and periodic decision](CAUSAL.md) · [L=2,3](SECOND.md) | [Lean](lean/Preview.lean) · [Infinite-calendar solver](checks/periodic.py) |
| 3 · What if observation and delivery evolve together? | [Joint game, §6](CAUSAL.md) | [Lean](lean/Evolving.lean) · [Finite solver](checks/online.py) |
| 4 · What do the historical rows actually measure? | [Identification and variable cost theorem](POWER.md) | [Lean](lean/Limits.lean) · [Reanalysis](checks/shift.py) |
| 5 · Does recursively improving a checker change the rate? | [Serial rollback and proof reuse](FEEDBACK.md) | [Lean](lean/Serial.lean) · [Tests](checks/serial.py) |
| What could be new? | [Reductions and stronger countercalendars](REDUCTIONS.md) | [Original source ZIP](reference/rcc-lean-1.8.0.zip) · [Incidence bound](lean/Incidence.lean) |

[Stock checks](evidence/recheck-419.txt) · [New joint import and rejection tests](evidence/replay.txt) · [Re-run receipt](evidence/rerun.json) · [Checksums](SHA256SUMS.txt)

This package is for review only. The reference archive is unmodified. There is no proposed release number or claim of mathematical priority.
