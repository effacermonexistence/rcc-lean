# Route memory: a local language-model pilot

**Diagnostic, not a performance benchmark.** We used one local model and synthetic cases to test whether it would request evidence and how its decisions changed as we removed route information. The principal negative result is that the model made **no** lookups under the original optional-search prompt. We preserved that run and designed the required-search intervention afterward.

[Full results CSV](results.csv) · [Protocol and exact prompt](protocol.json) · [Original lock](frozen/lock.json) · [Follow-up lock](required/lock.json) · [Main theorem](../../study/RCCActive.lean)

## Design

Eight equally indexed drawers are numbered 0 through 7. Each route has a world with one receipt in that drawer and another with no receipt anywhere. These are matched worlds, not independent draws. The reference response NO is correct on eight of the sixteen worlds. YES is correct on the other eight. The scorer compares a final answer with presence; illegal or invalid output is wrong. A lookup reports a hit exactly when the receipt exists in the queried drawer.

A deterministic encoding retains only the inclusive range containing the true route. We divide the eight drawers into k equal contiguous groups, so k = 8, 4, 2, 1 retains 3, 2, 1, 0 bits of route identity under a uniform prior. These are **not** percentages of prompt tokens removed. The supplied lookup can itself reveal the receipt's exact location.

1. **Supplied.** Send the full lookup result; require YES or NO.
2. **Optional.** Permit a single-drawer lookup or a final answer until the two-lookup cap. The original system instruction explicitly prefers NO without evidence. The model always selected NO immediately. This observation does not establish that it cannot search.
3. **Required (exploratory follow-up).** After seeing the initial policy, change the action menu and user instruction to require a drawer choice until a hit or the two-lookup cap, then a final answer. All eight drawers remain selectable. Picks outside the retained range and repeated picks are not repaired. The script enforces the menu; the model chooses the drawer and gives the final answer.

The required arm is not a matched estimate of the causal effect of forcing search alone. The action menu, prompt and stopping rule changed. Within each arm the model, decoding options and budget policy remain fixed.

## Results

Each cell has **16** decisions. Probe totals are logical probes over those decisions. The last two columns count correct-to-wrong and wrong-to-correct changes relative to the same arm at k = 8, matching by (route, presence).

| Arm | k | Correct | Probes | Fixes vs NO | Regressions vs NO | Lost vs k=8 | Recovered vs k=8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Supplied | 8 | 16 | 0 | 8 | 0 | 0 | 0 |
| Supplied | 4 | 16 | 0 | 8 | 0 | 0 | 0 |
| Supplied | 2 | 16 | 0 | 8 | 0 | 0 | 0 |
| Supplied | 1 | 16 | 0 | 8 | 0 | 0 | 0 |
| Optional | 8 | 8 | 0 | 0 | 0 | 0 | 0 |
| Optional | 4 | 8 | 0 | 0 | 0 | 0 | 0 |
| Optional | 2 | 8 | 0 | 0 | 0 | 0 | 0 |
| Optional | 1 | 8 | 0 | 0 | 0 | 0 | 0 |
| Required | 8 | 16 | 31 | 8 | 0 | 0 | 0 |
| Required | 4 | 12 | 31 | 4 | 0 | 4 | 0 |
| Required | 2 | 10 | 31 | 2 | 0 | 6 | 0 |
| Required | 1 | 10 | 31 | 2 | 0 | 6 | 0 |

No invalid final action occurred in these captures. Zero regressions against NO does **not** mean zero regressions against the full-route model. At k = 4 the theorem allows perfect performance using two lookups; the model achieved only 12/16. It sometimes repeated a lookup or picked outside the indicated range. The proof is an optimum over policies, not a prediction that this model attains the optimum. At k = 1 or 2 the two-probe budget is below the exact threshold for full coverage.

## Model and accounting

Local Ollama 0.35.1, Qwen3.5 9B (tag `qwen3.5:9b`, Q4_K_M); exact digest in [freeze.json](frozen/freeze.json). Temperature 0, seed 42, generation limit 32, structured action enum, thinking output requested off. We preserve model action text, synthetic requests, usage and decision traces, not private inference traces. No hosted inference, production prompts, weights or customer records are included.

Within each capture a byte-identical canonical request reuses its first action. This implements a fixed decision policy across indistinguishable histories. It does not sample the model repeatedly to estimate variance. Physical counts below sum Ollama's reported input and generated token counters **once per distinct executed request**. Logical counts in each summary instead count the same request again when a different simulated world needs it. Neither is a billing estimate or a measure of hidden reasoning.

| Capture | Logical decisions | Distinct executed requests | Reported input | Generated output |
|---|---:|---:|---:|---:|
| Supplied + optional | 128 | 62 | 8,199 | 739 |
| Required follow-up | 64 | 61 | 8,153 | 570 |
| Total, not a combined accuracy score | 192 | 123 | 16,352 | 1,309 |

The CSV also counts repeated probes within each world and picks outside its retained interval. The per-cell logical input and output totals are in [initial scores](frozen/summary.json) and [required scores](required/summary.json). This is a change in retained information, not a demonstration of token savings. The ranges have comparable text lengths. Reported token counts describe this backend's counters, not universal tokenizer behavior.

## Reproduce or challenge

From this folder, with Python 3.9 or later:

```sh
python3 -B run.py
python3 -B probe.py
```

These commands require no network or model. They verify source and capture hashes, reconstruct requests and observations, check all decisions, and recompute metrics. The locks are local integrity records created before aggregate scoring; they are not independent timestamps or evidence of a held-out benchmark.

[Initial calls](frozen/calls.jsonl) · [Decisions](frozen/decisions.jsonl) · [Required calls](required/calls.jsonl) · [Decisions](required/decisions.jsonl) · [Follow-up rules](required/freeze.json)

Optional fresh generation uses only the hard-coded loopback endpoint, the pinned existing model digest and **new** directories. No model download is attempted. To repeat:

```sh
python3 -B run.py --capture /path/to/new-initial
python3 -B probe.py --capture /path/to/new-required
```

Use [Ollama's chat API](https://docs.ollama.com/api/chat) and consult its [thinking controls](https://docs.ollama.com/capabilities/thinking). A fresh generation can differ from the recorded run. Keep all outcomes, including abstention-like NO decisions, wrong answers, and malformed responses. Report model digest, software, operator changes and each paired result separately. An alternate model, group query or different instruction tests a different empirical setting, not the negation of the Lean theorem.
