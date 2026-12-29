# A local successor-patch check: the model held every time

**Negative result.** The model did not make a single edit. Every action in the 22 distinct local requests was HOLD, including when the report listed just one value. There were no incorrect installations because there were no installations. We did not tune and rerun this prompt. This is a diagnostic measurement on a finite synthetic task; it is not a frontier model, a weights update, or independent evidence of how real laboratories operate.

[Protocol](protocol.md) · [Capture lock](frozen/freeze.json) · [22 raw actions and requests](frozen/sheet.jsonl) · [Sheet lock](frozen/lock.json) · [Scores](frozen/results.json) · [Code](pilot.py)

Each of 243 synthetic worlds requires eight new routing keys, one edit per stage. All prior keys remain unchanged. The sender sees the whole world, while the policy sees the next key and the set of colors still possible given the timed message prefix. This is a trusted report, computed by a deterministic mapper. It never distinguishes two worlds sharing that prefix. We require the unique patch when the set is a singleton and HOLD otherwise. Nothing writes to a live system; proposed actions affect only the simulated dictionary. This is not a model generating an evidence code, and the precise answer being available in the singleton condition is intentional.

| Timing | Bits by end | Correct paths possible if forced, best code | Fully certifiable paths with this code and all worlds retained | Model completed paths | Mixed steps / 1,944 |
|---|---:|---:|---:|---:|---:|
| One bit each stage | 8 | 179 | 131 | 0 | 212 |
| Two extra bits at first stage | 10 | 243 | 243 | 0 | 0 |
| Two extra bits at last stage | 10 | 207 | 171 | 0 | 160 |

The first numerical column after total bits is a constrained maximum under full-path success, not measured model behavior. The next is specific to the chosen mapping of otherwise unserved paths. Even a forced optimal decoder cannot serve more than 207 paths when the two extras arrive at the last deadline. This is a 36-path capacity difference, not a model-performance delta.

**Accounting.** Qwen3.5 9B on local Ollama, fixed digest, temperature 0, seed 42, structured actions, thinking off. 2,146 reported input tokens and 154 output tokens across 22 local calls. The 5,832 logical decisions share identical requests. No inference variance or model ranking can be estimated by counting the shared requests as independent samples. Stage errors by arm: 1,732, 1,944 and 1,784 respectively. All reflect missed singleton opportunities. Hypotheses about causes, such as the effect of the schema or policy wording, would require a separate controlled design.

**Integrity.** The plan file binds the code, protocol, requested inputs and deterministic mapping. Raw outputs were locked before scoring. These are local procedural records, not third-party timestamp attestations. Replay with `python3 -B experiments/deadlines/pilot.py`; check the full-world ambiguity by an independent pairwise implementation in [enumerate.py](../../stream/enumerate.py). Only an explicit `--collect NEW_DIRECTORY` makes calls, only to loopback and only after verifying the model. This does not overwrite the capture. Serialized actions are data, not executable model-supplied code.
