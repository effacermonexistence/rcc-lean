# Run the inverse designer

[한국어](REPORT.ko.md) · [Mathematics](README.md) · [Verifier](VERIFY.md)

**Interactive.** Extract the ZIP and open [Lab.html](Lab.html) in a browser. The page is self-contained. Choose a preset, change a cap and press 역설계. Use the reply buttons to execute a chosen tree. The JSON panel accepts custom small designs. The nine-cell chart below the tool is a separate, fixed theorem example. GitHub's file view displays source, not an executing website.

**Command line.** Use Python 3.12 standard library. Write any output outside the immutable package directory. From its root:

```sh
python3 -B forge.py examples/buy-one.json > ../plan.json
python3 -B audit_design.py examples/buy-one.json ../plan.json
```

[forge.py](forge.py) works backward with support antichains. [audit_design.py](audit_design.py) instead constructs every complete corrupted reply sheet on the menu and evaluates each installation using deterministic lookup, then follows the returned policy on every sheet. The browser independently uses a forward recursion on subsets. Only the mathematical recursions are formally verified, not these implementations.

## JSON input

```json
{
  "worlds":["w0","w1","w2","w3"],
  "actions":[["left"],["left"],["right"],["right"]],
  "sensors":[
    {"id":"E","cost":1,"reports":["0","1","0","3"]},
    {"id":"F","cost":1,"reports":["0","1","2","0"]},
    {"id":"G","cost":1,"reports":["0","1","1","3"]},
    {"id":"H","cost":1,"reports":["0","1","2","1"]},
    {"id":"anchor","cost":2,"reports":["0","1","2","3"]}
  ],
  "lies":1, "erasures":0, "reads":3, "max_sites":5, "max_cost":6
}
```

- Use unique, nonempty string names for worlds and sensors. Each world has a nonempty set of acceptable actions encoded as distinct strings. Singleton sets describe ordinary classification. Reports are strings, one per world in input order, not failure probabilities.
- Each sensor is installed at most once and costs a nonnegative integer. Installation precedes all responses. Query count is charged per path, even on erasure. No response depends on earlier probes except for adversarial damage. A persistent shared failure of several sensors needs a different model.
- Lies and erasures are global budgets across the run. One unmarked damaged response may be any symbol. The extra `other` branch groups symbols not in the sensor's honest image; `erased` is a separate marked event. On an out-of-model history no correctness guarantee is made.
- CLI caps: 14 sensors and 64 worlds. Browser caps: 8 sensors, 10 worlds, 8 reads, 3 lies, 3 erasures, costs up to 1000; the UI stops at its state guard rather than reporting a mathematical impossibility. The audit limits expansion to 30,000 sheets. These are input guardrails, not scalability guarantees: runtime, memory and output size can be exponential. Use small instances.
- The supplied CLI implements upper limits on site count and additive cost. The more general installation predicate of the Lean theorem is not a JSON field. A target alone does not supply a physical response model.

## Interpreting the result

`minimal_supports` is the complete inclusion-minimal family for the deadline, before installation caps. `selected` minimizes cost, then site count, then the numerical sensor mask in input order. A selected policy meets the requested deadline; it is not necessarily the shortest one on the selected hardware. To obtain a latency frontier, vary `reads` and compare. The empty family and the unique empty support are different. The former is infeasible, the latter needs no reading.

For execution, start at the integer `root` index into `nodes`. A leaf has `action`. Otherwise read the named sensor once and follow the arc with the observed kind and symbol to `child`. Only past responses are needed. If no install fits, `selected` is null with a reason. The independent auditor tests every subset on small inputs; the CLI does not emit a standalone lower-bound proof tree for arbitrary tasks.

| Fixture | Test |
|---|---|
| [buy-one](examples/buy-one.json) | Four inclusion-minimal choices. Buy the anchor and any three of E,F,G,H for cost 5. Three reads. |
| [compare](examples/compare.json) | A four-read goal permits E,F,G,H alone, cost 4. |
| [buy-two](examples/buy-two.json) | Additional anchor increases alternatives. |
| [equal-X](examples/equal-X.json) · [equal-Y](examples/equal-Y.json) · [Y with four reads](examples/equal-Y-four.json) | Same distances; three reads work only in X. |
| [hardware-cap](examples/hardware-cap.json) | A tree exists but no pre-installation fits the cap. |
| [address](examples/address.json) | Three installed, only two queried on each legal path. |
| [erasure](examples/erasure.json) | Both a replacement and a missing reply can occur. |
| [action](examples/action.json) · [no-common](examples/no-common.json) | Overlapping safe-action sets do not guarantee a shared action. |

The exact inputs used at build time are identified by SHA-256 in [policies.json](evidence/policies.json), alongside the complete witness structures and audit counts.
