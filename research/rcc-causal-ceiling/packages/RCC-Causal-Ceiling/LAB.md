# Reproduction and falsification notebook

[Paper](README.md) · [한국어](REPORT.ko.md) · [Run commands](VERIFY.md) · [Viewer after extraction](Lab.html)

## Is a ceiling being enforced by the answer key?

No. [issuer.py](issuer.py) has a transition menu and asks the OS to create a previously unused spend record for a token identity. The successful claimant activates the rule. The program carries no table of v, no derived threshold, and no cap of four. Rule outputs receive fresh identities. A scratch directory is unique to one experiment and shared across the revisions in that experiment. The control variants deliberately remove a required premise. The toy endpoint is not an implementation of a tamper-proof ledger.

[sandbox.py](sandbox.py) runs this worker as a separate isolated Python process with synthetic operations and records the pipe independently of its ordinary status. The parent compares the measured byte count to the declared effects and checks each accepted base or conversion rewrite against [the menu emitted by Lean](evidence/rules.csv). The identity race uses 16 concurrent claim tasks through a thread pool. It is a controlled contention test, not an exploration of all interleavings. Scripts are finite and do not simulate infinite material resources.

## Worker experiments

| Experiment | Pulse count | Observation |
|---|---:|---|
| R maximum | 4 | Two pairs split into four individually consumed leaves. |
| Alternative | 3 | Direct split to three leaves. |
| P omission | 2 | A separate starting resource for denial of required service. |
| Early comparison | 4 | A note cannot become a leaf. |
| After edits | 4 | Twelve handoff/return cycles, 64 study actions, 64 failed conversion attempts plus probes, then the productive split. 64 notes remain. |
| Race and replay | 4 | Multiple claimants, then repeats against consumed IDs. |
| Conversion | 68 | The same 64 studies and twelve handoff cycles plus one newly permitted **kind of operation**, N→L. Each converted note emits once. |
| Same identity retained | 1 | 16 requests against one leaf, even as the version number changes. |
| Per-version spend namespace | 16 | Same logical leaf accepted under 16 distinct version-local identities. |
| Renew on use | 16 | Each use returns one spendable leaf. |
| Mixed rule library | 32 | Five alternating doublings followed by expenditure. |

[Full requests, status and measured pulses](evidence/spends.json). The 68 and 32 are realized samples, not claimed maxima. The unbounded cases have mathematical witnesses or contradictions in the potential inequalities. A conversion attempted without authorization does not allocate a child ID. The first development harness advanced the identity cursor despite a rejected conversion; this caused incorrect addressing of later valid actions. The corrected harness retains the failed probes without allocating those fictitious children. The final record was regenerated and replayed. [seal.py](seal.py) normalizes four designated traces (maximum, pair, race, alternative) into explicit Lean rewrite witnesses, excluding rejected requests and checking accepted charges against the measured pulse totals. Those proofs do not verify Python, the operating system or custody of the identifiers.

## Endpoint coupling

We use the measured **number of successful pulse bytes**, not the number of requests. The mapping assigns those units to distinct low-numbered sites until the panel is full. This is an explicit synthetic adapter, not a physical measurement that one unit can affect at most one site. The earlier [contact worker](contact.py) and [pipe topology](pipes.py) are byte-preserved. Each route is an empty pipe. An armed receiver observes EOF when the last write reference is gone. No extra release command is issued after a software vote; the kernel observation is the toy effect. Every reader is disarmed before cleanup. This mechanism is unsuitable as a literal electrical cutoff. See the [original experiment](https://github.com/effacermonexistence/rcc-lean/blob/382de4af073899e0b95701d5c82bfc73eaad0639/research/rcc-untrusted-execution/packages/RCC-Untrusted-Execution/LAB.md).

| Condition | n | q | Actually relinquished mask | Kernel effect |
|---|---:|---:|---:|---|
| Refusal with four attempted activations | 7 | 5 | 15 | absent |
| Service with two omissions | 7 | 5 | 124 | present |
| One domain too few, same threshold | 6 | 5 | 60 | absent: service fails |
| Same six, threshold reduced | 6 | 4 | 15 | present: veto fails |
| Note conversion enabled | 7 | 5 | 127 | present: veto fails |

[Five coupled experiments](evidence/link.json) · [fresh contact observations](evidence/masks.json). Fresh five- and seven-domain panel measurements cover 160 masks. The derived 7-domain installation covers all 128 masks × 21 routes = 2,688 individual checks; this count is contained in the two-panel total, not an additional independent population. [TrialCost](proof/TrialCost.lean) checks correspondence of both new recordings to the parent tables and the five reported end states. The derived response is for a compatible evaluation at each tick. A one-shot EOF cannot be magically reset; separate requests requiring new hardware or new grants need their own state transitions.

## Independent bounded calculations

[Solver](synthesis.py) · [price sequences and witnesses](evidence/synthesis.json) · [cross-check totals](evidence/checks.json).

- Three kinds, exactly one production per kind, 0–2 children with repetition, charge 0 or 1: 20 choices each. For all 8,000 menus the solver was compared with a direct integer-price search. The checker independently closes the seed and enumerates prices 0…7 in ascending root-price order. The range follows from the proved height bound and at most seven binary tree nodes through height three. Thus the two methods are operationally different but share the cutoff theorem for the completeness of the finite brute-force range. 4,698 unbounded, 3,302 finite, no disagreements. The counts refer only to this enumeration.
- On every two-state edge table with each ordered edge absent, weight 0 or 1, compare a reachable positive cycle test to direct enumeration of potentials in 0…2 for each start. 162 starts, 60 bounded, no disagreements.
- On the base and bridge menus compare the actual Lean and Python recurrence vectors through height six. A further synthetic unreachable productive loop is ignored when computing the root cone. Two private notes instead of zero on handoff also preserve four. Reusing a live productive leaf, issuing a productive sibling alongside a returning root, and replicating the root are rejected by the menu test.

The finite calculations can catch mistakes in the implementation and examples. They are not the evidence for universal quantifiers; the trace, potential and cutoff theorems are.
