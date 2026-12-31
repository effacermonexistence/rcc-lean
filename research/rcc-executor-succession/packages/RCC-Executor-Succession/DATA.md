# Audit tables and falsifiers

[Lean generator](Grid.lean) · [Independent oracle](explore.py) · [Summary](evidence/proof/summary.json)

## Coordinate system

The grid covers n=0,1,2,3 identities and H=0,1,2. In each system the state ID is stopped·(H+3)ⁿ + Σ digitᵢ·(H+3)ⁱ. Digits 0,1,2+d mean spent, free and pending with d ticks remaining. Ticket 0 is least significant. A stopped state can retain unused symbols. It can never spend them. The numerical grids allow reservation margins 0…H. The general Lean inclusion theorem has no such future bound; necessity already has witnesses in this finite test alphabet.

All files below are headerless. Indices begin at zero. One is true.

- [states.csv](evidence/proof/states.csv): n, H, original ID, full code, full alphabet size, conservative code, conservative alphabet size, full code of the conservative restoration.
- [pairs.csv](evidence/proof/pairs.csv): n, H, old ID, successor ID, immediate conservative transfer, reverse transfer, common restoration exists, full code of greatest common restoration (alphabet size if none), potential duplicate on overlap, transfer after one tick, transfer after two ticks. The last two compare against the same submitted target. A delay is not a request to recalculate its timers.
- [rejected.csv](evidence/proof/rejected.csv): n, H, old, new, space-separated commands. Each word is legal on the new side but not on the old. E.g. reserve0:1 reserves ticket 0 with one tick available, emit0 spends the pending ticket, status1 claims a latched stop. First distinguishing words can tie.
- [witnesses.json](evidence/proof/witnesses.json): interactive two-ticket slice. [Proof totals](evidence/proof/formal.json) · [Deliberately false tests](evidence/proof/negative.log).

## Independent algorithm

Python builds the partial deterministic transition graph and confirms every raw state is reachable from open/all-free for these grids. The reference starts with all ordered pairs and removes pairs synchronously if a successor action is impossible on the old side or its action leads to an already removed pair. Each elimination stores a word of minimum length; each word is replayed. Induction on word length identifies the fixed point with language inclusion. Neither the forward formula nor a precomputed Lean verdict selects the Python answer.

Two-way inclusion independently checks the full classes. Common lower states are computed by intersecting the sets of reachable refinements in the **order**, not by using the slotwise meet formula. When a meet exists, its own lower set must equal that intersection. A separate least fixed point computes every identity each writer can eventually emit. Their intersection tests the duplicate condition. The checks for one and two elapsed ticks follow actual clock transitions. No missing tick is silently turned into an allowed pause.

## Results

| Predicate | Count |
|---|---:|
| Raw states across grid | 562 |
| Ordered old / new pairs | 85,860 |
| Immediate transfer accepted | 2,831 |
| Rejected, with distinguishing continuation | 83,029 |
| Same latch and same pending count but rejected | 11,027 |
| Exact future equivalence | 1,096 |
| Common conservative ledger | 6,242 |
| Safe immediate transfer but duplicate possible if both remain active | 2,531 |
| Accepted after one / two ticks of downtime | 1,025 / 491 |

These categories overlap. Grid frequencies are not failure probabilities. The overlap calculation is about possible common tickets, not an assertion that two writes actually occurred.

## Ways to challenge it

1. Within the rules, exhibit a passed handoff and a command word legal only in the successor. Alternatively, exhibit a rejected pair for which no such word exists.
2. Challenge the lower bound by giving a smaller fixed alphabet for all states and a decoder preserving all required futures with no other source of information. Partial service or an external store changes the question.
3. Remove the status observation, the final quiet acknowledgement, the clock semantics or the irrevocability rule. Recompute the classes. Do not import these counts into that changed model.
4. Change physical ownership, duplicate the old writer, lose elapsed time, or omit an output writer. These are tests of the deployment assumptions. The proofs do not authorize deployment under any of those changes.
