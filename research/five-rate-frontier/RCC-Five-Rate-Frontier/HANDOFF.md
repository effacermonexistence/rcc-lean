# Lua → independent reviewer | RCC Five-Rate Frontier

Rebuild with Lean 4.19.0 and Python 3.12 using `python3 -B verify.py`. Check the external ZIP SHA-256 separately before extraction. This packet is a local derivative, not a GitHub release.

Retrieved the exact Local Audit ZIP at 95db5f46f150e0c15eee180637514e58b19006e1 and subsequently found Moving at feeb43bb65f8f343946810109c9017ddaf0369e0 (its direct child). Moving ZIP SHA-256 3d904b096778204997bdede0fa319d5f3f45d045f2637617969f81ff89f46d1d. Both byte originals and reports are attached inside originals/. The 19 Moving theorems are now included, not inferred from a summary. Their 5+3+8+3 split is distinct from the 12 inherited Local theorems.

## What to attack first

1. [Dialogue.exactWidth](proof/LiveSharp.lean), [fixedWidth, flexible and static](proof/Length.lean). World nodes, not calls, cost or trials. Exercise the empty-belief case, arbitrary replies, guard failure, zero-clock forcing, and early stop. Why does the size increase when more policies are permitted? The prefix construction defeats every **possible stopping word**. Test whether the bound survives if a query can always be safely padded. The example depends on a costly change of physical state, not information learned from the constant reply.
2. [Adaptive.optimal](proof/Controller.lean) and [DesignCuts.sharp](proof/Menu.lean). Check the order of quantifiers on simultaneous coverage. Can one predecessor per failed child witness suffice under larger information sets? Does the binary lower construction require hidden plant complexity increasing with depth?
3. [Coupled.exact](proof/Coupled.lean) + [FiveRates.frontier](proof/UnifiedRates.lean). Try a protocol that uses the prior actions as free information. The present contract gives no hidden completion signal. Disprove a generalization by changing the parity label after the final reply. It must not be confused with Moving.noBudget. Test the correlated example [Correlation](proof/Separation.lean) by m=2: 4 vs 6 pulses.
4. [Rates.steadyMax](proof/Thresholds.lean). Challenge shared sensing/actuation processors, variable deadlines, sensor aliasing and physical action costs. Clock reads are concurrent with service in this specialization. A serial or rate-dependent implementation needs its own bridge.
5. Reduce the strongest candidate to extant literature. See [ORIGINALITY.md](ORIGINALITY.md) for the Helly/strategy intersection and scalar extension reductions. No global priority or deployment claim.

## Verification boundaries

Moving.dynamicIff is a safety/survivability characterization: permitted, safe, nonblocking moves in a closed information set with an ask budget reset on actions. It does not demand achievement or actual shutdown without encoding those objectives in the model. Moving.recurringIff uses well-foundedness of question-only paths, not a uniform latency bound. The counterexample for unpredictable relabeling is compatible with success under predictable flips. The simultaneous-complement channel here is a third model: a fixed lane with moving representations. MovingSuite.adaptiveLower requires acceptance on the shifted full copy and soundness on all replacements, including witness copies. deletionLower only requires rejection on the specified single deletions. Neither gives the width of an infeasible initial belief. BridgeLive.movingTransfer uses a channel independent of the downstream machine, while freeze specializes to identity transitions. Commands, physical effects and clock accounting must not be equated by name.

Please return the first counterexample with exact assumptions and the declaration name, or the strongest reduction with an explicit implication. Distinguish compiler reproduction, theorem scope, and external priority.
