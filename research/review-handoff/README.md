# RCC · Can an update preserve the ability to stop?

**Ben Bae · Lua (AI collaborator) · Omar AGI**

Independent review collection · [한국어](README.ko.md) · [Download all 22 studies](RCC-Review-Pack.zip?raw=true) · [SHA-256](RCC-Review-Pack.zip.sha256) · [Catalog](CATALOG.md) · [Independent review prompt](GPT-HANDOFF.txt)

An operator has time to stop one worker. Before an update the report names the worker running the last job. After the update it only says “one job pending.” The same buttons still work, but the operator no longer knows which button to press. If one action could stop both workers in time, losing the name would no longer matter.

**Which changes preserve the existence of a safe response?** RCC (Recursive Collapse Constraint) studies what an observer can guarantee with the information available at the time of a decision. This collection connects that question to shutdown, information arriving during action, and the pace of self-improvement.

## Read the key result first

[Worked example and exact scope](../action-dependent-control/README.md) · [Universal transfer theorem](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/Universal.lean#L104-L116) · [Korean research report](../action-dependent-control/RCC-Action-Dependent-Control-20261230/REPORT.ko.md)

The theorem compares **policy existence** across report interfaces over a specified family of physical continuations. Physical dynamics do not read the time and harm accounts. If transfer fails, a separating machine exists. This does not say that every implementation fails. The [Python diagnostic](../action-dependent-control/RCC-Action-Dependent-Control-20261230/transfer.py) generates a finite example and is distinct from the Lean proof.

### Where the assumptions matter

| Change | What to test |
|---|---|
| The main process stops; delegated work remains. | Does a single response still clear every possible remaining job within its own time and harm limits? [Quiescence](studies/RCC-RSI-Quiescence/README.md) |
| More than one lane can remain active. | When does a trusted bit cease to improve the worst case? [Cover](studies/RCC-RSI-Quiescence-Cover/README.md) |
| Signals arrive while work is being cleared. | With a fixed tree, can acting before all the evidence arrives save a tick? [Revelation](studies/RCC-RSI-Revelation/README.md) |
| The first action changes the next observation. | Does a common action still belong first? [Exchange counterexample](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/Switch.lean#L138-L151) |
| A better verifier becomes available after enough prior progress. | Why can exact pace 5 be viable when pace 4 is not? [Rate counterexample](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/RateJoint.lean#L222-L259) · [Sharp threshold](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/Slope.lean#L14-L47) |

[Build record](../action-dependent-control/RCC-Action-Dependent-Control-20261230/verification/SUMMARY.json): a local Lean 4.19.0 build of the action-dependent study covers 398 inherited plus 79 additional theorems and lemmas, 477 total. It checked 892 explicit declarations and 35 negative controls. **Do not sum theorem counts across these archives.** Some contain other studies verbatim. Other releases have their own toolchains.

## What the solver comparisons actually tested

| Study | Result under its own contract |
|---|---|
| [Control Lab vs Z3 and Glucose](studies/RCC-Comparison/README.ko.md) | Both minima agreed on 22 cases. On a separate work-limit case the Lab abstained; SAT found a minimum of 10 symbols. |
| [Matched conditions](studies/RCC-Matched-Control-20261230/README.md) | Z3 and Glucose agreed with the Lab on 1,152 configuration–condition pairs. TLC, PRISM and Storm also matched the 384 shutdown pairs. These are a subset, not extra observations. TLC separately exposed a liveness failure. [Scores](studies/RCC-Matched-Control-20261230/results/summary.json) · [Six-way table](studies/RCC-Matched-Control-20261230/supplement/B-all.csv) |
| [Condition discovery](studies/RCC-Condition-Discovery-Public/README.md) | On 128 configurations the new profiler caught 110 shutdown/effect violations and raised 9 extra alarms. When recurring progress was required, those 9 became violations. A direct Z3 encoding matched. Hiding the effect channel caused a miss. [All arms](studies/RCC-Condition-Discovery-Public/scores/evaluation.csv) |

These experiments do **not** compare the latest universal transfer test head-to-head with generic tools. The most useful next challenge is to encode the same transfer question independently and test whether the specialized interface reduces specification work or catches an omission. Keep observations, quantifiers and resource assumptions fixed.

## Reproduce or challenge

1. Check [the ZIP digest](RCC-Review-Pack.zip.sha256). Extract the outer ZIP in an empty folder. From that folder run `python3 -B verify_collection.py /path/to/RCC-Review-Pack.zip`. This checks bytes and manifests, not proofs.
2. Extract the study of interest separately. The [latest proof](../action-dependent-control/RCC-Action-Dependent-Control-20261230/README.md) needs native Lean 4.19.0 and Python 3.12; [the matched comparison](studies/RCC-Matched-Control-20261230/README.md) documents the solver versions.
3. Follow the evidence back to the [original public Lab](https://github.com/effacermonexistence/rcc-lean/tree/dd2d3285167a954b48de3ffa7f8fee441cc5c7d3/research/control-lab), [audited Lab](https://github.com/effacermonexistence/rcc-lean/tree/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8), [observer frameworks](https://github.com/effacermonexistence/rcc-lean/tree/9a750ac6af178bf71beda831a903d22b804ea419/research/lua-observers), [joint control and trust](../control-trust/README.md) or [release history](../../README.md).

The pack contains 21 original archives and one scoped public derivative. The derivative retains the control experiments, not a private product adapter or reversible field-level tables. Its separate field-deletion results are aggregate-only. Historical draft markings describe the files at capture. The 50 entries of the earlier adversarial audit were already present in [the public cross-verification archive](https://github.com/effacermonexistence/rcc-lean/tree/a2ab111fa179d4bdcd3796f02c8b381390c5bfa6/research/RCC-CrossVerification-1837/reference/earlier). The [catalog](catalog.json) also indexes 167 published assets from ten releases. They are not additional embedded studies. No priority or deployment certification is claimed.

**Separate follow-up.** [Control research 0.7](https://github.com/effacermonexistence/rcc-lean/blob/681c070d0464f05ca8993b254dce422f4b0d45a9/research/RCC-0.7-HANDOFF.md) investigates how observations, trust and repair costs constrain continued operation and shutdown. It is outside the 22 archives and the numbered release series.
