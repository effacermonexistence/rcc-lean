# RCC research guide

[한국어](README.ko.md) · [Original overview](../README.md) · [History](guide/HISTORY.md) · [Downloads](guide/ARCHIVES.md) · [Source register](guide/register.json)

**Start with a decision.** If two hidden situations produce the same evidence, the observer cannot always identify which one occurred. It may still be possible to choose an action that works in both. How does that answer change when the observer, the evidence channel, or the rule approving the next update can change?

| Reading route | Follow in order |
|---|---|
| The original argument | [Definitions](../RCC.md) → [Boundary proof](../audit/original/RCCBoundary.lean#L22) → [Which quantifiers survive?](../scope/README.md) |
| Verification speed | [Deadlines](../rate/README.md) → [Origin of evidence](../endogenous/README.md) → [Sustainable rate](../sustainable/STATUS.md) |
| What happens after a missing receipt? | [Retry](https://github.com/effacermonexistence/rcc-lean/blob/5e2bc3043fff1dd80fbc861379d05e43313260cc/research/rcc-commit-recovery/README.md) → [Hidden outcome](https://github.com/effacermonexistence/rcc-lean/blob/5f4d74f7924f0095a96a798d65809efed341059a/research/rcc-split-effect/README.md) → [Timely decision](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/research/rcc-open-horizon/README.md) → [Common action](https://github.com/effacermonexistence/rcc-lean/blob/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a/research/rcc-control-synthesis/README.md) |
| Can a successor preserve control? | [Safety design](../safety-design/README.md) → [Trust](control-trust/README.md) → [Changing the approval rule](https://github.com/effacermonexistence/rcc-lean/blob/df312f0bcfc3505a08ea4186c29f05454a40c0f1/research/rcc-amendment-closure/README.md) → [Changing the verifier](https://github.com/effacermonexistence/rcc-lean/blob/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate/README.md) |

### Three distinctions that change the answer

- **Information vs. action.** An observer may have no way to recover the world, yet know enough to act. Compare [the exact criterion](../audit/original/RCCBoundary.lean#L53) with [the control theorem](https://github.com/effacermonexistence/rcc-lean/blob/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a/research/rcc-control-synthesis/packages/RCC-Control-Synthesis/proof/Spine.lean#L160).
- **Rate vs. uninterrupted depth.** The [Five-Rate study](https://github.com/effacermonexistence/rcc-lean/blob/86bd16778b6c789fbebc3248dd279f1bc24f004e/research/five-rate-frontier/README.md) asks about the joint conditions for progress and stopping. The [clock study](https://github.com/effacermonexistence/rcc-lean/blob/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85/research/clock-handoff/README.md) asks what evidence can be combined after a reset. Its [matched example](https://github.com/effacermonexistence/rcc-lean/blob/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85/research/clock-handoff/RCC-Clock-Resolution/lean/SameInstance.lean#L50) distinguishes a budget of 2 + 1 + 2 from a single budget of 5.
- **A theorem vs. its priority.** Later research sometimes narrows an earlier interpretation. Read the [observer-design correction](https://github.com/effacermonexistence/rcc-lean/blob/fe268c4103477447d944567f0212ed66f4866779/research/rcc-observer-design/README.md) before citing the numerical bound. A later formalization can use an established result.

### Related application · Orthogonal Projection Term

[Operator](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/blob/57c8bef70e4cdb7ce33ea865dda852c17001925e/docs/OPERATOR.md) · [Equation insertions](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/blob/57c8bef70e4cdb7ce33ea865dda852c17001925e/docs/EQUATION_INSERTIONS.md) · [Experiment registry](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/blob/57c8bef70e4cdb7ce33ea865dda852c17001925e/docs/EXPERIMENT_REGISTRY.md) · [Adversarial findings](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/blob/57c8bef70e4cdb7ce33ea865dda852c17001925e/audits/RED_TEAM_FINDINGS.md) · [Claim boundaries](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/blob/57c8bef70e4cdb7ce33ea865dda852c17001925e/docs/CLAIM_BOUNDARIES.md)

This is a separate public record of cosmology diagnostics. Reducing a residual does not by itself identify a physical mechanism. These links refer to the benchmark repository, not a numbered RCC release.

## Numbered releases

Choose a tag to retrieve that version, not the current branch. See [reproduction](../REPRODUCE.md) for the stock and separate analytic builds.

| Release | Focus | Frozen source |
|---|---|---|
| [v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) | Observation, safe correction and the cost of finding evidence | [d6304fa](https://github.com/effacermonexistence/rcc-lean/tree/d6304fa6526980f8976c958188b080e1780e0ee0) |
| [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) | Authorship, reuse and a paired pilot | [54ce7de](https://github.com/effacermonexistence/rcc-lean/tree/54ce7de7701efb32deb9292f23cc75e45031b812) |
| [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0) | Semantic fidelity: theory versus formal statements | [168ca7f](https://github.com/effacermonexistence/rcc-lean/tree/168ca7f3113dafe288b9d2a1d5410f335e1ca42d) |
| [v1.3.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0) | Pooled observations and propagation delay | [e730651](https://github.com/effacermonexistence/rcc-lean/tree/e73065152b866722a04a82b9d1cdc6839390a632) |
| [v1.3.1](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.1) | Possible failure versus recurrence | [dca9628](https://github.com/effacermonexistence/rcc-lean/tree/dca96285f5d868659b09e59c236f6713a5f863c8) |
| [v1.4.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.4.0) | Mathematical reductions and verification deadlines | [a39e833](https://github.com/effacermonexistence/rcc-lean/tree/a39e8332cbe7c3f1ae6494703f6d566e6c086d18) |
| [v1.5.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0) | Priority audit and the weighted threshold | [4441b30](https://github.com/effacermonexistence/rcc-lean/tree/4441b30c9aa0dd01ed808e6afa96b0bb363198c1) |
| [v1.6.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0) | Weighted deadline law and noisy evidence | [ebe9494](https://github.com/effacermonexistence/rcc-lean/tree/ebe949492d18ded56135a5384be4813f4a18c268) |
| [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0) | Endogenous evidence and recursive verification | [8f1277a](https://github.com/effacermonexistence/rcc-lean/tree/8f1277ab9e31f8fe88973d52c888f1feba6adfc6) |
| [v1.8.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0) | Maximum sustainable verified self-improvement rate | [573500a](https://github.com/effacermonexistence/rcc-lean/tree/573500af82302f4cf9cb842994eca4438d4d2f4d) |

## Research by question

One entry per pre-guide branch, grouped by question rather than recency. The title opens the study at a fixed commit; the short hash opens its change record. A bundle may include earlier studies. Do not add its counts to the earlier totals.

### 01 · Foundations and formal scope

| Study | Focus | Snapshot |
|---|---|---|
| [RCC](https://github.com/effacermonexistence/rcc-lean/blob/d3f335cf3f722c3271394fcd1af68624af1da470/README.md) | What can an embedded observer infer from the information it can access? | [d3f335c](https://github.com/effacermonexistence/rcc-lean/commit/d3f335cf3f722c3271394fcd1af68624af1da470) |
| [Semantic fidelity](https://github.com/effacermonexistence/rcc-lean/blob/168ca7f3113dafe288b9d2a1d5410f335e1ca42d/SEMANTIC_FIDELITY_AUDIT.md) | Which claims from the theory have a matching formal statement? | [168ca7f](https://github.com/effacermonexistence/rcc-lean/commit/168ca7f3113dafe288b9d2a1d5410f335e1ca42d) |
| [Selector audit](https://github.com/effacermonexistence/rcc-lean/blob/a2ab111fa179d4bdcd3796f02c8b381390c5bfa6/research/README.md) | Compare infinite selectors without silently adding an initial message. | [a2ab111](https://github.com/effacermonexistence/rcc-lean/commit/a2ab111fa179d4bdcd3796f02c8b381390c5bfa6) |
| [Theory Atlas & Residence](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/README.md) | Can individually stable updates amplify error when alternated? | [3944432](https://github.com/effacermonexistence/rcc-lean/commit/3944432a6a984530d07928f164a381c1be5abfe6) |
| [Nine Repairs](https://github.com/effacermonexistence/rcc-lean/blob/43e56ae7b688ebfd46d4bad0641a45d6c3708dc4/research/rcc-nine-repairs/README.md) | When can periodic readings with errors identify a hidden regime? | [43e56ae](https://github.com/effacermonexistence/rcc-lean/commit/43e56ae7b688ebfd46d4bad0641a45d6c3708dc4) |

### 02 · Evidence and observer design

| Study | Focus | Snapshot |
|---|---|---|
| [Distributed observers](https://github.com/effacermonexistence/rcc-lean/blob/9a750ac6af178bf71beda831a903d22b804ea419/research/lua-observers/README.md) | Separate verifier trust, succession and the information available to each team member. | [9a750ac](https://github.com/effacermonexistence/rcc-lean/commit/9a750ac6af178bf71beda831a903d22b804ea419) |
| [Local Audit](https://github.com/effacermonexistence/rcc-lean/blob/95db5f46f150e0c15eee180637514e58b19006e1/research/local-audit/RCC-Local-Audit.ko.md) | Compare evidence available to different observers before combining their judgments. | [95db5f4](https://github.com/effacermonexistence/rcc-lean/commit/95db5f46f150e0c15eee180637514e58b19006e1) |
| [Moving](https://github.com/effacermonexistence/rcc-lean/blob/feeb43bb65f8f343946810109c9017ddaf0369e0/research/rcc-moving/RCC-Moving.ko.md) | What if the observation or control path changes mid-conversation? | [feeb43b](https://github.com/effacermonexistence/rcc-lean/commit/feeb43bb65f8f343946810109c9017ddaf0369e0) |
| [Emergent Observer](https://github.com/effacermonexistence/rcc-lean/blob/232081ab11481fa6695c3285eda2a2e259b9a7ed/research/rcc-emergent-observer/README.md) | Test when several partial views reveal direction only in combination. | [232081a](https://github.com/effacermonexistence/rcc-lean/commit/232081ab11481fa6695c3285eda2a2e259b9a7ed) |
| [Observer Design](https://github.com/effacermonexistence/rcc-lean/blob/fe268c4103477447d944567f0212ed66f4866779/research/rcc-observer-design/README.md) | Read the prior-art correction before comparing installed sensors with actual reads. | [fe268c4](https://github.com/effacermonexistence/rcc-lean/commit/fe268c4103477447d944567f0212ed66f4866779) |
| [Inverse Design](https://github.com/effacermonexistence/rcc-lean/blob/50daaa504c4886213258b4baf5a3afcf666e6df9/research/rcc-inverse-design/README.md) | Can an extra sensor save one adaptive read? | [50daaa5](https://github.com/effacermonexistence/rcc-lean/commit/50daaa504c4886213258b4baf5a3afcf666e6df9) |
| [All Budgets](https://github.com/effacermonexistence/rcc-lean/blob/66366c66545478c8b0421470ef40756bbdd4dcae/research/rcc-all-budgets/README.md) | How do wrong answers and marked erasures change the cost of one decision? | [66366c6](https://github.com/effacermonexistence/rcc-lean/commit/66366c66545478c8b0421470ef40756bbdd4dcae) |

### 03 · Trust and control across updates

| Study | Focus | Snapshot |
|---|---|---|
| [Minimum Trust audit](https://github.com/effacermonexistence/rcc-lean/blob/725f7eebb49a333f0a29ddd2a6993499e56a3366/research/README.md) | What must be trusted for intervention to take effect? | [725f7ee](https://github.com/effacermonexistence/rcc-lean/commit/725f7eebb49a333f0a29ddd2a6993499e56a3366) |
| [Physical Control audit](https://github.com/effacermonexistence/rcc-lean/blob/01feeaf95037706efcc71da6c46a9ad61ef56cd1/research/README.md) | Test the later Joint Control and Minimum Trust packages together. | [01feeaf](https://github.com/effacermonexistence/rcc-lean/commit/01feeaf95037706efcc71da6c46a9ad61ef56cd1) |
| [Cross Authority](https://github.com/effacermonexistence/rcc-lean/blob/8291b2abdd26785c4a97a128ded64ba364b7ebc4/README.md) | Who holds authority if the active implementation is hidden? | [8291b2a](https://github.com/effacermonexistence/rcc-lean/commit/8291b2abdd26785c4a97a128ded64ba364b7ebc4) |
| [Control 0.7](https://github.com/effacermonexistence/rcc-lean/blob/681c070d0464f05ca8993b254dce422f4b0d45a9/research/RCC-0.7-HANDOFF.md) | Study the original controller and cost model before its later audit. | [681c070](https://github.com/effacermonexistence/rcc-lean/commit/681c070d0464f05ca8993b254dce422f4b0d45a9) |
| [Control Integration](https://github.com/effacermonexistence/rcc-lean/blob/72cd15dfa277ace97fd5f1c92560fd26362dc4d8/research/control-integration/README.md) | Which tests suffice to detect lost control after an update? | [72cd15d](https://github.com/effacermonexistence/rcc-lean/commit/72cd15dfa277ace97fd5f1c92560fd26362dc4d8) |
| [Action-dependent control](https://github.com/effacermonexistence/rcc-lean/blob/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control/README.md) | What changes when an action also changes future observations? | [a52e595](https://github.com/effacermonexistence/rcc-lean/commit/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1) |
| [Five-Rate Frontier](https://github.com/effacermonexistence/rcc-lean/blob/86bd16778b6c789fbebc3248dd279f1bc24f004e/research/five-rate-frontier/README.md) | Relate workload, unreliable observations and the time needed to stop. | [86bd167](https://github.com/effacermonexistence/rcc-lean/commit/86bd16778b6c789fbebc3248dd279f1bc24f004e) |
| [Clock research](https://github.com/effacermonexistence/rcc-lean/blob/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85/research/clock-handoff/README.md) | When can several short trials replace one long trial? What must persist? | [12d91a7](https://github.com/effacermonexistence/rcc-lean/commit/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85) |

### 04 · Human authority and physical effects

| Study | Focus | Snapshot |
|---|---|---|
| [Autonomy](https://github.com/effacermonexistence/rcc-lean/blob/609579a469f4c1cd04c240cc445c500731dc0c8b/research/rcc-autonomy/RCC-Autonomy.ko.md) | Distinguish independent judgment from faithful command execution. | [609579a](https://github.com/effacermonexistence/rcc-lean/commit/609579a469f4c1cd04c240cc445c500731dc0c8b) |
| [Reality](https://github.com/effacermonexistence/rcc-lean/blob/87f98ac760f162a21c1088bce847ab2b54202a74/research/rcc-reality/RCC-Reality.ko.md) | How does a permission rule relate to what the executor actually does? | [87f98ac](https://github.com/effacermonexistence/rcc-lean/commit/87f98ac760f162a21c1088bce847ab2b54202a74) |
| [Unified Control](https://github.com/effacermonexistence/rcc-lean/blob/e47900be4ed46cdb440dfb46968db1b17bd9d86e/research/rcc-unified/README.md) | Follow the combined control boundary and its two source histories. | [e47900b](https://github.com/effacermonexistence/rcc-lean/commit/e47900be4ed46cdb440dfb46968db1b17bd9d86e) |
| [RSI Release Gate](https://github.com/effacermonexistence/rcc-lean/blob/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate/README.md) | Do successors inherit limits on effects that have not yet appeared? | [674c4d6](https://github.com/effacermonexistence/rcc-lean/commit/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5) |
| [Transitive Envelope](https://github.com/effacermonexistence/rcc-lean/blob/c5c2207de7af8acca2ab4adaa790c8fd7c773450/research/rcc-transitive-envelope/README.md) | Can individually insufficient rights combine into an unintended authority? | [c5c2207](https://github.com/effacermonexistence/rcc-lean/commit/c5c2207de7af8acca2ab4adaa790c8fd7c773450) |
| [Effect Coverage](https://github.com/effacermonexistence/rcc-lean/blob/c199928a976306afc5b586fe96aa6969b817c3d2/research/rcc-effect-coverage/README.md) | Which measurements expose effects omitted from a tool declaration? | [c199928](https://github.com/effacermonexistence/rcc-lean/commit/c199928a976306afc5b586fe96aa6969b817c3d2) |
| [Physical Decay](https://github.com/effacermonexistence/rcc-lean/blob/f18928770a1456a4d544b712165f39278f22f776/research/rcc-physical-decay/README.md) | Bound the effects still arriving after a stop. | [f189287](https://github.com/effacermonexistence/rcc-lean/commit/f18928770a1456a4d544b712165f39278f22f776) |
| [Field Check](https://github.com/effacermonexistence/rcc-lean/blob/b1269822257f2026ccad9529b0590e2cbf64df4c/research/rcc-field-check/README.md) | Locate the last cancellable step in a local synthetic Metal test. | [b126982](https://github.com/effacermonexistence/rcc-lean/commit/b1269822257f2026ccad9529b0590e2cbf64df4c) |

### 05 · Failure, recovery and succession

| Study | Focus | Snapshot |
|---|---|---|
| [Switching Control](https://github.com/effacermonexistence/rcc-lean/blob/537e1dbb3026d08ac5f810abaf153603fa05131a/research/rcc-switching-control/README.md) | Does changing approval order change what an observer can conclude? | [537e1db](https://github.com/effacermonexistence/rcc-lean/commit/537e1dbb3026d08ac5f810abaf153603fa05131a) |
| [Executor Succession](https://github.com/effacermonexistence/rcc-lean/blob/09b856bd191271453013755f8ea8f03a0e0536d5/research/rcc-executor-succession/README.md) | What state and timing must survive replacement of the final executor? | [09b856b](https://github.com/effacermonexistence/rcc-lean/commit/09b856bd191271453013755f8ea8f03a0e0536d5) |
| [Amendment Closure](https://github.com/effacermonexistence/rcc-lean/blob/df312f0bcfc3505a08ea4186c29f05454a40c0f1/research/rcc-amendment-closure/README.md) | Who controls changes to the rule that authorizes later changes? | [df312f0](https://github.com/effacermonexistence/rcc-lean/commit/df312f0bcfc3505a08ea4186c29f05454a40c0f1) |
| [Cross Meaning & Effect](https://github.com/effacermonexistence/rcc-lean/blob/121d11713973f1ef15080dd73ab992bd3a68f83e/research/rcc-cross-meaning/README.md) | Compare visible and hidden losses when receipts do not identify outcomes. | [121d117](https://github.com/effacermonexistence/rcc-lean/commit/121d11713973f1ef15080dd73ab992bd3a68f83e) |
| [Commit Recovery](https://github.com/effacermonexistence/rcc-lean/blob/5e2bc3043fff1dd80fbc861379d05e43313260cc/research/rcc-commit-recovery/README.md) | Should the successor retry an authorized action without a receipt? | [5e2bc30](https://github.com/effacermonexistence/rcc-lean/commit/5e2bc3043fff1dd80fbc861379d05e43313260cc) |
| [Split Effect](https://github.com/effacermonexistence/rcc-lean/blob/5f4d74f7924f0095a96a798d65809efed341059a/research/rcc-split-effect/README.md) | A blank journal can mean failure before or after an effect. | [5f4d74f](https://github.com/effacermonexistence/rcc-lean/commit/5f4d74f7924f0095a96a798d65809efed341059a) |
| [Hidden Version](https://github.com/effacermonexistence/rcc-lean/blob/f226891893fc3bae5c724f8ad041ae507f4a2525/research/rcc-hidden-version/README.md) | How many more observations are needed if the active version is unknown? | [f226891](https://github.com/effacermonexistence/rcc-lean/commit/f226891893fc3bae5c724f8ad041ae507f4a2525) |
| [Open Horizon](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/research/rcc-open-horizon/README.md) | Can infinite evidence always be turned into a finite decision? | [dbd7d9d](https://github.com/effacermonexistence/rcc-lean/commit/dbd7d9def5937d0085e393a3bf0665b34c89c773) |

### 06 · Synthesis and changing verifiers

| Study | Focus | Snapshot |
|---|---|---|
| [Control Synthesis](https://github.com/effacermonexistence/rcc-lean/blob/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a/research/rcc-control-synthesis/README.md) | Find a common action across compatible histories while preserving the option to stop. | [6b03c5c](https://github.com/effacermonexistence/rcc-lean/commit/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a) |
| [Identity Witness](https://github.com/effacermonexistence/rcc-lean/blob/f5270bd471faab4fc27b01dc7a8851f4db351822/research/rcc-identity-witness/README.md) | How many possible histories suffice to disprove recovery? | [f5270bd](https://github.com/effacermonexistence/rcc-lean/commit/f5270bd471faab4fc27b01dc7a8851f4db351822) |
| [Identity Succession](https://github.com/effacermonexistence/rcc-lean/blob/f7b2d34fccc9cb0ca49c2187d52dd90678e898f3/research/rcc-identity-succession/README.md) | Which behaviors must remain identical under future inputs after replacement? | [f7b2d34](https://github.com/effacermonexistence/rcc-lean/commit/f7b2d34fccc9cb0ca49c2187d52dd90678e898f3) |
| [Exchange Continuity](https://github.com/effacermonexistence/rcc-lean/blob/9c6b8be7ad039711eb959fc0b18439109708a956/research/rcc-exchange/README.md) | Can normal upgrades proceed while the human stop option stays available? | [9c6b8be](https://github.com/effacermonexistence/rcc-lean/commit/9c6b8be7ad039711eb959fc0b18439109708a956) |
| [Mutable Gate](https://github.com/effacermonexistence/rcc-lean/blob/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate/README.md) | Can a verifier change while a late human veto still works? | [95573a9](https://github.com/effacermonexistence/rcc-lean/commit/95573a91013876c3562d598f4687c5c219ec5d5e) |

### 07 · Review collections and tools

| Study | Focus | Snapshot |
|---|---|---|
| [Lua handoff](https://github.com/effacermonexistence/rcc-lean/blob/f08d67dbdbe3560a0b5aed3ed93c2bfea7dc13ae/research/lua-handoff/README.md) | Original study archives and reviewer instructions. | [f08d67d](https://github.com/effacermonexistence/rcc-lean/commit/f08d67dbdbe3560a0b5aed3ed93c2bfea7dc13ae) |
| [Control Lab](https://github.com/effacermonexistence/rcc-lean/blob/dd2d3285167a954b48de3ffa7f8fee441cc5c7d3/research/control-lab/README.md) | Inspect the original finite design explorer. | [dd2d328](https://github.com/effacermonexistence/rcc-lean/commit/dd2d3285167a954b48de3ffa7f8fee441cc5c7d3) |
| [Control Lab audit](https://github.com/effacermonexistence/rcc-lean/blob/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8/README.md) | Compare the reference solver and counterchecks against the original lab. | [0a03f0c](https://github.com/effacermonexistence/rcc-lean/commit/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8) |
| [Review collection](https://github.com/effacermonexistence/rcc-lean/blob/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff/README.md) | Review the earlier 22-study snapshot and matched solver comparisons. | [df4c0da](https://github.com/effacermonexistence/rcc-lean/commit/df4c0da5035649acfb2648811b7a47f00e516343) |

[Back to the beginning](README.md) · [Full commit history](guide/HISTORY.md) · [ZIPs and checksums](guide/ARCHIVES.md)
