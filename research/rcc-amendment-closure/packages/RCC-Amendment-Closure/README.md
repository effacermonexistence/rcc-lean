# RCC · Who approves the next approval rule?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Offline simulator](Sandbox.html) · [Proof index](INDEX.md) · [Data & falsification](DATA.md) · [Predecessor](https://github.com/effacermonexistence/rcc-lean/tree/09b856bd191271453013755f8ea8f03a0e0536d5/research/rcc-executor-succession)

A replacement can be harmless **today** and remove the only condition that would block a harmful command **tomorrow**. We study separate obligations for rejecting invalid transitions and preventing simultaneous competing activations. A construction rotates every logical reviewer and changes the approval threshold without assigning permanent trust to any one reviewer.

The model preserves an external definition of acceptable transitions, a bound on faults, and an activation path subject to the predecessor's authority. It does not derive trustworthy physical mediation from software declarations.

## 1. A two-step counterexample

Four roles evaluate four duties. Each correct role omits a different duty. One arbitrary role can withhold or supply an endorsement independently of its usual checks. Initially three approvals suffice. The first proposal changes only the future threshold from three to two.

- **Using the current threshold and checking the next rule:** at most two can support that change. It fails.
- **Checking only present legality:** the ledger and clock may be unchanged. Three endorsements can install the two-vote rule. At the next step a bad command can receive one vote from the role that does not check command validity and another from the arbitrary role. Two votes suffice.
- **Letting the candidate count its own votes:** the same two-vote proposal may already pass with two. A zero-vote candidate is an extreme example.

[Lean countermodels](proof/SuccessionFailures.lean) · [Checked two-step instances](proof/Incumbent.lean) · [Generated paths](evidence/proof/witnesses.json)

These are abstract transition and ballot examples. They do not identify a vulnerability in an existing deployment.

## 2. Two separate witness conditions

Let q be a public question and S a set of identities endorsing its fully bound proposal in the current decision slot. A receipt-only local rule sees q and S, not the hidden validity label. A service requirement specifies the sets that must be accepted on valid instances. A faulty world with an indistinguishable local input cannot be treated differently.

For each possible invalid underlying edit, let D be the set of effective detectors that will not endorse it. For each jointly possible pair of competing activations let K be the identities that cannot endorse **both**. K concerns preserved exclusive choices, not matching names or roster membership.

The maximally permissive fault environment allows every support disjoint from D in the first case and every support pair whose intersection misses K in the second. A rule that meets service and excludes both failures exists **iff**:

1. Every required support intersects every applicable D.
2. Every pair of required supports intersects its applicable K in at least one identity supporting both.

[WitnessCut.exact](proof/WitnessCut.lean) proves this for arbitrary sets. Necessity uses mandatory acceptance in indistinguishable cases. For sufficiency, accept the required sets, or their upward closure. A valid design must implement the rule; this is not a claim that every nominal threshold does so. Smaller joint failure families may make the worst-case cut sufficient but not necessary. A serial arbiter supplying extra information changes the model.

### Numerical version

Let a and c count the allowed missing votes for two views. Let d count potential detectors and s count potential common exclusive witnesses. Let u and v be the maximum numbers respectively removable from those sets. Under arbitrary missing sets and the stated saturating losses:

> **d > a + u** for every applicable invalid world.  
> **s > a + c + v** for every applicable competing pair.

All four counts concern distinct identities. The first condition must be checked separately for every view, not just one side of a pair. If a cut fails, partition the corresponding witnesses among the allowed omission and loss sets. If it holds, at least one necessary witness survives. For a symmetric full roster, the minimum size is 1 + max(a+u, 2a+v). In the four-role example a=1, u=2 (one blind role plus one arbitrary role), v=1, hence four suffice and three do not under these requirements. [FaultCuts](proof/FaultCuts.lean) · [Charters.frontier](proof/Charters.lean) · [QuorumLab.minimum](proof/QuorumLab.lean)

### How long must an exclusive choice survive?

A common identity need not retain its choice after a restart or handoff. In the interval model, the loss of a name at any exposure epoch can permanently remove it from the reliable comparison set for that interval. Over g nonempty segments with W epochs in total, up to b persistent exceptions per segment and f mobile losses per epoch, the maximal loss budget is g·b + W·f. Necessity uses the inherited construction allocating arbitrary distinct losses; recovery within the interval would be a different model.

For one segment from epoch 0 through delay h, let S(h) be the set of common names still retaining their choices through h. S(h) shrinks while the worst loss allowance grows. For all delays through H, the pair condition is equivalent to the last test:

> |S(H)| > a + c + b + (H+1)·f.

[Retention](proof/Retention.lean) proves this endpoint test. With a finite roster and all retention times finite, arbitrary late rivals cannot be excluded by this mechanism alone. Even with perfect retention, a positive accumulating mobile budget eventually breaks the uniform cut. With lasting locks and only bounded static faults, an unbounded comparison horizon can work. These are statements about the specified loss process, not predictions about fault rates.

## 3. From a local test to unbounded succession

The [prior executor study](https://github.com/effacermonexistence/rcc-lean/tree/09b856bd191271453013755f8ea8f03a0e0536d5/research/rcc-executor-succession) took two obligations as premises: compliance of ledger transitions and evidence at reservation. [OldAuthority](proof/OldAuthority.lean) replaces them on reachable edges by explicit predecessor-side mediation and detector obligations:

- Bind each actual activation to its parent, operation and exact child, under the parent's currently installed rule. A silent replacement still needs authority.
- If the command or handoff is wrong, reservation evidence is missing, or the next charter is not qualified, a corresponding guaranteed detector set must actually withhold support. Such sets must be justified independently of the proposal.
- Count actual time and capture every output. Start from one qualified initial charter and accounted initial debt.

For any realized edge from a qualified parent, a violation would require a support set that both hits and avoids its detector set. Therefore the ledger obligation, evidence at reservation and qualification of the child all follow. Induction extends this to every reachable history. The analytically restricted machine used in the proof loses no reachable edge from that start. By the inherited deadline theorem, with request R, issuer response bound B, lifetime W, clock allowance J and terminal lag L, there are no modeled emissions at reached ticks t ≥ R+B+W+J−1+L. This is conditional on the original binding, issuer, timing and mediation hypotheses. Clock progress and actual service do not follow from a silent trace.

The pair argument applies to competing approvals that may actually coexist, not alternative simulations in isolation. It excludes distinct conflicting activations when the recorded non-equivocation constraint holds. Duplicating an already approved identical activation still requires separate one-shot consumption and retirement of the old writer. [Inherited overlap proof](proof/Overlap.lean)

## 4. A concrete constructive witness

[Carousel](proof/Carousel.lean) and [Rotation](proof/Rotation.lean) specialize the detector duties. The four roles check subsets of command legality, authorization evidence, the proposed omission allowance and ledger transfer. Each checks three of the four predicates. A proposal may request any natural omission allowance. Qualification for this family is exactly an allowance of at most one. The transition checks the old rule, not the candidate's preferred threshold. Each correct role's choice refers to one complete proposal and is fixed for that parent; one faulty role can support multiple proposals. The slot counter and clock relation are independent premises.

The construction proves predecessor coverage, rejection of an unqualified amendment, uniqueness of the next complete choice from a reachable parent, and preservation of the inherited conditional stop bound. A normal-service example alternates three and four required endorsements, changes the full logical roster at every transition, and can produce a fresh authorized result at each natural cycle. The normal example does not simultaneously assert a stop. It is a service witness, not measured intelligence improvement. Three votes suffice when three correct reviewers agree and one withholds. Unanimity can stall in that same case.

**Why disjoint generations can work:** alternatives for one slot are resolved by the same incumbent before authority changes. Separate generations are not competing for that slot. The proof uses fresh logical identities, not an unbounded collection of physical devices. Labeling them with eight alternating positions is possible; safely reusing those positions requires isolation of earlier authority, not proved by the labeling lemma.

## 5. Reduction to prior work

We inspected [Alpos, Cachin, Tackmann and Zanolini, *Asymmetric Distributed Trust*, §§4.1–4.2](https://arxiv.org/html/1906.09314#S4). In [PriorQuorums](proof/PriorQuorums.lean) choose mandatory supports as complements of fail-prone sets, use no single-edit condition and take K to be the complement of a fault set in both downward closures. The pair condition says precisely that the two fail-prone sets and this joint set do not cover all identities. This is the paper's B³ condition (Definition 5, Theorem 4); with one viewpoint it reduces to the symmetric Q³ condition (Definition 2, Lemma 1). The Lean equivalence is to these set conditions, not a reimplementation of that paper's protocols or its entire specification.

Adding a blind invalid-edit world can break validation while the pair condition remains true. This is a separate application obligation, not evidence that established quorum mathematics is incorrect. The results use intersection, covering, state refinement and induction. The research value here is the explicit composition and falsifiable examples, not a claim of first discovery. See also [*Consensus Beyond Thresholds: Generalized Byzantine Quorums Made Live*](https://arxiv.org/abs/2006.04616) for generalized quorum implementations; its abstract does not establish performance of this model.

## Reproduce

Extract the ZIP. Use Lean 4.19.0 with Std on PATH and Python 3.12. No API, live service, credential, instrument or external machine is required.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Optional offline UI regression with a locally installed Chrome and Playwright
node check-viewer.cjs
~~~

Open Sandbox.html locally to vary the ballot rule and the two cuts. [Data schema](DATA.md) · [Compared tables](evidence/proof/summary.json) · [Types](evidence/proof/types.log) · [Axiom audit](evidence/proof/axioms.log) · [Negative controls](evidence/proof/negative.log) · [Parent pins](basis.json) · [Inherited notices](notices/REUSE.md).

The verifier checks the source inventory, compiles every module in a new directory, compares printed dependencies to a flattened zero-trust build, checks the intended negative failures and regenerates every finite table and dashboard payload. The simulator is an abstract ballot experiment, not emulation of a particular deployed AI, firmware or physical system.
