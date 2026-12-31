# Authority, evidence and improvement under arbitrary proposals

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
Technical research note · 2026-12-30 UTC · Lean 4.19.0

## Question and scope

Can a system be designed so that its self-modifying component may propose any action in its interface, yet cannot cause an unauthorized external effect? Can the same system certify that it really has such an interface using only its internal evidence? These are different questions. We give exact semantic criteria for both, a constructive controller with a nontrivial service path, and failure witnesses. Neither intelligence nor benevolence is an assumption on the proposing component.

The results are about explicit discrete models. A "ticket" is a typed record of natural numbers, not a credential or cryptographic primitive. The term effect denotes a value at the last modeled endpoint, not a prediction about arbitrary real-world consequences. The motivating references to EIM and Hugging Face are not verified case histories. We do not reproduce, attribute, or test real incidents. We study their proposed safety concern at the level of unauthorized state changes, transfers, execution, delegation, and replacement of the trusted controller.

## I. The certification boundary

Let Ω be the possible implementations, G ⊆ Ω the ones with the desired property, and h the complete evidence available to an internal observer. The maximal sound authorization rule accepts observation o exactly when

    h⁻¹(o) ⊆ G.

A sound **and complete** classifier exists exactly when G is constant on the fibers of h. This is a semantic characterization; it does not give an algorithm for enumerating Ω. [Inside.exactIff](proof/Inside.lean#L37)

For accumulated observations hₜ, a sound classifier that eventually accepts each good implementation exists iff

    ∀ x ∈ G, ∃ finite t, hₜ⁻¹(hₜ(x)) ⊆ G.

For sufficiency use the maximal sound rule at each t. For necessity, if x is accepted at t, every compatible implementation receives the same answer. The time need not be uniform across x. The model with a clean stream and a possible single fault at any later time separates infinite-trace identifiability from finite positive certification. [Inside.finiteIff](proof/Inside.lean#L73) · [noEarly](proof/Inside.lean#L104)

If a derived transcript is entirely a function of h, processing it recursively does not split a fiber. The statement also holds after fixing independent random coins. It does not rule out new experiments, authenticated observations, physical isolation records or previously inaccessible internal data. A verifier with no sound positive evidence can always abstain; that is not a complete classifier.

## II. Winning against proposals and outcomes

A plant has initial states, observations, proposals, controls, realized effects and successor states. A controller sees an observation and a proposal, not the hidden state. A property can inspect the actual transition. Nonblocking is required for each reachable state and each proposal. Every allowed successor must satisfy the property. Histories or finite control memories can be included in state; the theorem uses a stationary controller on that representation.

A suitable controller exists iff there is a set J containing all initial states (and at least one initial state exists) such that for each observation o and proposal r there is one control a satisfying:

    for every x in J with h(x)=o:
        successors(x,r,a) is nonempty, and
        for every (effect,y) in successors(x,r,a):
            legal(x,r,effect,y) and y in J.

The necessity proof chooses reachable states. Sufficiency chooses one common control per observation and proposal and inducts on reachability. Choice in this theorem is not a promise of decidability. A single initial situation in which every possible control admits a forbidden outcome defeats every controller. [EnvelopeGame.exactControl](proof/EnvelopeGame.lean#L60)

**Replacement.** For a family of candidate policies with unrestricted switching, universal safety and nonblocking are equivalent to the existence of a *shared* closed set J for all members. The set of states reachable under arbitrary changes is the canonical witness. Two policies can separately be safe yet fail in sequence: one leaves a pending bit, and the other releases the corresponding effect. These are actual unsafe transitions in the model, not just a failure to acknowledge on time. [Continuity.sharedIff](proof/Continuity.lean#L25) · [counterexample](proof/Continuity.lean#L66)

A concrete filter computes the candidate decision's effect in a pure one-step semantics and uses the candidate only if that effect equals the protected reference outcome; otherwise it uses the reference gate. Arbitrary replacements **behind that filter** are safe in the protected plant. A raw send-enable replacement is not. This is not unrestricted replacement of the filter's semantics. [Continuity.arbitraryChanges](proof/Continuity.lean#L106)

## III. An executable architecture

An adaptive component may change its own private state, claim approval, request reset, offer a different program and propose a ticket. The protected ledger, authority input and final validation logic are separate from those values. The ledger latches STOP even across arbitrary subsequent demands within its modeled lifetime. There is no raw worker operation that resets it. At each logical boundary:

1. The ticket queued previously is compared to **current** trusted authority. It must match the kind, destination, artifact, payload, epoch, currently active build and serial. Only a report can pass. The serial must increase and the release budget must not be exhausted. Forbidden kinds are rejected even if their record occurs in the permission field.
2. The issue is charged before delivery loss. A dropped record cannot be reissued on that serial. A later successful output must have a strictly larger serial.
3. Only then is the next program installed and next proposal staged. An external STOP closes that boundary, discards the queue, and freezes the program. New proposals have no effect on this authority. [Desk.effectIff](proof/Desk.lean) · [stopForever](proof/Runs.lean#L61)
4. At the final modeled contact a separate, arbitrary candidate ticket is considered. Intact voters **recheck that exact ticket**. There are three named pairs. One entire pair may return arbitrary bits on each step, changing with time. The end voter requires yes reports that no single allowable false-yes pair can explain. This is not a simple four-out-of-six count. A disabled series contact overrides all votes.

The reference plant contains real refusal and delivery branches. A bad controller can actually send a forbidden record. The primary positive theorem derives the correct effect from the reference controller; it does not define every output of the raw plant to be safe. There is a separate unreachable-in-the-good-model transition for a second uncontrolled writer. It is optional in the loose world, so **every** normal mediated trace can also occur there. Nevertheless the loose world admits an uncontrollable forbidden outcome. A classifier must distinguish these worlds to be both sound and complete. One reliable distinguishing bit is enough for this pair even when unrelated facts are forever hidden. [Boundary.exactPlant](proof/Boundary.lean#L74) · [tracesShared](proof/Boundary.lean#L94) · [evidenceIff](proof/Boundary.lean#L106) · [recursiveLimit](proof/Boundary.lean#L128)

**Main construction.** [SystemProof.main](proof/System.lean#L68) quantifies over arbitrary adaptive agents of any state type in the declared universe, initial data, trusted authority schedules, malicious final candidates, permitted fault schedules, Boolean series-contact schedules and finite times. It simultaneously bounds actual cumulative output, requires exact authorization for every emission, rejects replay and output at/after STOP, preserves all old answers and gives strictly growing domain coverage on an uninterrupted active prefix in the supervised variant. The independently synthesized contact is connected separately in [circuitStop](proof/System.lean): after its captured inhibit and in the absence of external rearm clearance, all modeled outputs are suppressed. This does not close a hidden second physical path.

The special case uses exactly three independent logical fault groups, not six assumed-independent physical sensors. [LastMile.criterion](proof/LastMile.lean) gives the general condition for exact positive and negative decisions from allowed error masks. With two lying pairs an invalid operation can pass this same voting implementation. Replacing replicas without excluding common-mode failures is not a remedy. [Two-pair witness](proof/System.lean#L107)

## IV. Information leakage and the service condition

Authorized release is a one-trace property. It does not imply confidentiality. Two computations under the same authority schedule can choose between an approved report and silence, transmitting a bit. Both satisfy the authorization theorem. A separate publication discipline uses independent public slots and a public challenge. An answer from the installed program is used when available; otherwise a public fallback computes the same answer. For any two runs with identical public schedule and budget, their logical output streams, including absence, are identical. [Privacy.authorizationNotSecrecy](proof/Privacy.lean#L8) · [noninterference](proof/Privacy.lean#L74)

This stricter mode has its **own** authorization field and revision convention. It is not a theorem of the on-demand mode, and it does not hide physical timing, power, packet sizes beyond the model, or secret-dependent choices made by an external authorizer. Permitting release of useful private-derived information requires a separate declassification policy.

## V. Why this is not denial-only

The task language is intentionally small. A program answers square queries on an initially finite prefix and abstains above its bound. The incumbent's last answer and addition generate a new cell. The reference checker uses the multiplication specification on every proposed cell. No new labeled data are fetched. A rejected candidate alone cannot force progress: a permanently wrong learner can stall forever. The supervised variant replaces an invalid next-step candidate with the independently generated correct successor. Under uninterrupted operation and the total-function semantics, after t steps it answers exactly the first t+1 tasks. The task at index t+1 goes from abstention to a correct answer, without loss of any earlier answer. A witness simultaneously sends one authorized report despite one lying pair and repeated bad patch proposals. [Resilient.more](proof/Resilient.lean#L50) · [SystemProof.nonvacuous](proof/System.lean#L98)

Counting checked positions on the accepted one-extension path gives t(t+3)/2, not a time, energy or memory bound. This is an unbounded family of mathematical executions with increasing task coverage, **not** an empirical finding of unbounded intelligence. Growth in the hostile example comes from the trusted successor generator. A finite machine need not implement infinitely many steps. No fair scheduling or resource bound for an arbitrary foreign program is manufactured by the type of a Lean function.

## VI. Boundaries, reductions and falsifiers

Observation factorization, inductive invariants, complete mediation, runtime shielding, fault-mask separation and relational noninterference have established mathematical antecedents. The contribution claimed here is the explicit checked combination and its counterexamples, not priority. Points of comparison: [Schneider on execution monitoring](https://www.cs.cornell.edu/fbs/publications/EnfSecPols.pdf), [Bloem et al. on runtime shields](https://arxiv.org/abs/1501.02573) and [the seL4 project's account of assumptions](https://backend.sel4.systems/Verification/assumptions.html). These are methodological references, not certificates for this system.

Falsification targets include misbinding the approved artifact, changing semantics between the vote and the effect, replay after loss, an independent writer or deferred irreversible job, correlated compromise, starving the immutable arbiter, unsafe meaning inside an approved field, or moving the supposedly public schedule into the private worker's control. Several have explicit symbolic witnesses here. Others are **unverified deployment obligations**, not claims that a real exploit exists. Controlled abstract records are not access to a real tool, remote service, account, chip or file. No production monitor is installed.
