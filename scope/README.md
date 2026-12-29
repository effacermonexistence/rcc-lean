# RCC 1.3.1 · Semantic scope and quantifier correction

**Ben Bae (OmarAGI)** · **Lua (AI collaborator)** · **Omar AGI**

[한국어 보고서](README.ko.md) · [Countermodel audit](COUNTERMODELS.md) · [Theorems](INDEX.md) · [Paper, §§13A–D and 14A](../paper/rcc.pdf) · [Verifier](../REPRODUCE.md) · [Build record](evidence/verification.txt)

## 1. Original proposition and later clarification

Part 1C §3 addresses an observer with incomplete access to the internal state producing its inference (A1), incomplete access to its containing environment (A2), no complete, stable and globally authoritative frame (A3), and pressure to predict or act under uncertainty (A4). Its claim is a limit on what local state alone can guarantee across **all inputs, contexts, environments and time horizons**: global correctness, global coherence and permanent freedom from structural failure. Section 0 also speaks of certification. A false guarantee cannot have a sound certificate; inability to certify a fact is not proof that it is false.

The later author clarification treats **Collapse as the umbrella category of structural inference failures arising from informational constraints**. It excludes infinite failures on every trajectory as the foundational interpretation. Neither a random wrong answer nor every response to uncertainty is a structural event. The [archived executable envelope](../fidelity/lean/RCCOntology.lean) includes an information-conflict loss and a separately witnessed process-loss branch. It is a lower envelope, not a complete characterization of the original concept.

The original recurrence sentence, retained verbatim, is:

> over open-ended operation, collapse signatures recur

This is an affirmative recurrence statement about **signatures**. It is not rewritten as mere possibility, the recurrence of all seven signatures individually, a stipulated rate, or almost-sure failure. The source does not uniquely specify the quantification over policies, runs, detectors or distributions. The clarification rules out one reading; it does not select a unique remaining quantifier. [Source locator and hashes](source.json). The private text was checked locally; a public reader can check the math but not authenticate an unavailable source from its digest.

## 2. Fix a domain before using “inevitable”

Let p be an admissible policy, r an admissible infinite run, n a natural time, and F(p,r,n) a realized event. The run class is common to the policies unless explicitly specified otherwise. Let B(p,r) mean that for every cutoff k, some n > k has F(p,r,n). All domains used for substantive interpretations are nonempty. A single execution is not a distribution.

| ID | Proposition | Exact reading or test used here |
|---|---|---|
| Q1 | Structural incompleteness | In the fixed information proxy there are different states that agree on **all** accessible channels. A hidden difference need not change a given answer. |
| Q2 | No universal correctness guarantee | No admissible local rule is right at every required decision. For all Boolean questions and unrestricted rules on a fixed view this is equivalent to Q1. A restricted workload may escape. |
| Q3 | Persistent structural possibility | Specify which contexts remain exposed. Global time-slice test: at every active time, each policy admits a possible failure somewhere. Stronger reachable-prefix test: after each admitted prefix, there is a compatible continuation on which it fails now. In the binary game we test this at every reachable prefix via forks. |
| Q4 | Arbitrarily late failures | For fixed p: ∀k ∃r ∃n > k F(p,r,n). The run may change. The policy-uniform formulation prefixes ∀p. |
| Q5 | An execution with infinite failures | For fixed p: ∃r B(p,r). The stronger, policy-uniform question studied here is ∀p ∃r B(p,r). The witness need not work for another policy. |
| Q6 | Infinite failures on every infinite execution | For fixed p: ∀r B(p,r). For the entire class: ∀p ∀r B(p,r). This is **not** the foundational claim. |
| Q7 | Almost-sure infinite recurrence | For fixed p and a specified law μ: μ{r : B(p,r)} = 1. The fixed-law, policy-wise version is ∀p μ{r : B(p,r)} = 1, not one shared set of full measure. |

Do not infer any of Q4–Q7 merely by naming the four conditions. In Q3 time-slice and prefix tests are explicit operational choices, not definitions retroactively attributed to the original text. If exposure ends, a claim conditional on continuing exposure cannot force arbitrarily late losses. If it persists at every prefix in the game, Q4 follows. The single-pulse class separates these two Q3 tests.

**Three immunity questions.** Keep F and the domains fixed.

- From the outset: ¬∃p ∀r,n ¬F(p,r,n), classically equivalent to ∀p ∃r,n F(p,r,n). This is historical I1/I2, not a frequency claim. It is not generally Q2, which is about correctness.
- No common safe tail: ¬∃p,k ∀r ∀n > k ¬F(p,r,n). This is policy-uniform Q4 (historical I3).
- No policy with a safe tail on each run: ¬∃p ∀r ∃k ∀n ≥ k ¬F(p,r,n). This is policy-uniform Q5 (historical I4). See [tailDistinction](lean/RCCCounts.lean#L66).

A violation of any necessary conjunct rules out a joint guarantee. It does not separately establish incoherence, a particular manifestation, or a structural loss. For example, a rule that always holds may avoid wrong commitments but fails to answer. Historical I5 corresponds to policy-uniform Q6. Historical I6 used finite sampled indices and allowed a policy-specific draw; it is not a general measure construction. Historical I7 and I8 address tagged occurrences, not Q7. [Original definitions](../fidelity/lean/RCCInevitability.lean).

## 3. What Lean proves

**Same game throughout.** A is a set of infinite binary streams. At n, p sees the exact earlier bits and commits to a bit. There is no side information about the current bit. A fork means that both next labels have admissible continuations after that prefix. The unmodified [event](../fidelity/lean/RCCRecurrenceBridge.lean) here is a wrong commitment **at a fork**: a correct compatible twin witnesses the structural loss. The process-only branch is impossible because the two views in this submodel are identical. See [eventAt](lean/RCCPersistence.lean#L43). Wrong predictions outside forks are not silently counted as structural events.

- **Guarantee.** One conflicting prefix is necessary and sufficient for no predictor to be perfect. In this game the existence of such a prefix also rules out permanent structural immunity. These are separate proofs, not a definition of errors as Collapse. [Guarantees](lean/RCCPersistence.lean)
- **Persistence versus count.** Admit all streams and always predict zero. Every prefix admits both next bits. The exact sequence of realized losses is the input sequence. All zeros give none; m initial ones followed by zeros give precisely min(m,N) losses before N, and all ones give N. Ones only at positive square indices give infinitely many losses but zero limiting density by elementary counting, not a separately compiled limit theorem. [Counts](lean/RCCCounts.lean)
- **Q4 without Q5.** Even the family of streams eventually equal to zero forks at every prefix. Every policy has arbitrarily late witnesses, yet the constant-zero policy has only finitely many losses on every admitted stream. The family need not admit the infinite limit of its finite adversarial prefixes. [Persistent yet finite](lean/RCCPersistence.lean)
- **Q5 without Q6.** All streams support a recurrent path for every predictor. Each individual path also has a predictor that matches it by history length. No nonempty admissible class can satisfy policy-uniform Q6 for this unrestricted policy class. This does not construct one perfect predictor for all streams.
- **Signatures.** On the all-ones path the zero rule suffers structural loss every step, yet none of the seven narrow detectors fires with the specified identical comparison trace. This rejects automatic detector coverage. It need not reject a different, independently justified measurement of a signature. [silentLosses](lean/RCCNullRecurrence.lean#L94)

## 4. Conditions for recurrence

**Deterministic, exact in this model.** For all mathematical deterministic history rules, policy-uniform Q5 holds **if and only if A is uncountable**. An individual policy may still fail infinitely often on a countable class. Fix a predictor: encode each path with finitely many structural losses by a finite prefix after its last loss. Two such paths with the same chosen prefix cannot diverge later: at the first difference, the same prediction loses on one branch. Thus the exceptional set injects into the natural numbers. Conversely, given a countable list, use its first prefix-compatible entry. Earlier incorrect candidates are eliminated after finitely many observations per true path. The list need not be computable. [Proof](lean/RCCRunSize.lean) · [Related classical result: Belot, Propositions 3.1–3.3](https://arxiv.org/pdf/2005.04791#page=7).

The earlier [nonempty closed branching core](../fidelity/lean/RCCQuantifierBridge.lean) remains a sufficient witness. It does not require closure of the whole class. We do not impose closure, an i.i.d. adversary, persistent errors, or a positive failure rate as definitions of incompleteness.

**Probabilistic, exact in this model.** With the same class and a single fixed countably additive law with measurable singletons, policy-wise Q7 holds **if and only if each individual path has probability zero**. The Lean result [perRuleIff](lean/RCCNullRecurrence.lean#L56) assumes only an abstract proper family of small sets closed under subsets and countable unions. Every policy’s exceptional set is countable. Conversely, each singleton lies in the exceptional set of a matching predictor. Instantiating small sets by subsets of measurable null sets is the mathematical bridge, not a new Lean development of measure theory. In this setting the exceptional sets themselves are measurable because they are countable. A point mass on a matching path defeats Q7. One full-measure set working against every predictor is impossible. [No shared set](lean/RCCNullRecurrence.lean#L61).

**General processes, analytical only.** For fixed p, a probability law, an increasing filtration, and events Fₙ measurable by step n, Lévy’s conditional Borel–Cantelli theorem equates infinitely many occurrences almost surely with divergence of the sum of the preceding-history conditional probabilities almost surely. Independence is not required. A positive conditional lower bound on infinitely many predictable opportunities suffices. Positive risks with finite sum do not; constant positive marginal risk does not suffice either (one initial fair coin enables every later event or none). [Theorem and assumptions in Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Probability/Martingale/BorelCantelli.lean). This external theorem is not imported into our Lean build.

## 5. What remains open

To test the recurrence sentence define indicators Sⱼ and specify the stream class or law. Recurrence of their union on a run is ∀k ∃n > k ∃j Sⱼ(p,r,n). Requiring each j to recur is stronger. Requiring all seven at the same times is stronger still. Repeated occurrence at least twice and unbounded recurrence are also distinct. Put the chosen event into Q4, Q5, Q6 or Q7 only with explicit quantifiers. Coverage of each realized structural loss by at least one detector transfers recurrence to the union, not to every detector. The source does not identify one of these as its unique precise interpretation. The author's clarification does not supply a probability law.

The original causal, epistemic and institutional meanings of the four conditions are not all encoded by the earlier hidden-feature and no-decoder tests. The universal claim about real humans or AI systems, an empirical rate, detector completeness, and recurrence of each signature remain unproved. No proof of academic priority is asserted.

## 6. Counterexample verdict

**No direct refutation of the clarified foundation was established in the material audited.** The earlier synchronized loop defeats mere embedding as sufficient; the public-coordinate models defeat arbitrary workload transfer; the pulse and eventual-zero classes defeat recurrence shortcuts; the silent detector cases challenge automatic signature coverage. None supplies a locally guaranteed permanently immune observer under the original full premise and domain contract. This does not establish that such a counterexample cannot exist.

[85 cases and controls](COUNTERMODELS.md) · [Individual premise fields](countermodels.json) · [369-declaration crosswalk](inventory.json) · [Falsification tests](../FALSIFY.md). Classification is a human-readable interpretation of the formal statements, not a theorem mechanically validating the source prose.

Code: [MIT](../LICENSE). Exposition: [CC BY 4.0](../LICENSES/CC-BY-4.0.txt). No benchmark regeneration or change to the original executable event.
