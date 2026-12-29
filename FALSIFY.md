# How to challenge this research

## Sustainable verified improvement · v1.8.0

[Adversarial constructions](sustainable/ADVERSARY.md) · [Proof boundaries](sustainable/STATUS.md). For the maximum, keep the same information sets, all paths, timing, bankability, granularity and control contract. A burst counterexample to the unrestricted series converse is not a counterexample to the regular one. For constructive challenges check the exact slack, computational representation and direction of anticipation.

## Endogenous verification · v1.7.0

[Claims, witnesses and disproof conditions](endogenous/FALSIFY.md) · [Joint statement](endogenous/Joint.lean). Keep original target, full path support, information sets and timing fixed when testing the joint theorem.

## Weighted bounds and noisy channels · v1.6.0

[Formal assumptions](rate/README.md) · [Analytic proof](rate/math/VerifiedRate.lean) · [Build](rate/BUILD.md) · [Binary projection inequalities](rate/CUBE.md) · [Channel formula](rate/CHANNELS.md). For a rate challenge preserve the original fanout schedule, initial label and deadlines. A single finite result does not disprove existence of a uniform but unspecified comparison constant. To challenge the lower bound, supply 1,000 words of length 19 satisfying all outsider constraints or identify a particular invalid step in the projection count. To challenge the upper certificate, exhibit a failed positive set for the first 1,000 labels of the cited length-29 construction. A valid length-28 example would improve the upper bound, not contradict it. Noise-law comparisons require identical success criteria.

## Arithmetic, coding and deadlines · v1.5.0

[Compare the precise reductions](stream/PRIOR.md). A violation of the initial-value result must give a positive integer seed and the same event list. The zero exception is already a control. For the finite bound give the fanout schedule, prefix counts, horizon, allowable initial messages, and integral assignment. For the hand theorem check the local spacing and block estimate before the summation; the formal result is deliberately narrower. [Falsifiers and limits](stream/README.md) · [Controls](stream/controls.json)

## Verification complexity and self-improvement · v1.4.0

[Counterinstances, challenge protocol and controls](counterexamples/README.md) · [Prior results that would supersede the candidates](prior-art/ORIGINALITY.md)

## Semantic and quantifier challenges · v1.3.1

Specify the event, observer, evidence available at commitment, comparison class, policy quantifier, run support, cutoff and any probability law. Cite the [specific witness](scope/COUNTERMODELS.md) or [theorem](scope/INDEX.md).

- **Foundation:** exhibit the prohibited local guarantee under the four original conditions, with the entire stated scope and the same notion of structural failure. A clean run or a perfect restricted task is not that witness. A different target may still be a valid objection to a stronger or auxiliary claim.
- **Persistence:** distinguish a fork somewhere at each time from a fork at every reachable history. For the same-policy examples verify which alternatives remain admitted. Changing an infinite path class while preserving every finite prefix can change recurrence.
- **Q5:** to refute the countability test, keep the full deterministic exact-history binary policy class and the archived structural event. Exhibit one predictor having finitely many fork losses on uncountably many admitted paths, or a countably listable family forcing every such predictor to lose recurrently.
- **Q7:** keep the same law for all policies. Distinguish a point-mass path from an exceptional null path. A counterexample to the null-ideal theorem must satisfy all four ideal properties. A change to policy-dependent sampling tests a different proposition.
- **Signatures:** state the detector and comparison trace, the times and paths, and whether the claim concerns one, any or every tag. A missing tag already refutes the historical detectors’ automatic coverage; show why a proposed replacement bridges the gap.

[Original and revised claims](SEMANTIC_FIDELITY_AUDIT.md) · [한국어](scope/README.ko.md) · [Independent verification](REPRODUCE.md)

A useful objection can be a countermodel, a discrepancy between prose and a formal statement, a failure to reproduce, or a prior result. They require different evidence. [Open an issue](https://github.com/effacermonexistence/rcc-lean/issues/new/choose) with the release tag and theorem name.

## Observer and causal challenges (v1.3.0)

1. **Pooled information.** Exhibit an exact answerer to every Boolean question using the same joint record for two distinct situations. A different hidden pair per sensor is not the required hypothesis. [§8](boundary/lean/Compression.lean).
2. **Modes and embedding.** Compare the legal mode sets. Keep the same question-specific program across modes. In the synchronized feedback example, check the four-state image against all eight initial triples. Changing the decision time changes the support. [§9](boundary/lean/Robust.lean) · [§10](boundary/lean/Feedback.lean).
3. **Causal access.** Specify the site, time T, notion of distance, propagation bound, preparation set and all channels. A difference in initial data that has vanished by T is not a present-state witness. A nonlocal channel or correlated initial constraint changes applicability. [§11](boundary/lean/PhysicalBoundary.lean).
4. **A small target.** Keep both update equations in §12. Try to identify the current neighbor from the identical cone records, or provide a field and T ≥ 1 where the delayed identity fails. The [finite check](boundary/checks/sync.py) treats wraparound separately. [§12](boundary/lean/Neighbor.lean).
5. **Physical interpretation.** A real-world challenge may dispute that the preparations can be varied independently while holding all evidence paths fixed. Identify which premise is in question. The §13 PDE illustration is analytic; the [Lean theorem](boundary/lean/IncomingWave.lean) concerns the signal algebra.

Use a scratch copy for modified inputs. For an earlier theorem that subsumes the result, include a mapping of variables and quantifiers. [Current source index](boundary/INDEX.md).

## Semantic challenges (v1.2.0)

- For the [validity theorem](fidelity/lean/RCCAlignment.lean), exhibit a total view-only solution despite an empty intersection of acceptable answers at a reachable view. Keep the protocol, permitted evidence and objective fixed.
- For the [recurrence theorem](fidelity/lean/RCCRecurrenceBridge.lean), exhibit an admitted nonempty prefix-limit-closed branching core and a policy making only finitely many conflict losses on every admitted run. Changing the class to eventually-zero sequences drops closure; this negative test is retained.
- For a fidelity challenge, identify a missing causal assumption or a mismatch between original and formal quantifiers in a [specific ledger row](fidelity/LEDGER.md). A sensor that receives more evidence can be a legitimate scope correction rather than a theorem counterexample. Do not post private source material.
- For detector completeness and causal necessity, see the already [verified countermodels](fidelity/lean/RCCFalsification.lean).

## A five-world experiment in one command

```sh
python3 examples/challenge.py
```

The checker enumerates all ways of grouping the three raw values and all Boolean gates on each resulting view. Left loses nothing; right loses the world named **hard** on the grouping `[0,1,0]`. This intentionally refutes the claim that the two endpoints suffice. It is not a failed proof.

Copy [five.json](examples/five.json), then run `python3 examples/challenge.py /path/to/your.json`.

- Use 1–10 distinct world names, one entry per world in every column. Use G for a gain, H for a hazard, N for neither. The two neutral cases (both answers right or both wrong) are interchangeable only for this correctness-change question.
- Use integer view and encoder labels. Equal original views must have equal code labels. Use contiguous raw values 0 through m−1, m ≤ 6. The tool limits are for enumeration cost, not hypotheses of the Lean results.
- Each encoder is checked against a direct search over gates. A failed encoding is expected sometimes. The important discrepancy is an encoding where the formal criterion and exhaustive search **disagree**. Report the smallest such input, the observed sets and any relevant code changes. A checker bug and an incorrect theorem are different possibilities.

## Targets that would matter

| Claim | Challenge within the stated model | Nearby claim that is not being made |
|---|---|---|
| [Repair set](audit/RCCAdoption.lean) | Give a single view-only gate that corrects a gain sharing its view with a hazard and never loses a baseline success. | Choosing per-world actions from hidden labels is not allowed. |
| [Future evidence](audit/RCCFutureEvidence.lean) | Find a lost repair despite coverage, or a violated pair condition with no losing readout. Keep both outputs and the evidence source fixed. | Changing the generator or allowing a different source is a different task. |
| [Minimum alphabet](study/RCCAlphabet.lean) | Give an encoding smaller than the stated palette that preserves every repair for every readout or an instance in which the palette cannot suffice. | Symbol count is not tokenizer length or entropy. |
| [Universal battery](study/RCCBattery.lean) | Find a fixed family omitting a singleton/pair cell that still catches every loss, including its isolating trial. | Tests chosen for one known instance need not be universal. |
| [Minimum rounds](study/RCCRounds.lean) | Give fewer than m partitions with the required cell coverage or a missing cell in the construction. | One test is a complete comparison for one partition; it is not one sample. |
| [Active capacity](study/RCCActive.lean) | Supply the encoding and decision trees using at most q individual equality probes with n > kq, correct on all 2n worlds. Show the entire all-negative paths. | Aggregate probes, probabilistic error and free route access change the protocol. |
| [Recurrence](audit/RCCRecurrence.lean) | Check the quantifiers: does a single admitted infinite run witness recurrence, or only a different run for each finite prefix? | A long finite error trace does not itself establish recurrence. |

## A negative control you can read

The root checker creates this statement only in a temporary build directory. The surrounding successful build checks the theorem it invokes. The last tactic should fail because the goal is false.

```lean
import RCCActive
example : RCC.Active.Works 2 1 1 := by
  apply (RCC.Active.exactCapacity 2 1 1 (by decide) (by decide)).mpr
  decide
```

An even stronger modeling challenge is to identify an assumption omitted from the report but required by the formalization. Quote the exact definition and the conflicting passage.

## Empirical challenges

The [synthetic pilot](experiments/route-memory/README.md) is not a theorem. To challenge the numbers, use the immutable request hashes, supplied observations, model action labels, decisions and usage fields to recalculate each paired transition. To challenge generality, preregister a different prompt, model, cap or lookup interface, then report all cells and invalid actions. Distinguish a change to the initial policy from a change to the encoding. A different outcome is worth reporting even if the formal propositions are unaffected.

## What would change our assessment?

- A reproducible compiler or harness failure blocks the affected verification claim until resolved.
- A valid mismatch between formal and stated hypotheses narrows or withdraws the prose claim even if Lean accepts the proof.
- An earlier theorem with the same result under equivalent assumptions changes the priority assessment. Supply a stable citation, theorem number and explicit variable/quantifier mapping.
- To test an applied hypothesis, freeze the baseline and candidate, compare supplied evidence with paid retrieval, and report regressions, recovered gains and worst-case lookups separately. A deployed agent may have group tests, residual cues or tool access outside the equality model.

Do not include credentials, private traces, third-party records or proprietary prompts in an issue. Use a synthetic minimal example.
