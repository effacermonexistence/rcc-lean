# RCC: what can a local verifier guarantee?

[한국어 판정서](AUDIT.ko.md) · [Proof map and prior work](PRIOR-WORK.md) · [Lean transcript](evidence/verification.txt) · [First proof package](original/)

This is a mathematical audit of claims about an observer that has to act on partial information. It is **not** a proof of the whole RCC theory. The results include counterexamples to stronger readings. All results are deterministic, with explicit domains; no measured model or benchmark performance is inferred.

## Findings

1. **Universal correctness.** If the same question and final information can require different answers, a forced local answer cannot be right in both worlds. With a fixed incomplete observation and *all* Boolean tasks admissible, at least one task has this obstruction. A restricted family, even an infinite one, can instead be solved exactly. The distinction is about the available tasks, not intelligence or model size.
2. **Recurrence.** A continuing possibility of error is not continuing error. Two classes can admit exactly the same finite histories and disagree on whether each predictor has one admissible run with infinitely many errors. See [the horizon proof](RCCRecurrence.lean).
3. **Adoption.** In a fixed two-output trial, correcting every available gain without breaking any baseline success is equivalent to a partial binary classification problem. [The reduction goes both ways](RCCReduction.lean). This is not offered as a new foundational impossibility theorem.
4. **Future evidence.** We derive a criterion for when a compressed view preserves every safely attainable repair under *all* deterministic disclosures of a fixed evidence source. It is enough to test membership in each pair of evidence values. Testing just the two extremes, no evidence and complete evidence, is not enough. This is a research extension developed for this audit, not a historical premise or a priority claim.

## 1. What the four conditions buy

We model internal opacity and external blindness as distinct states that share a view but disagree respectively on an internal and an external feature. A local frame cannot decode the full state. A policy sees only a question and its view, and may be required to answer rather than abstain. These are explicit interpretations, not independent axioms. Under this reading even one hidden feature prevents exact state reconstruction.

For a nonempty answer type, the existence of an unrestricted correct answer function is characterized by

$$
\exists f\;\forall q,s:\ f(q,V(q,s))=A(q,s)
\quad\Longleftrightarrow\quad
\forall q,s,t:\ V(q,s)=V(q,t)\Rightarrow A(q,s)=A(q,t).
$$

This is an existence criterion, not an efficient algorithm. A countermodel has two hidden bits and a visible natural number. Allow every Boolean question about that number. All four conditions hold and every allowed question is answered exactly. If instead uncertainty means *different required answers under the same observation*, the missing premise was already included in the definition. It must not be counted twice. No theorem here derives seven distinct behaviors from four natural-language conditions.

## 2. What an infinite run changes

Let a policy observe the entire past before predicting each bit. Compare **all binary streams** with **streams that eventually stay at zero**. Every finite prefix in either class occurs in the other. In the first class a stream can be constructed against each deterministic policy, making it wrong forever. In the second class the constant-zero policy is eventually right on every run. No single cutoff has to work for all runs. In fact, every finite test horizon admits a run in the second class with a mistake at every tested step, for any policy.

The order of quantifiers matters. A different witness for every finite horizon is not one admissible infinite witness. The reference class for an infinite run cannot be read from arbitrarily many finite tests alone. This is not a theorem about a stochastic failure rate.

## 3. Safe adoption and information

For each state, hold fixed a baseline, a candidate and the criterion for correctness. **G** is the set of possible improvements (only the candidate passes); **H** is the set of possible regressions (only the baseline passes). Other states are neutral. A gate maps the information actually provided to a choice between the two outputs. A gate is safe if it never turns a correct baseline into a wrong delivered answer.

A state is *repairable* if some globally safe gate fixes it. Write this set as

$$
P(V)=\{s\in G:\ \nexists h\in H,\ V(s)=V(h)\}.
$$

One gate realizes this entire set simultaneously. All gains can be kept exactly when no gain and hazard have the same view. An arbitrary number of deterministic reviews of that same view, retaining the view, leaves this information bound unchanged. This does **not** mean extra computation cannot improve a particular implementation.

The bound quantifies over possible gates. Its classical witness may use a complete mathematical specification of the worlds. It is not a deployable, label-free algorithm. Real evaluation needs a distinct check that the view contains no forbidden information and an actual gate implements the specification.

## 4. A pair test for future evidence

Fix a view V, an encoding C, and an additional source R. A future interface reveals f(R), where f is any deterministic function of R, the same before and after compression. The question is whether

$$
P((V,f(R)))=P((C(V),f(R)))
$$

for **every** such interface. The baseline, candidate, possible states and criterion are unchanged. The future interface is not allowed to change the underlying task. Gates may be chosen to suit each interface.

**Criterion.** For each gain s and hazard h with equal encoded views, there must already be a hazard r with

$$
V(r)=V(s)\quad\text{and}\quad R(r)\in\{R(s),R(h)\}.
$$

**Why sufficient:** if the later interface makes s and h indistinguishable after compression, it also makes s and r indistinguishable before compression. The supposed lost repair was not attainable to start with.

**Why necessary:** if r does not exist, reveal only whether the raw value belongs to that pair. The old view plus the bit separates s from every hazard, while the compressed view plus the bit cannot separate s from h. One bit witnesses a failure. The pair varies with the conflict; this is not one universal binary feature. For m possible source values at most m(m+1)/2 unordered tests including singletons suffice. This bound counts readouts, not runtime complexity.

### Four-world counterexample

| World | Type | Original V | Encoded C(V) | Raw R | Bit: R = 1 |
|---|---|---:|---:|---:|---:|
| easy | gain | 0 | 1 | 0 | 0 |
| hard | gain | 1 | 0 | 0 | 0 |
| oldRisk | hazard | 1 | 0 | 1 | 1 |
| newRisk | hazard | 2 | 0 | 2 | 0 |

| Evidence available | Repairable before | Repairable after |
|---|---|---|
| None | easy | easy |
| Complete R | easy, hard | easy, hard |
| Only R = 1 | easy, hard | easy |

The bit resolves the old collision, but compression creates a new one. At no point does adding evidence reduce the achievable set for a fixed representation. The loss is **relative to the uncompressed view with the very same disclosure**.

[Formal criterion](RCCFutureEvidence.lean) · [Concrete witness](RCCExample.lean) · [Equivalent conflict graph](RCCGraph.lean)

## Reproduce

Use Lean 4.19.0 and Python 3.9+ with no external packages. From the repository root:

```sh
python3 verify.py
# Or: python3 verify.py --lean /path/to/lean
python3 check_small.py  # optional separate finite check
```

The runner verifies the original ZIP against its frozen digest and compares all eight members. It compiles the original three and eight new Lean files in dependency order in a fresh build directory. Warnings are errors. Each public theorem has a checked `#print axioms` entry. The only allowed standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Lean's axiom documentation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/)

The separate Python check enumerates Boolean gates on four labelled worlds, all gain/hazard/neutral assignments, view partitions, coarsenings and raw-source partitions. It tests 72,900 configurations after quotienting out label names, not real-world frequencies. [Run receipt](evidence/verification.txt). No product code, provider keys, private policy text or benchmark answer sheets are required.
