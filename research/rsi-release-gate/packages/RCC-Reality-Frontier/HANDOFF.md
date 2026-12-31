# Independent challenge · RCC Reality Frontier

Please verify the outer SHA-256, unpack, and run `python3 -B verify.py` with Lean 4.19.0 and CPython 3.12 on a separate host. Review originals/ and source.py. No private information or provider calls are needed. This package does not authorize publication.

- Source: Reality 87f98ac760f162a21c1088bce847ab2b54202a74. Original ZIP 9236f6e442345d20209efbf29f97446735468cc96cb1e986106aeb1c02abfdf9.
- Inherited merged parent: RCC-Autonomy-Frontier, SHA-256 d055f776b12555329fb69c470bf7f9544d0264da6ba0ea21ae4fc43f891d1a3c. Five-Rate, Moving, Autonomy and six Minimum Trust modules are already inside.
- Count 887 + 15 + 26 + 114 = 1,042 theorem/lemma declarations. Do not sum ancestor totals. The two temporary module aliases are documented in README.md.

## Try to falsify, in order

1. **Coverage:** [fixed-tag criterion](proof/Fibers.lean) and [pooled implementations](proof/Hulls.lean). Can a semantic proof with two labels be converted into an effective link verifier? Distinguish a spurious tag alias from a real allowed switch. Audit the six omitted checks in [Drop](proof/Drop.lean).
2. **Evidence:** [noWitness](proof/BlackBox.lean) versus [Seal.symbolic](proof/FiniteSeal.lean). Check the finite support premise per successful witness. Try a source-level rule invariant under all changes outside that support. Explain why that is or is not point inspection.
3. **Prices:** [ProbeTree.adaptive](proof/ProbeTree.lean) and [staticIff](proof/ProbePrice.lean). For a known zero-signature safe class, search for any fixed query menu and unequal error budgets violating a + τ(b+1). Compare to the earlier survival game; nominal identification is not full identification. If changing the world mid-query, using persistent corrupt identities or unequal costs, flag the changed premise.
4. **Roster:** [Roster.exactWindow](proof/Roster.lean). Check whether the two extreme rosters explain the same full reply when n≤L+f+g. Distinguish roster uncertainty from a known, fresh membership list.
5. **Joint law:** [Integrated](proof/Integrated.lean) and [Sustain](proof/Sustain.lean). Try to separate the bookkeeping history from the execution history. Does a hidden refund, a hidden branch, an unmatched actuator or a shared unpriced processor invalidate the application? Check the exact 3, 5 and 7 limits and what each counts.
6. **Priority:** look for exact reductions of the adaptive multicover identity and the changing roster price. A paper on a neighboring question or a failure to locate prior art is not a priority finding.

Return discrepancies, exact failed assumptions and the strongest remaining statement. Distinguish semantic existence, checked executable computation, physical evidence and empirical intelligence growth.
