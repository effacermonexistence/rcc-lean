# Counterexamples: which target actually failed?

**v1.3.1:** [Current reclassification, with A1–A4 for each witness](../scope/COUNTERMODELS.md). The following v1.2.0 register is retained as historical evidence.

[All declarations with source positions](LEDGER.md) · [Per-item A1–A4, scope and target fields](ledger.json) · [Revised proof index](INDEX.md)

A witness can be valid mathematics without satisfying the antecedent of the source proposition. None of the v1.0.0 witnesses supplies a full causal account of A1 or an independent global authority model for A3. None uses the new typed event. The entries below do not silently assume these missing properties. “Stronger” refers to the stated stronger reading under the relevant test model, not a proof ordering between English sentences.

## Earlier claim-target trials

| Original declaration | What the example checks | Consequence for RCC |
|---|---|---|
| [partialAccessCanStillBeExact](../audit/original/RCCBoundary.lean) | Two independent hidden bits, fixed projection, one public answer. | Compatible: an exact bounded task is explicitly allowed. |
| [restrictedFamilyExact](../audit/original/RCCScope.lean) | Public bit and its negation, same sensor. | Compatible: adding a second visible question does not require hidden information. |
| [hidden_noDecoder](../audit/RCCPremises.lean) | The feature differs on a single view class, preventing a full inverse. | Reduced proxy: dependency of formal assumptions only. Does not establish redundancy of A3. |
| [unrestrictedBarrier](../audit/RCCPremises.lean) | The task set contains all Boolean queries on the underlying state. | Conditional support. A separating question is available because of that quantifier. |
| [forcedConflict](../audit/RCCPremises.lean) | A conflicting answer pair and no holding are both supplied. | Conditional support, not a derivation of conflict from A1–A4. |
| [fourDoNotForceFailure](../audit/RCCPremises.lean) | Four proxies hold for an infinite question family about one public natural number. Hidden bits never affect answers. | Counterexample to Four implying failure on arbitrary restricted families. Not a direct refutation of open-domain non-immunity. |
| [holdIsSound](../audit/RCCPremises.lean) | No committed errors by refusing every question. | Compatible boundary: removes mandatory commitment. No useful coverage claim. |
| [atMostOneMistake](../audit/RCCPremises.lean) | Constant false on zero or one true pulse. | Defeats forced repeated mismatch on this class. |
| [perpetualAmbiguityWithoutRecurrence](../audit/RCCPremises.lean) | On the same quiet run, at each time there remains a different possible answer. | Defeats the stronger path inference. A pulse exhausts uncertainty on that alternative. |
| [possiblePersistentFailure](../audit/original/RCCDynamics.lean) | One oppositional stream per deterministic predictor; all infinite binary sequences admitted. | A worst-case witness. No sampling statement, no policy-independent adversarial path. |
| [possiblePersistentSuccess](../audit/original/RCCDynamics.lean) | A matching infinite stream for the same policy class. | Defeats all-runs error recurrence. Does not defeat existence of a bad run. |
| [recurrenceBoundary](../audit/original/RCCDynamics.lean) | Both opposite and matching histories. | Demonstrates the existential/universal gap for output errors. |
| [finitePrefixesAgree](../audit/RCCRecurrence.lean) | Full and eventually-zero stream classes agree on finite observations. | Counters identification of the infinite domain from finite data. |
| [recurrenceDoesNotTransfer](../audit/RCCRecurrence.lean) | One policy has only finite errors on each eventually-zero path, unlike the unrestricted game. | Counters automatic transfer of single-run recurrence, not structural possibility. |
| [noUniformHorizon](../audit/RCCRecurrence.lean) | For each horizon one different eventually-zero path can defeat any predictor throughout that prefix. | An arbitrarily long failure history does not establish an infinite one. |
| [forcedFallback](../audit/RCCRecurrence.lean) | False baseline, all prefixes possible, no current label access. | An exact non-regression objective alone may force zero overrides. Derived decision problem. |
| [finiteRegressionsCanStarve](../audit/RCCRecurrence.lean) | Relaxing the baseline to only finitely many false positives still permits a tail of missed gains on one run. | A weaker safety requirement is not a guarantee of progress. Derived problem. |

Other checked controls: [hiddenTargetCannotBeGuaranteed](../audit/original/RCCBoundary.lean) changes the target but not the sensor; [soundGateMustHold](../audit/original/RCCScope.lean) concerns only disputed views; [collision_blocks](../audit/RCCAdoption.lean) concerns gain/hazard separation rather than brain states.

## Independent extensions

| Witness | Target rejected | What is held fixed |
|---|---|---|
| [noEvidencePasses, fullEvidencePasses, readerExact, oneBitFails](../audit/RCCExample.lean) | Endpoints suffice for every disclosure. | Four rows, same outputs and raw source. A single bit exposes the missed loss. |
| [staticMatch, leftAlways, rightNoSignal, rightFullSignal, bitSeparates](../study/RCCSeparation.lean) | Matched counts and endpoints determine robustness. | Five rows, two encoders, same per-symbol outcome counts. The joint source distinction matters. |
| [isolatingTrial](../study/RCCBattery.lean) | A universal fixed battery can omit a required singleton or pair cell. | Construct the trial after identifying a missing cell. Not a per-instance lower bound. |
| [allPassive, unasked, activeGap](../study/RCCActive.lean) | Equal passive repair sets bound active cost. | One source per route-or-absence family. Only single-location tests are available in the active experiment. |
| [Original negative control](../FALSIFY.md) | An exact two-route strategy with one symbol and one equality probe. | The actual arithmetic premise is false. Aggregate querying would change the test. |

## Revised adversarial matrix

| Case | Check or argument | Result |
|---|---|---|
| Deterministic constant, objective-preserving, forced, task-relevant hidden bit | lockedRuleFailsOnOne; stateCannotBeFixed | A true loss on one member, not all members; the adversary cannot fix one bad world for every policy. |
| Ordinary computation error | ordinaryError | Flip a completely known bit. Wrong without drift, fabrication or Collapse. |
| Goal switch with correct answer | driftCorrect | Unapproved change disappears under matched refinement. Correctness cannot exclude a process loss. |
| Made-up support, accidentally right | fabricatedButRight | Unsupported evidence and correct output coexist; not evidence that every hallucination is true or false. |
| Self-repair succeeds | successfulRepair | Explicit retry after wrong prior answer, final answer right, no required loss. |
| Hold when ambiguous | abstention; pressureCanHold | A response may be obligatory while a prediction is not. |
| Unlimited calculation at a fixed view | exactBoundary; sameViewRecursion | No amount of view-only deterministic processing separates a fixed collision. |
| Real evidence available but not yet queried | acquisitionMatters; questionDependent | Reading the relevant bit can restore exactness even though no single full-state decoder is provided by either question-specific feature. |
| Task-irrelevant, hidden internal data with complete relevant external answer | oldProxyStillInsufficient; boundedImmune | Even the revised event can be absent on a restricted exact task. |
| Proper subset of conditions | richDomain; hiddenNeedNotDrive | One hidden feature and a rich question set suffice for the exactness barrier. A hidden feature may be causally idle. No conclusion about the minimality of the original quartet. |
| Stable authority versus recovery | frameSeparation; decodingAtEachTimeNotStability | A reliable scoped report need not encode the full world; a decoder need not be authorized or stable. |
| Observation versus cause | observationallyIdentical; causalVersionFails; responsivePair | A constant and a responsive rule agree on all observed inputs. Only one fixes the miss on disclosure. Extra premises are required for causal attribution. |
| Event without logged signature | collapseNotCoverage; recordedGap | Disproves detector completeness for these definitions, not the author's entire taxonomy. |
| Finite worlds, time zero only | singleRoundBoundary; singleNoLate | I1/I2 do not force I3. |
| Infinite eventually predictable class | finiteForks; lateNotRecurrent; closureMissing | Every finite history can branch indefinitely across witnesses; I3 holds, I4 fails. |
| Permanent branching, adaptive opponent | recurrentConflict; branchingCore; realizedGap | One policy-specific infinite witness under closure and recurring forks; I4 but not I5 on all streams. |
| Independent randomization | seedwise; independentCoins; sampledButExceptional | Two fair independent bits give two mistakes in four cases. Almost sure need not mean every run. |
| Empirically changing observation boundary | protocolNonImmunity; acquisitionMatters | Inspect each strategy's terminal evidence separately. Real exposure probabilities, permissions and policy drift remain empirical. |

Witnesses appear in [the trace module](lean/RCCWitnesses.lean), [falsification module](lean/RCCFalsification.lean), [quantifier bridge](lean/RCCQuantifierBridge.lean) and [alignment module](lean/RCCAlignment.lean). Results about constructed models have not been assigned to actual hidden human or LLM states.
