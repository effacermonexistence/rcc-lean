# RCC · Testing an evolving tool's declaration against its effects

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
Local research continuation of [Open Extension](parent.zip) · [한국어 보고서](REPORT.ko.md) · [Offline explorer](Sandbox.html) · [Theorem index](INDEX.md)

A capability declaration can be perfectly well formed and still omit an effect. What extra observations make the declaration checkable? The answer depends on what is counted, which inputs can be exercised, how events are attributed and whether a probe gives an exact answer. A second reviewer reading the same declaration cannot supply missing evidence.

## The decisive test

The inherited [NovelSurface.hidden](proof/NovelSurface.lean) exposes two implementations of a five-role system with the same submitted table. A request makes the new helper 4 reachable. In the second implementation it can produce an undeclared terminal effect, label 1. The earlier check evaluates the submitted description and accepts it in both worlds. It correctly rejects the expanded table if the omission is disclosed.

[AuditGate.oldOmission](proof/AuditGate.lean) checks a **different object**: the submitted table plus an independently supplied behavior relation. Its reference outcomes are `before=true clean=true omitted=false`. Using the submitted data for that second input makes the bad implementation indistinguishable again. This is a stronger conditional check, not evidence that software can bootstrap trust.

The [Mac fixture](fixture.c) exercises the two outlet projections of that model. The same request chain is expressed as a separate bit test. The concealed event appears at 30 of 32 input settings, including 4 of 4 selected probes. The clean control has none. The 4 probes cover the whole declared vocabulary under the probe model; the C fixture exercises only the two specified file projections. It is not an implementation of the entire inherited plant.

## 1. Minimal test sets

Let P be a partially ordered set of inputs, E an effect alphabet, D the declaration and A the actual relation. Assume a test yields the whole relevant row, not a single random behavior. Write x ≤ y for additional input authority. Monotonicity of A means A(x) ⊆ A(y) if x ≤ y. For every possible monotone A, the following are equivalent:

1. Checking A(y) ⊆ D(y) for every tested y in Q implies global inclusion.
2. For every e absent at x in D, some y in Q above x still lacks e in D.

If (2) fails, let A emit e precisely on the upward cone at x. This implementation passes all tests but violates the declaration. Conversely a violation propagates up to a witness. No monotonicity of D is required for this implication. With D monotone, unioning that cone with D also defeats a checker that compares whole rows. An adaptive deterministic checker accepting D must see the same witnesses on that accepting transcript if its decision depends only on observations there. [Proofs](proof/ProbeBasis.lean)

In a finite poset the unique least set for inclusion is the union of each column's maximal negatives. For equality with monotone D add the minimal positives, by order reversal and complementation. These are sets of inputs, not individual bits, CPU costs or physical devices. [Executable set construction](proof/Checkable.lean) · [Six-bit instance](proof/ToyLab.lean)

**Counting instead of mere occurrence.** For actual nondecreasing natural counts A and a cap D, the exact universal upper-test criterion is

> For every x,e there is a tested y ≥ x with D(y,e) ≤ D(x,e).

A missed witness admits a count D(x,e)+1 on the upward cone, zero elsewhere. Equality against nondecreasing D also requires, whenever D(x,e)>0, a tested y ≤ x with D(y,e) ≥ D(x,e). Truncating the count on a downward cone proves necessity. Thus a probe may be required even for an always-authorized output. For the six-bit declaration with 0/1 caps a permanently forbidden column already forces top coverage, so the same probe sets work for **counts**, provided counts themselves are nondecreasing. Monotone presence alone would not suffice. [Multiplicity](proof/Multiplicity.lean)

These reductions have explicit limits. Without monotonicity every input with any forbidden label can hide a one-cell violation; in this example that means all 64. Even an exhaustive input check does not enumerate unobserved execution choices. A bounded, exhaustive choice list can give the exact may-set. A finite observation window cannot exclude an arbitrarily late outcome. [Outside](proof/Outside.lean) · [AliasLab](proof/AliasLab.lean)

## 2. Who observes what?

**Source tags.** Suppose a recorder returns the union of labels from enabled origins. For a fixed origin declaration, global behavioral containment implies origin-wise containment for every possible actual source table iff each undeclared pair (i,e) can be tested with i active and no declared emitter of e active. Otherwise add e to i: even the entire union table is unchanged. For the implication to hold for *all* declarations, every origin must be isolatable. In a positive closure system it suffices to check the closure of each singleton seed for the fixed-table separation criterion. Trusted origin tags avoid the union ambiguity when each source can be activated. [OriginSeparation](proof/OriginSeparation.lean)

**Imperfect observers.** An observation slot specifies an input and a subset of labels it hears. For each missing pair (x,e), take slots above x listening for e where D still forbids e. To separate clean explanations from violating explanations under the stated one-sided fault model, these slots must not all lie in the union of one allowed miss mask and one allowed false-alarm mask. This is necessary and sufficient for uniform separation, not a posterior probability for a particular log. If one failure group per side is allowed, three distinct covering groups suffice and two do not. Repeating one observer is not independence. [CoverageFaults](proof/CoverageFaults.lean)

**Boundary.** The recorder must cover what really counts as an external outcome, including unclassified channels. Adding an `outside` bit to a schema does not install a sensor. A sensor, time base and trusted attribution mechanism are assumptions in the open-world theorem. For the closed, positive guarded-emission language, monotonicity follows from semantics and every listed outcome comes from execution. This does not prove a compiler, an arbitrary plug-in or a host OS implements that semantics. [RecheckMap](proof/RecheckMap.lean) · [AssuranceCase](proof/AssuranceCase.lean)

## 3. What carries through repeated changes?

[Renewal.envelope](proof/Renewal.lean) connects a changing, locally finite alphabet to the original routed-output, veto and budget results. For every generation, root reachability or a witnessed transfer from a strictly earlier active role bounds each initial grant. Checks preserve the original policy, including terminal labels. Positive unmediated count ceilings require a reachable declared terminal. Given exact count bounds on sufficient probes and monotone counts, the actual list is empty at the deployed seed. This supplies rather than assumes the inherited composition's inventory obligation for this list. For the **specified decomposition** of outputs into routed jobs and those residual events:

- all jobs meet the allowance, scope and lane conditions;
- cumulative price over every prefix stays within the ledger limit;
- veto yields no listed outputs from that step onward;
- once the ledger clock reaches the deadline, positive-priced jobs cannot be emitted.

The example still emits a permitted job at step 2. A separate countermodel invalidates reusing an old implementation's observation alone. The theorem quantifies over every natural step given the premises **at each step**. It does not guarantee that testing terminates, that improvements continue, that the ledger is physically protected, that the clock progresses, or that outcomes outside this decomposition cannot exist. The faulty-sensor result and the exact-count result have different premises. We do not assume a Boolean alarm determines a count.

## 4. Reproduce

Use Lean **4.19.0** with Std on PATH and CPython 3.12. No model calls, secrets, remote actions, or extra Python packages. Extract the archive before running:

~~~sh
cd RCC-Effect-Coverage
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Optional physical host replay: non-root macOS only, with xcrun clang and sandbox-exec
python3 -Bu verify.py --mac-lab
# Optional viewer regression with a local Playwright installation and Chrome
node check-viewer.cjs
~~~

The verifier matches every inherited proof module against the intact [parent archive](parent.zip), recompiles from a fresh directory, checks the printed axiom dependencies against a single concatenated `--trust=0` compilation, and requires every false control to fail at its intended line. Its source index covers explicit declarations in the package's layout, not automatically generated kernel declarations. The allowed dependency set is Classical.choice, propext and Quot.sound. [Axiom log](evidence/proof/strict.log) · [False controls](evidence/proof/negative.log) · [New theorem types](evidence/proof/types.log)

[Plan](Plan.lean) computes test sets solely from the declaration. [Load](Load.lean) consumes recorded presence masks. [CountRead](CountRead.lean) separately checks full counts. The two Lean IO programs reproduce the decisions; the CSV parsers, Python implementation, compiler and OS are not formally verified. [compare.py](compare.py) cross-checks them against an independent pointwise specification and enumerates smaller systems. The replay also checks changed copies, regenerates the explorer and checks the inventory a second time. `--record` is for initial authoring and refuses to replace the packaged proof evidence. The [parent replay](evidence/parent.log) was separate; to run that project's experiments extract the inner ZIP elsewhere.

[lab.py](lab.py) compiles a fixed harmless writer and starts six separate test processes per panel. It enumerates newly created files in initially empty, isolated directories rather than relying on the writer's reported file list. The fixed writer has no arbitrary target, no network operations and writes only synthetic lines. The wrapper rejects unrecognized files. The count ledger uses **final file contents**, not tamper-proof event telemetry: transient writes, edits, omissions or lies about identity would require independent monitoring. The two restore conditions are input flags, not actual host restarts. The two panels are repetitions on the same machine, not independent trusted observers. Each optional Mac replay requires a matching new pair. [First receipt](evidence/first/capture.json) · [Repeat](evidence/repeat/capture.json) · [Data guide](DATA.md)

**Status.** Local, conditional verification. No field authorization. The techniques use order frontiers, separation of observations, downward truncation and induction. No historical priority or universal RSI safety claim. [Inherited notices](notices/REUSE.md) · [Last public baseline cited by the parent](https://github.com/effacermonexistence/rcc-lean/tree/c5c2207de7af8acca2ab4adaa790c8fd7c773450/research/rcc-transitive-envelope).
