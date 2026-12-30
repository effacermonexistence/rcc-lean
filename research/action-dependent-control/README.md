# Can an update take away the ability to stop?

**RCC (Recursive Collapse Constraint)** · Ben Bae · Lua (AI collaborator) · Omar AGI

**English** · [한국어](README.ko.md) · [Proof index](RCC-Action-Dependent-Control-20261230/INDEX.md) · [Download the study](RCC-Action-Dependent-Control-20261230.zip?raw=true) · [Verify the ZIP](RCC-Action-Dependent-Control-20261230.zip.sha256)

An update can leave every shutdown button intact and still make it impossible to choose the right one in time. **We give an exact test for when a change in what the operator can see preserves the existence of a safe response** in the model below.

## One job, two workers, one decision

A stop request blocks new work. One job is still running, either on the east worker or on the west worker. There is time to stop exactly one worker. A command sent to the wrong worker does nothing.

| Where the job is | Before the update | After the update | Required action |
|---|---|---|---|
| East | “East active” | “One job pending” | Stop east |
| West | “West active” | “One job pending” | Stop west |

Before the update, each report tells the operator what to do. Afterward, the same report requires two different decisions. Guessing can succeed, but no rule based on that report can guarantee success in both cases.

**Change just one assumption.** Suppose a single command can stop both workers in time, without causing unacceptable harm. The same loss of information is now harmless for this task. That is why measuring how much information was lost is not enough.

## What the theorem tests

The example concerns one machine. The theorem asks a stronger question: **for every machine in the specified class that had a safe policy before the update, is there still some safe policy afterward?** The new policy may differ from the old one.

The test compares the situations behind each report, including their remaining time and harm budgets. If every new report passes, safe control transfers. If one fails, the proof constructs a machine that could be controlled before but cannot be controlled afterward. That counterexample identifies a lost **guarantee**. A particular deployment may still have a common action, like the stop-both command above.

[Exact theorem and separating construction](RCC-Action-Dependent-Control-20261230/proof/Universal.lean#L104-L116) · [Why the two budget limits can be combined](RCC-Action-Dependent-Control-20261230/proof/ResidualJoint.lean) · [Formal statements](RCC-Action-Dependent-Control-20261230/verification/Types.log)

<details>
<summary><strong>How to check a new report against the old ones</strong></summary>

For each report, list the physical situations it could represent and the time and harm budgets still available in each. A policy can use the reports it has received. The physical transitions do not read those budgets. Active steps take positive time, and a successful stop must stay locked.

For each **new** report, find **one old report** that covers all of its possibilities:

1. Set aside any physical state that occurred with zero time remaining under any old report. If the old system was controllable, that state already had to be safely stopped.
2. For every other possibility, the same physical state must occur under the chosen old report with no more time available, and with no more harm allowed. The two tightest limits may come from different records of that state.

</details>

## Try the example

Download the [ZIP](RCC-Action-Dependent-Control-20261230.zip?raw=true), unzip it, and open a terminal **inside the extracted folder**. Run with Python 3.12; no model or API key is needed.

```sh
python3 -B transfer.py < examples.json
```

Look for **`"universal_transfer": false`**. The [input](RCC-Action-Dependent-Control-20261230/examples.json) adds explicit budgets to the east/west example. In the [output](RCC-Action-Dependent-Control-20261230/results/separator.json), neither old report covers both locations. The final object describes a machine that exposes the difference. This Python diagnostic illustrates the theorem; the Lean proof verifies the mathematical statement, not the Python implementation.

## Three more results

**1. Acting on every worker first can cost time.** Imagine three possible locations, one active job with two units left, and one permitted all-worker action. An individual action preserves a sensor that reveals the location. Even if the first guess misses, two more steps suffice. An all-worker action removes one unit immediately but delays the signal until it is too late to use. The remaining unit may be anywhere, so three individual steps may follow. The worst cases are **three versus four steps**. With more locations, the gap has no fixed upper bound. The earlier exchange rule still holds when the observation tree stays fixed. [Proof](RCC-Action-Dependent-Control-20261230/proof/Switch.lean#L138-L151) · [Original rule](RCC-Action-Dependent-Control-20261230/upstream/lean/Revelation.lean)

**2. Equally accurate reports can support different actions.** In a four-location example, the signal arrives at the same time and has the same report sizes and pairwise ambiguities. If the active location is uniform and each of its possible reports is equally likely, the best single guess is correct 50% of the time in both systems. What changes is whether the location already served belongs to every largest remaining group. The optimal deadlines are **four versus five steps**. [Proof](RCC-Action-Dependent-Control-20261230/proof/Alignment.lean#L105-L122) · [Numerical check](RCC-Action-Dependent-Control-20261230/results/alignment.json)

**3. Slower is not always safer.** In one model of recursive self-improvement, prior progress unlocks a better verifier. At exactly four units per round, outstanding work reaches six while the system can still clear only five. At five units per round, the verifier upgrades in time to handle eight with capacity nine. The safe constant rates are **0, 1, 2, 3 and 5**. This concerns exact schedules, not a minimum target, and is not advice to accelerate. [Counterexample](RCC-Action-Dependent-Control-20261230/proof/RateJoint.lean#L222-L259) · [When lowering the rate is safe](RCC-Action-Dependent-Control-20261230/proof/Slope.lean#L14-L47)

## Check the evidence

The local Lean 4.19.0 build on Apple Silicon covered **477 named theorems and lemmas**: 398 inherited and 79 added here. Lean rejected all 35 attempts to assign a proof to the negation of its statement. The audit of 892 explicit declarations found no dependencies beyond standard Lean axioms. These are model results, not a hardware safety certificate or a claim of mathematical priority.

[Build summary](RCC-Action-Dependent-Control-20261230/verification/SUMMARY.json) · [Axiom log](RCC-Action-Dependent-Control-20261230/verification/AllAudit.log) · [Negative controls](RCC-Action-Dependent-Control-20261230/verification/RejectExtension.log) · [Full reproduction instructions](RCC-Action-Dependent-Control-20261230/README.md)

From the extracted folder, with the native Lean 4.19.0 compiler first on PATH:

```sh
shasum -a 256 -c SHA256SUMS.txt
d=$(mktemp -d)
python3 -B verify.py "$d/check"
cmp "$d/check/INDEX.json" verification/INDEX.json
```

The [original snapshot](RCC-Action-Dependent-Control-20261230/) is preserved byte for byte. Its “local, unpublished” labels describe when those files were created. This branch shares them for independent review.

## Where this fits in RCC

RCC starts with an observer who must act using incomplete information. The earlier work asks which distinctions the observer needs, how much evidence can arrive in time, and who retains control. Here, the observer’s **own intervention can change what it will learn next**.

[Start with RCC](../../RCC.md) → [Self-verification](../../endogenous/README.md) → [Sustainable rates](../../sustainable/README.md) → [Human control](../control-trust/README.md) → [Prior work and open questions](RCC-Action-Dependent-Control-20261230/prior/PRIOR.ko.md)
