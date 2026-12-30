# How many tests prove that an update preserves control?

**RCC (Recursive Collapse Constraint) · Independent review of Control 0.7**  
Ben Bae · Lua (AI collaborator) · Omar AGI · 2026-12-30 UTC

[한국어 연구 보고서](REPORT.ko.md) · [Claim matrix](CLAIMS.ko.md) · [Mathematical proofs](PROOFS.md) · [Run the design tool](SOFTWARE.md) · [Prior art](PRIOR.ko.md) · [Earlier RCC results](LINEAGE.ko.md)

Imagine two services, East and West. One still has work when a human asks the system to stop. The old interface tells the emergency controller which service to stop. An update replaces both messages with “one job pending.” If there is time for only one targeted action, normal operation can still succeed while the shutdown guarantee disappears.

**How can we detect a loss like this without testing every possible downstream machine?** For the model in this study, one deterministic test per undominated class of old designs is necessary and sufficient. The test does not have to predict which downstream machine will be installed.

## A three-design example

The cheap controller alternates between East and West. Another controller can stay at East for a higher price. Purchasing both produces an unnecessary third option. All three can keep running. Only two offer distinct combinations of price and emergency capability.

| Change | Normal operation | Cost to preserve the old guarantees |
|---|---|---|
| Merge the reports, no alternative controller | Still possible for 1 | No eligible replacement covers every case |
| Merge them, but offer a controller confined to East | Still possible for 1 | A uniform surcharge of 3 suffices and is necessary |
| Remove the East-only controller from the latter catalog | Cheapest design still passes | Its more expensive guarantee is lost |

[Inspect the two tests](evidence/two-tests.json) · [See the surcharge witness](evidence/scenarios/before-adapt.json)

A guarantee here means **existence of a policy**, not preservation of a specific policy or deployed device. The normal controller observes the public state. The emergency controller may only use its report and subsequent observations. Physical transitions cannot read the budgets being audited. Active interventions take positive time. Terminal states must stay safely locked.

### Try it offline with Python 3.12

```sh
python3 -B design.py compare fixtures/before.json fixtures/adapt.json
python3 -B design.py compare fixtures/adapt.json fixtures/merged.json
python3 -B design.py design fixtures/transient.json fixtures/physical.json
python3 -B design.py curve fixtures/cycle-bound.json 2
```

Look for `minimum_uniform_surcharge`, `minimum_positive_tests` and `best`. A null surcharge means there is no finite solution **in the chosen replacement catalog**. When `antecedent_empty` is true there was no old solution to preserve. This is a finite design analyzer, not a device controller.

## Where to challenge the mathematics

1. [Observed7](proof/Observed7.lean) replaces the fully informed sender with one that sees only its permitted input. The required alphabet can grow from two symbols to n even with only two actions.
2. [Portfolio7](proof/Portfolio7.lean) pools every reachable normal state that can lead to the same emergency report. The choice of a response must be common to that entire set. A characteristic physical test turns a guarantee over all machines and budgets into a priced comparison between designs.
3. [Compact7](proof/FiniteTest7.lean) realizes each characteristic test deterministically, including the zero-time exception. [Suite7.optimal](proof/OptimalSuite7.lean#L73-L78) proves a matching lower bound even against other positive, nonadaptive, one-bit feasibility tests. The lower bound needs a sufficiently rich replacement class. It does not apply to a single known replacement, adaptive tests or queries returning a complete policy.
4. [Upgrade.compact](proof/Bounds7.lean) recovers infinite safety from every finite horizon under a local finite basis on decisions, even with infinitely many possible successors. [Interruption7](proof/Interruption7.lean) shows why this does not give a common recovery time.
5. [LiveAudit7](proof/AuditLive7.lean) prevents a test with no possible answer from succeeding vacuously. A paid audit is not, by itself, evidence for a particular sensor reading.

## What reproduced and what broke

The original [0.7 ZIP](RCC-0.7.zip) matches the [pinned source](https://github.com/effacermonexistence/rcc-lean/tree/681c070d0464f05ca8993b254dce422f4b0d45a9/research/RCC-0.7). Its 30 theorems compiled, and [the original run](evidence/reproduce.log) and [a second implementation](evidence/independent.json) agreed on 1,694 catalogue configurations and 640 seeded configurations. The latter are 160 randomized tables × 4 conditions.

We also found a [counterexample](evidence/scenarios/pruning.json): when no relay path is required, the original audit solver returns 3 instead of 2. The original script accepts that input. The corrected search agrees with exhaustive enumeration on the 81-point diagnostic grid. At risk level four in the original cycle, failure of the separate repair game does not itself show loss of a priority STOP command. [Adversarial cases](evidence/adversary.json)

## Rebuild the evidence

Use the **actual** [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) distribution's bin directory first on PATH, CPython 3.12, Bash, and a fresh writable temporary directory. No mathlib download, service or model API calls. From this directory:

```sh
shasum -a 256 -c SHA256SUMS.txt
d=$(mktemp -d)
python3 -B replay.py "$d/check"
```

On Linux, `sha256sum -c SHA256SUMS.txt` also works. Use the printed proof statements and expected type errors for inspection; do not compile generated negative examples expecting success. The script copies the original package before running its shell script. It also compiles the exact original modules separately, including the supplied Audit.lean before any regeneration. Log paths in the evidence directory refer to the original capture. Empty compilation logs denote a silent compiler and are accompanied by the module hash and success record.

- [78-module clean replay](evidence/clean-replay.log) · [Build summary](evidence/lean/SUMMARY.json) · [Source index](evidence/lean/INDEX.json) · [All axiom dependencies](evidence/lean/AuditAll.log) · [Statement types](evidence/lean/Statements.log)
- [14 additional negative controls](evidence/lean/FalseTypes.log) · [Original five controls](original/negative.py) · [Adversarial & finite checks](evidence/scenarios/summary.json)
- [Original license](original/LICENSE) · [Inherited hashes](inherited/inputs.json) · [Source provenance](PROVENANCE.md)

The integrated build contains **30 original, 455 imported and 50 additional named theorems/lemmas**. Shared antecedents are counted only once within this build. The audit is a native macOS ARM64 replay of a package with archived Linux logs. The Python implementation and real-world applicability are not certified by Lean. This is a research branch, not a numbered release.
