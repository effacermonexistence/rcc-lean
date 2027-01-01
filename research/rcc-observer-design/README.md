# How many observers must be there, and how many must be read?

**RCC · Designing collective decisions under faults**  
Ben Bae · Lua (AI collaborator) · Omar AGI

## Read first · prior-art correction

**The number $3b+2$ and its basic lower-bound argument are not new.** Maharjan and Watson (FSTTCS 2022, Lemma 2 and Observation 3) already obtain this value with repeatable queries. The [updated reduction and citation](packages/RCC-Observer-NoRepeat/README.md) supersedes the earlier priority discussion. The remaining candidate is the sharp guarantee for a *single-use* inventory under a same-answer agreement constraint, and its realization with no duplicate tests. Historical priority is unresolved.

On a 12-cell ring with six installed sites and one possible lie, five reads are exact. Yet no common first statistic independently extractable at three of those sites, followed by one clean chosen site, suffices even without lies. The standard fixed-repetition implementation cannot just be assumed. [Obstruction](packages/RCC-Observer-NoRepeat/proof/NoRepeat.lean#L70) · [Full-record non-replication for all budgets](packages/RCC-Observer-NoRepeat/proof/NoCopies.lean#L48)

[한국어 · 독창성 재판정](packages/RCC-Observer-NoRepeat/REPORT.ko.md) · [Extended Lean archive](archives/RCC-Observer-NoRepeat.zip?raw=true) · [SHA-256](archives/RCC-Observer-NoRepeat.zip.sha256) · [Replay](recorded/RCC-Observer-NoRepeat.replay.txt)

The extended bundle has **316** statements: all 307 design statements plus 9, not 307 + 316. The separate finite twins study adds 5. The original packages below remain byte-identical.

## Design paper and lab

[한국어 보고서](packages/RCC-Observer-Design/REPORT.ko.md) · [English paper](packages/RCC-Observer-Design/README.md) · [Mathematical reductions](packages/RCC-Observer-Design/REDUCTIONS.md) · [Download ZIP](archives/RCC-Observer-Design.zip?raw=true) · [SHA-256](archives/RCC-Observer-Design.zip.sha256)

## A twelve-sensor example

Imagine waves circulating around a ring of 240 cells. The task is to determine their direction, not their number or starting point. A sensor can give a completely false record and a different sensor may not reply. Both faults can occur in one execution.

| Choice | Minimum |
|---|---:|
| Choose in advance from the specified menu | **12** sites |
| Redesign the installation from scratch | **8** sensors |
| Choose each read from past answers, using either sufficient installation | **6** reads in the worst case |

[Exact instance](packages/RCC-Observer-Design/proof/DesignLaw.lean#L55). In one run only half the original panel is read. Yet removing any site before the experiment breaks the guarantee. Download, unzip and open Lab.html to try it. A read is one whole aligned circuit at a single location. Fewer reads are not necessarily less elapsed time.

## The general result

For nonempty co-propagating trains on a synchronized, stable ring with circumference divisible by four (minimum gap three), allow up to $b$ replaced and $h$ marked missing records. Position labels and clock alignment remain trustworthy.

- **Installation.** At least $4b+2h+2$ distinct sites are necessary, and consecutive sites attain this if there is room. [Joint minimum](packages/RCC-Observer-Design/proof/Economy.lean#L113)
- **Adaptive cost.** Every sufficient panel has exact worst-case cost $3b+h+2$, no matter how many sites it has. [Criterion](packages/RCC-Observer-Design/proof/DesignLaw.lean#L7)
- **Arbitrarily large gaps.** For every $k\ge2$ some ring has a panel of $k(2b+h+1)$ sites, all indispensable in advance, still with the same adaptive cost. [Construction](packages/RCC-Observer-Design/proof/DesignLaw.lean#L14)
- **Beyond the ring.** An upper bound under limited agreement within each answer and an exact lower obstruction for binary decisions. [Policy](packages/RCC-Observer-Design/proof/Policy.lean#L126) · [Sharpness](packages/RCC-Observer-Design/proof/Fork.lean#L43) · [Failure without structure](packages/RCC-Observer-Design/proof/Limits.lean#L44)

These are conditional statements. Static feasibility reduces to error correction, the geometry to covering residue classes, and the general problem to adaptive class determination. See the corrected scope above for the repeatable-query reduction.

## Reproduction

- [Rebuild guide](packages/RCC-Observer-Design/VERIFY.md) · [Statement index](packages/RCC-Observer-Design/INDEX.md) · [Axiom report](packages/RCC-Observer-Design/evidence/axioms.log)
- [Independent finite solver](packages/RCC-Observer-Design/adversary.py) · [Finite results](packages/RCC-Observer-Design/evidence/adversary.json)
- [macOS and Linux replay](recorded/RCC-Observer-Design.replay.txt) · [Linux console](recorded/RCC-Observer-Design.linux.log) · [Publication hashes](PUBLICATION.sha256)

Lean 4.19.0 · 40 modules · 67 new statements + 240 inherited · 35 negative controls. Linux and macOS replay use separate extractions on the same physical machine. This is a research branch, not a tagged release.

## A ring-free counterexample: identical distances, different costs

Two systems have four worlds, the same six labeled Hamming distances, one possible lie and the same static optimum of four. One needs three adaptive reads; the other needs four. The column partitions, not just the number of disagreements per pair, matter. This separate finite test is not included in the main 307 declarations.

[한국어 / 반례](packages/RCC-Observer-Twins/REPORT.ko.md) · [Response tables and proof](packages/RCC-Observer-Twins/README.md) · [Five direct Lean checks](packages/RCC-Observer-Twins/Twins.lean) · [19,302 finite games](packages/RCC-Observer-Twins/matching.json) · [Second ZIP](archives/RCC-Observer-Twins.zip?raw=true) · [Digest](archives/RCC-Observer-Twins.zip.sha256) · [Replay](recorded/RCC-Observer-Twins.replay.txt)
