# How to inspect or falsify the calculations

[Grid.lean](Grid.lean) generates four headerless tables. [explore.py](explore.py) checks them using different computations. All use one fixed scope at a time. Bit 0 is A; bit 1 is B; bit 2 is C; bit 3 is D. One is true.

- [logs.csv](evidence/proof/logs.csv), 4,096 rows. Three ordered masks 0…15, permission with at most 1/2/3 hidden regimes, naive pooled decision (≥3 names), and two decisions with the exact split revealed (after the first / after the second epoch). b=f=1. Python chooses the possible fault sets first, enumerates their delivered subsets, and concatenates segments. Lean starts from each observed history and searches for a covering explanation. The UI reproduces the first four decisions in each row.
- [small.csv](evidence/proof/small.csv), 64 rows. Two masks 0…7, exact permission, naive pooled decision (≥2 names), b=0, f=1. Six of the 16 explainable histories pass that naive test.
- [capacity.csv](evidence/proof/capacity.csv), 7,290 rows. n,r,b,f,w,k, dispersed-service feasibility, burst-service feasibility. n=1…9; r=0…n; b,f=0…2; w=1…5; k=1…w. Python tracks possible union sizes by choosing group sizes and overlaps, exploiting symmetry of unrestricted identity sets. These are aggregate service specifications, not a number of real observers.
- [delay.csv](evidence/proof/delay.csv), 576 rows. Request R, awareness delay B, lease W, age under-read J, output lag L, first quiet tick. Python enumerates eligible issue ticks, admissions up to tick 19, under-read values and output delays over this finite parameter grid. It checks no witness reaches its enumeration cap. The unbounded statement is proved separately in Lean.

## Findings on the three-epoch grid

| Maximum regimes | Explainable under stop | Incompatible with stop | Naive passes among explainable |
|---:|---:|---:|---:|
| 1 | 1,127 | 2,969 | 804 |
| 2 | 1,325 | 2,771 | 1,002 |
| 3 | 1,331 | 2,765 | 1,008 |

There are 120 records whose decision depends on which of the two cuts is revealed. Hiding the cut while permitting at most one change retains only the intersection of both permission sets. Six records require both changes for a stopped explanation. Denominators are exhaustive finite tables of distinct logs, not executions with a sampling distribution.

## A falsification recipe

1. Use [Counterviews](proof/Counterviews.lean) and [HiddenChanges.strict](proof/HiddenChanges.lean) to check histories sharing an identity set but differing in row composition or order.
2. To refute the capacity theorem within its assumptions, give a stopped explanation with more than k·b+w·f distinct names, or a roster with n−r≤k·b+w·f on which all dispersed mandatory records escape every such explanation. Merely rejecting uninformative normal histories violates the stated service requirement.
3. To challenge the deadline within the model, produce a post-cutoff output with a matched, fresh, accepted decision and a legal delivery delay. A message retry refreshing its age, an omitted version reset or an unbounded queue illustrates a missing premise, not a logical contradiction.
4. To apply the model elsewhere, independently validate the roster, change bound, per-epoch fault budget, honest response bound, trusted timestamp semantics, exact decision binding and all output paths. No proof here installs or verifies that boundary.

The seven [schedules](evidence/proof/schedules.json) are executable Python examples. In those scripts the index −1 denotes an unmatched output. A tick label is not a physical time or message latency. The scenarios are separate from the four-table comparison. [Summary](evidence/proof/summary.json).
