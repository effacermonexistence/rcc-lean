# Equal Hamming geometry, unequal adaptive depth

Ben Bae · Lua (AI collaborator) · Omar AGI  
[한국어](REPORT.ko.md) · [Lean](Twins.lean) · [Search](matching.py) · [Witness](twins.json)

## The separating example

Four worlds, target color 0 on worlds 0,1 and color 1 on worlds 2,3. Each test is used at most once. One arbitrary substitution allowed, no erasures. The alphabet is 0,1,2,3; an honest column need not use all four symbols. Each row below is the tuple of truthful replies in world order. Equal outputs within a row mean these worlds cannot be distinguished by that test.

| Test | System X | System Y |
|---|---|---|
| 1 | 0 1 2 3 | 0 1 0 3 |
| 2 | 0 1 2 3 | 0 1 2 0 |
| 3 | 0 1 0 1 | 0 1 1 3 |
| 4 | 0 1 1 0 | 0 1 2 1 |

Both have labeled pair distances 4,3,3,3,3,4 in order 01,02,03,12,13,23. Each sensor is injective within either color. Each full panel is sufficient and every three-column subpanel fails: one cross-color pair is separated only twice. This is the ordinary [function distance criterion](https://arxiv.org/pdf/2102.03094#page=3). But adaptive costs differ:

- **X costs three.** Query the two full tests. If both replies point to the same color it must be true. Otherwise exactly one is true; the lie has been spent. Choose the pairing which distinguishes the two reported alternatives. Two queries cannot correct one possible lie even between two known opposite worlds.
- **Y costs four.** Every first test has a common truthful reply for some two opposite worlds. After that reply both have a full lie available. At most two remaining reads can be made compatible with both by splitting any disagreements. All four suffice by distance.

The complete labeled distance matrix and static optimum do not determine adaptive depth. The two systems deliberately have different column partitions and different honest image sizes. This does **not** show insufficiency of a full observation table or of the complete family of pairwise disagreement supports. The latter preserves the within-column partitions. Nor does it contradict a classical error-correction theorem about fixed observations.

**Hand extension.** Append h additional full tests to each inventory and permit h marked erasures as well as one lie. Each static minimum becomes h+4: the same cross separation increases by h and losing any test loses at least one necessary separation. X reads all h+2 full tests. At least three returned symbols permit majority on the color; with just two, all erasures have been spent, so use the earlier pairing rule. The lower bound follows by erasing the first h queries. In Y erase initial full tests until the first original test is queried. At that test, answer by its common truthful symbol for two opposite worlds, retaining the remaining erasure and lie budgets. After j initial erasures there are at most h+2−j further tests, not enough for a live pair with h−j erasures and one lie each. Thus the gap persists. The general h claim is not included in the five Lean statements.

## Verification

From an empty extraction with Lean 4.19.0 (Std) and Python 3.12.16 on PATH: `LEAN_NUM_THREADS=2 python3 -Bu verify.py`. This checks the package inventory, replays Lean from source with trust zero, requires all three bad propositions to fail, and recomputes [the full search](matching.json) and the witness. The Lean core does direct Boolean minimax for these two small tables: a node is terminal if no world of one label survives its mismatch count, else some unused test must handle all four possible replies. Duplicate columns represent separate coordinates. Static criticality uses the three-distance criterion on every single deletion. These five results are checked in a separate finite encoding, not counted as declarations of the main package. No proof of a general Lean-to-Python translation is claimed.

The Python test enumerates multisets of size 1…8 of all seven partial matching partitions on two worlds per label. Ordinary replies are blocks of the partition, plus a dummy matching nothing (always at least as easy for the reader as a true symbol because it spends a lie on every world). For each multiset it computes exact decision cost with three (substitution, erasure) budgets: (1,0), (1,1), (2,0). Its recursion does not use the proposed depth formula; it checks the formula only after solving. There are 19,302 instances, 8,182 feasible, 491 feasible with a fork. The first example in the specified search order with matched full distances and matched optimal fixed size but distinct adaptive costs is reconstructed separately. This is a bounded search, not a priority claim or new independent samples of a physical phenomenon. The five kernel checks concern the displayed pair, not the entire Python census.

Code: MIT. Explanatory text: CC BY 4.0. See the included notices.
