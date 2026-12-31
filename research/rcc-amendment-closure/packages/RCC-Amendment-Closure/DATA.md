# Data and falsification guide

[Grid.lean](Grid.lean) computes five headerless CSVs. [explore.py](explore.py) checks each row by a different finite procedure. Entries are nonnegative integers, Boolean values 0 or 1. All trials are synthetic. The tables concern different scopes and are not a random sample.

| Table | Rows | Schema and reference |
|---|---:|---|
| [cuts](evidence/proof/cuts.csv) | 3,969 | Detector count d, shared memory s, allowed absence a and c, single loss u, shared loss v, then single/pair/joint test bits. Python enumerates missing and damaged subsets and asks whether their union can exhaust the witnesses. |
| [retention](evidence/proof/retention.csv) | 16,384 | Base-four lifetime code, a, c, fixed exceptions, mobile exceptions, horizon, surviving names, pass. Digit i (least significant first) is the last inclusive retained epoch of role i. Python checks every delay up to the horizon and every reachable loss union. |
| [votes](evidence/proof/votes.csv) | 640 | Omission allowance m, four-bit duty mask, faulty position, faulty vote, vote count, pass. A correct role omits its own indexed check, evaluating the other three. Python constructs the support set and enumerates allowed omission masks. |
| [changes](evidence/proof/changes.csv) | 600 | Mode, incumbent m, proposed m, faulty position, faulty vote, activation. Python derives prospective qualification by actual bad-ballot and pair searches, not by comparing m with 1. |
| [rivals](evidence/proof/rivals.csv) | 6,400 | m, left and right support masks, tolerated shared loss, possible dual activation. Python enumerates lost exclusive choices rather than testing a cardinality inequality. |

## Reading the numbers

- At four positions m=0,1,2,3,4 means respectively 4,3,2,1,0 approvals required. The ballot checks, low bit first, are command legality, issue evidence, rule qualification, and state transfer. These are supplied bits, not results of analyzing executable programs.
- For each m there are 120 invalid and 8 valid ballot configurations. The invalid passes are respectively 0, 0, 12, 72, 120. Valid passes are 4, 8, 8, 8, 8. Here the arbitrary vote replaces that position's normal vote. The general safety proof covers the broader option to add arbitrary votes as well.
- At m=1 and one lost exclusive choice no rival pair survives. With two losses 12 ordered pairs can survive. At m=2, even one loss permits 54 ordered pairs. A pair is counted once regardless of how many failure masks realize it.
- The combined cuts table tests the single-edit requirement for the left view and the pair requirement jointly. A complete policy must also check every other invalid view. 1,026 rows pass both; 1,242 pass only validation; 675 pass only the pair test; 1,026 fail both. Of the distinct retention rows 7,360 pass. These are grid counts, not safety probabilities.

## Replaying a delayed failure

Use [witnesses.json](evidence/proof/witnesses.json). This is a least reachable-set computation over the five omission settings. It includes an edge if some fault choice realizes that edge. It does not assume outcomes measured in a deployment. The three transition systems start at m=1.

- 0 · incumbent_all: apply the current threshold, checking the proposed threshold. Only m=0 and m=1 can be reached.
- 1 · skip_rule_check: use the old threshold but omit checking the future law. All five settings are reachable.
- 2 · candidate_counts: apply the proposed threshold to its own vote. All five settings are reachable.

For the bad continuations, use m=2 and check mask 14 with faulty position 1 voting yes. Position 0 omits command legality, and position 1 endorses despite the defect. Two votes pass only under the weakened rule. Fault positions refer to the fresh local roster of each decision.

## Falsifiers

Try to find a legal missing support, allowed loss pattern and unrepresented invalid amendment under both cuts, or an admitted rival pair with an intact exclusive choice. A retained counterexample satisfying the assumptions would refute the corresponding implication. By contrast, candidate-side activation, aliasing, loss of clock state, replay of the same decision, unmodeled output paths or an untrusted detector set challenge the implementation premises. A missing vote blocking a transition tests service, not just safety. No field authorization follows.
