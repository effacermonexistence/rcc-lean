# Using the decision reader

[Paper](README.md) · [한국어](REPORT.ko.md) · [Verification](VERIFY.md)

## Offline lab

Extract the archive, then open [Lab.html](Lab.html). Select allowed lies b, marked omissions h and the read cap m. Click a response to advance the policy. The options 0, 1, 2 are normal symbols; 기타 is an out-of-image substitution, 미응답 a marked omission. The highlighted positions are all currently permitted choices, not a list of trusted sites. The reader takes the first allowed index. Use 최악 경로 보기 from a fresh state for one possible worst transcript. Infeasible budgets are labeled, not silently relaxed. The deadline display and the experiment use the minimum guaranteed cost, even if the requested cap is smaller.

The upper lab uses six abstract worlds. A–C require hold, D–F admit. The three test partitions have four coordinates each. The table is a relabeling of the spacing-three subclass of the 27-cell wave problem, grouping sites by residue and subtracting the positive-direction shift from each local phase. The lower chart is the full 27-cell formula. They have the same thresholds here; they are not identical world spaces. The version and veto controls illustrate separate countermodels and operate no actual system.

## Python 3.12, standard library only

```sh
python3 -B cuts.py examples/six.panel
python3 -B cuts.py examples/over.panel
python3 -B cuts.py examples/corner.panel
python3 -B witness.py --check
```

The `.panel` files are JSON. Each column is one test, ordered by world. Use strings or non-Boolean integers consistently; the values must be hashable and ordinary symbols cannot be null. `n` is the number of worlds, not the number of tests. Worlds 0 through `left-1` have one target, the rest the opposite target. All sites are distinct coordinates even when their truthful answer maps are the same. `b` and `h` must be nonnegative integers. `history` is a list of pairs [zero-based test index, reply]; null means erased. To follow a path, copy the input outside the package, append one permitted site and the observed reply, and rerun. The CLI checks previous site choices rather than treating any history as certified.

- [six.panel](examples/six.panel): 12 positions, six worlds, three lies, one omission. Minimum 10. The first query has zero-based index 0 (01 in the viewer).
- [over.panel](examples/over.panel): the same system but four lies and one omission. Distance 8 fails the required 10; no policy.
- [corner.panel](examples/corner.panel): two identical label-revealing partitions and two partial matching tests. Distance passes. The center fees vanish, but the two-sided surcharge is one. The minimax answer is four, not three.

[The reader](cuts.py) computes a lower witness and selects tests directly from the urgent pairs. `test` enumerates rival sets and, if necessary, two-sided rectangles. Worst-case exponential in the number of worlds. The CLI is intentionally capped at 18 worlds. `sorted_depth(cols,n,left,b,h)` is the faster, conditionally injective special case for a finite table; it uses the largest cross-agreement sums, plus the global opening count when needed. Its sorting step is a finite arithmetic implementation of the all-subsets criterion, not separately verified code.

A `left` or `right` result is a table decision, not a command to execute. `outside-model` means the observed replies do not admit a remaining world under the caps. If H fails, the CLI refuses the static calculation. Do not apply the equation by guessing new independent signals. The parent [general finite solver](forge.py) and [catalog checker](audit_design.py) are retained for regression; they use the **different** `.json` format of the [parent guide](https://github.com/effacermonexistence/rcc-lean/blob/50daaa504c4886213258b4baf5a3afcf666e6df9/research/rcc-inverse-design/packages/RCC-Inverse-Design/TOOL.md). Root selection and recomputation can be expensive. No claim about real-time operation is made.
