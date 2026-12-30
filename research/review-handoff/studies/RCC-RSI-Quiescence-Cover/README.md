# Sparse residual work: what a trusted signal is worth when several lanes may still be live

Ben Bae · Lua (AI collaborator) · Omar AGI · 29 December 2026 · Local research draft, continuation of RCC-RSI-Quiescence

[Korean report](REPORT.ko.md) · [Index](INDEX.md) · [Lean types](evidence/logs/Results.log) · [Build](evidence/build.log) · [Finite checks](evidence/check.json) · [Parent replay](evidence/parent-replay.log)

## 0. Parent replay

The official `lean-4.19.0-darwin_aarch64.zip` was downloaded again from the Lean GitHub release. Its SHA-256 `09f55348…06536c0` equals the parent's `evidence/compiler.log`. The parent `SHA256SUMS.txt` passes for all 117 listed files, and the parent ZIP unpacks to the same 118 files as the directory. A fresh run of the parent `verify.py` gives 50/50 modules, 63 new theorems, 678 audited names, only `propext`, `Classical.choice` and `Quot.sound`, and 15/15 inverted types rejected. `INDEX.json`, `Results.log`, `Closure.log`, `Reject.log` and `finite.json` are byte-identical to the parent evidence. This is a clean replay on the same arm64 macOS machine, not an independent Linux replay.

## 1. Question

`Code.optimal` in the parent has exactly one hot lane. The parent report leaves several live lanes to the general criterion. Here up to t of the n distinct lanes may still be live after the stop. Each live lane holds B units and every world has harm credit H. Pulses are as in the parent: `Queue.serves`, a private pulse is free, a shared pulse costs one harm unit, and loads saturate at zero. Before the drain, a sender who knows the live set T emits one of K trusted, error-free symbols. Each symbol fixes one open-loop word, because no report arrives after the stop. D* is the least deadline that some K-symbol code meets for every admissible live set.

## 2. Results

All results are in [lean/Cover.lean](lean/Cover.lean) and use standard axioms only.

1. **Exact reduction.** `Cover.reduce` holds for any family F of live sets. A K-symbol code with deadline D exists iff there are K duplicate-free lane groups such that two conditions hold:
   - every admissible live set lies inside one group;
   - every nonempty group u satisfies |u|·[B−H]₊ + min(B,H) ≤ D.

   Hence D* = m*·[B−H]₊ + min(B,H), where m* is the least m such that K sets of at most m lanes contain every admissible live set. For "at most t live, n ≥ t", padding groups to size m gives m* = min{m : C(n,m,t) ≤ K}, the covering-design threshold. The lower half reuses the parent's `Code.lower`: one word serving lanes U costs at least |U|·[B−H]₊ + min(B,H).
2. **Zero-value threshold.** `Cover.whole` says that for 1 ≤ K ≤ t, D* = n·[B−H]₊ + min(B,H), exactly the time with no signal. Suppose every codeword misses some lane. The missed lanes, at most K ≤ t of them, form an admissible live set that no codeword serves. In fixed-length binary terms, b trusted bits have zero worst-case value whenever 2^b ≤ t.
3. **First useful size.** `Cover.next` says that for t ≥ 1 and K = t+1, D* = (n − ⌊n/(t+1)⌋)·[B−H]₊ + min(B,H).
   - Lower bound: if two groups shared a missed lane, that lane together with one missed lane from each remaining group would form an uncovered set of size at most t. So the t+1 miss sets are pairwise disjoint, and the smallest has at most ⌊n/(t+1)⌋ lanes.
   - Upper bound: omit one of t+1 blocks of ⌊n/(t+1)⌋ lanes per group (`blocks`).
4. **Physical machine.** `Cover.machine` states the same codes as installed controllers on the parent's tail machine `rig`. Reports are `Unit`, and clock, enabledness and harm are charged step by step (via `executes`, `emit`).
5. **Parent slice.** `Cover.single` says the parent's `Code.relay` is exactly the t = 1 case. Together with `Code.optimal` this gives ⌈n/K⌉ for every K.

## 3. The parent's instance: n = 8, B = 3, H = 1

| Trusted symbols K | at most 1 live | at most 2 live |
|---:|---:|---:|
| 1 (0 bits) | 17 | 17 |
| 2 (1 bit) | 9 | **17** |
| 3 | 7 | 13 |
| 4 (2 bits) | 5 | 11 |
| 5 | 5 | 11 |
| 6 | 5 | 9 |
| 8 (3 bits) | 3 | 9 |

Proof status:
- **First column:** exact in Lean for every K, via `Code.optimal` and `Cover.single`. `eightOne` states K = 1 and 2 directly.
- **Second column, exact in Lean:** K = 1, 2 and 3 (`eightTwo`).
- **Second column, achievability in Lean:** explicit groups give K = 4 at 11 and K = 6 at 9.
- **Second column, finite search only:** the lower bounds for K = 4 and 6, and every other value from K = 4 to 8. These come from the exhaustive machine-level search. The K = 4 value uses C(8,5,2) = 4. The K = 6 value uses the six 4-sets formed by two of four disjoint lane pairs.

The parent's sentence "one trusted bit reduces 17 steps to 9" therefore depends on the hidden premise that exactly one lane is live. With up to two live lanes the same bit saves nothing.

## 4. Independent finite reference

[check.py](check.py) uses the standard library only.
- **Machine level:** it simulates every hidden world pulse by pulse. It then searches all words exhaustively, merging identical joint states (196,351 joint states at 8 lanes). It uses no frontier formula, unions or groups.
- **Combinatorial level:** separately, it computes m* by exact search.

834 machine-level cases (K ≤ n+1 throughout; n ≤ 4: all t, B ≤ 3, H ≤ 2; n = 5: all t, B ≤ 2, H ≤ 2; n = 6: t ≤ 3, 1 ≤ B ≤ 2, H ≤ 1) and 72 combinatorial threshold cases (n ≤ 8, t ≤ 3, K ≤ t+1) agree, and any disagreement aborts. The 8-lane table above is recomputed at machine level. Runtime is about 6 minutes locally. Finite checks do not replace the unbounded proofs.

## Prior art and boundaries

- **Prior art.** Covering designs, the covering numbers C(v,k,t) and the Schönheim bound (J. Schönheim, On coverings, Pacific J. Math. 14 (1964) 1405–1411) are classical. The threshold and the K = t+1 value are elementary transversal arguments. No priority is claimed. The contribution here is a machine-checked exact reduction from the parent's drain model to these numbers, together with its consequences for the value of trusted information.
- **Not covered:**
  - unequal residual work per lane;
  - untrusted, noisy or delayed symbols;
  - adaptive probes during the drain;
  - new external jobs;
  - general K ≥ t+2 lower bounds. Those are covering numbers, many of which have no closed form; they are not formalized here.
- **Not claimed:** no physical deployment was examined. This is not an RSI product certificate.

## Reproduction

Put the real Lean 4.19.0 binary directory on PATH and use Python 3.10+ with assertions enabled. From the extracted directory (on macOS use `shasum -a 256 -c`):

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
t="$(mktemp -d)"
python3 -B verify.py "$t/build"
cmp "$t/build/logs/INDEX.json" evidence/logs/INDEX.json
python3 -B check.py > "$t/check.json"
cmp "$t/check.json" evidence/check.json
```

Local arm64 macOS clean build: 50 byte-identical parent modules (pinned in `evidence/inputs.json`) plus 1 new module, 22 new theorems, 709 names audited, no nonstandard axiom. Twelve terms are accepted, and the twelve inverted types are rejected. No Linux replay or public release is claimed.
