# RCC Clock • Sharp alphabet boundary
Ben Bae · Lua (AI collaborator) · Omar AGI

Self-contained supplement. Parent archive RCC-Clock-Resolution.zip SHA-256: c1f1eda4eaa777123009e8585d57e17fa4993965cbdebe6b834be62a28e424f7. Parent modules are byte copies, not symlinks. No release modification.

**Theorem.** For n ≥ 2 fix U=n+1, a singleton reference (U,0), and the enlarged pool with exactly the rows (u,0), u=2,…,U. Keep a common clock f and target set P. Define *simultaneously hard* precisely (Window.Binary.hard):

1. Every target in P fails the unbounded transfer criterion on the enlarged pool.
2. Some target in P still inherits every passing policy for the enlarged pool at n−1 extra reads.
3. No one deterministic trial with n−1 extra reads rejects all of P for the singleton.

The minimum number of distinct sensor outputs for this property is **three**. This is a threshold for this particular extremal conjunction, not for all reset gaps. See lean/BinaryEdge.lean. The lower bound constrains the actual image, not just the declared type.

**Lower bound.** If f(2) and f(U) differ, at least one endpoint is eliminated by the mandatory initial sample for each bad target. For every other numerically eligible first timer u select one mismatch with the target before u. Such a mismatch must exist: otherwise (u,0) alone would certify transfer. Thus n−1 extra reads suffice for each target, contradicting (2). If f(2)=f(U), consider only targets with time ≥ U and matching first reading; all others are excluded by a compiled singleton probe. A bad target must differ from f(1) at the next position or row 2 certifies it. If f(U−1)=f(1), that one position excludes all remaining targets. Otherwise with at most two outputs the next reading is forced to agree with f(U−1), so it can be omitted and all other positions tested. Either way (3) fails. This proof uses n≥2.

**Upper bound.** The ternary clock of lean/Collision.lean emits the parent last-tick word on the reference block. On candidate i, the sole flip at offset i+1 changes an interior zero to a third symbol, or changes the final one to zero. The third symbol prevents accidental matches with a shorter old word. The final all-zero target still requires all n offsets together. See lean/Ternary.lean: the exact sum and peak laws hold even for the same target set, and BinaryEdge invokes them to construct the hard instance. The three-element type is Option Bool. Lower and upper are separate machine-checked theorems.

**Counterexample to dropping the harm distinction.** On the parent binary sensor, replacing the added rows by zero-harm rows means each earlier flip (i+1<n) is matched by the shorter row i+2; Ternary.collision proves Good. The old common-target lower construction cannot simply be reused after that change.

**Audit.** Recompile with Python 3.10+ and standalone Lean 4.19.0 on PATH:

    shasum -a 256 -c SHA256SUMS.txt
    python3 -B verify.py "$(mktemp -d)/build"
    python3 -B faces.py

faces.py checks reference words with arbitrary same-length alternatives (targets with at least U ticks, harms zero). All bad alternatives are used together: adding alternatives cannot decrease the singleton separating cost or the maximum individual cost. At zero harm the diagonal pairs already force a mismatch with each eligible old row; that mismatch automatically deals with any pair with the same first row. Hence the independent mask enumeration uses only those rows. Output triples: number of bad alternatives, singleton cover cost, maximum individual pooled cost. This is a finite check, not an unrestricted proof. The exact declarations and axiom index are in evidence/logs. No mathematical priority or hardware/RSI safety claim.
