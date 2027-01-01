# Finite decision for an unbounded sequence of replacements

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어](REPORT.ko.md) · [Proof](Adjoint.lean#L331) · [Theorem index](INDEX.md) · [Verification](build.log)

## Question and answer

The companion Theory Atlas uses one pair of stable two-layer updates. Here the pair is not fixed. Let L be a finite list of nonnegative integer 2×2 matrices. Each update uses the numerator A and the same positive integer denominator m. Let $s=m^2$, and let k be a positive minimum residence, in update ticks. A version may stay arbitrarily long; checking only the product of exactly k ticks would test a different problem. All choices of successive admissible versions are allowed, with no further switching graph. Assume **each transposed matrix is also admissible**.

Define E as squared Euclidean length. For every initial nonnegative integer vector x, any sequence of completed runs of length at least k, and any unfinished run (including a single tick), let y be the unscaled numerator after a total of t steps. Call the system bounded when

$$
\exists C\in\mathbb N\ \ \forall x,t,y\ \text{as above},\quad E(y)\le C s^t E(x).
$$

[Residence.decision](Adjoint.lean#L331) proves that this infinite family of requirements is **equivalent to a finite Boolean test**. For every A and every integer $k\le n<2k$, take columns $u,v$ of $A^n$ and put $H=s^n$. Check

$$
E(u)\le H,\qquad E(v)\le H,\qquad
(u\cdot v)^2\le (H-E(u))(H-E(v)).
$$

There are k block lengths per allowed version. This is a count of checks, not a bit-complexity claim. The executable predicate [check](Adjoint.lean#L317) expects the preconditions; an upstream caller must also enforce closure and positive k and s to interpret a failure as a refutation. The empty menu is vacuous. The concrete examples are nonempty. The variable named Safe refers *only* to the displayed boundedness property.

## Proof in four steps

1. **Sufficiency, without closure.** Every length at least k splits into pieces in [k,2k−1] by repeatedly removing k when the remainder will still be at least k. If each piece is nonexpanding, completed runs cannot increase normalized length. A last unfinished run shorter than k has a finite common bound from the finite menu. [long](Adjoint.lean#L100) · [bounded](Adjoint.lean#L114).
2. **Necessity under closure.** Suppose some such block P amplifies the squared norm by more than its scale H in numerator coordinates. Follow P with its transpose, then P again, repeatedly. Cauchy–Schwarz gives $E(Px)^2\le E(x)E(P^\mathsf{T}Px)$. Each successive energy ratio is at least the preceding one. A strictly excessive first ratio therefore exceeds any candidate uniform bound after sufficiently many repetitions. The Lean proof uses multiplication and a discrete growth estimate; no real eigenvectors or numerical tolerances are needed. [rebound](Adjoint.lean#L61) · [propagation](Adjoint.lean#L157) · [necessary](Adjoint.lean#L201).
3. **Eliminate vectors.** Nonexpansion becomes $2cxy\le l x^2+r y^2$, with $l=H-E(u), r=H-E(v), c=u\cdot v$ after the two axis tests. If $l>0$ the integer witness $(x,y)=(c,l)$ forces $c^2\le lr$; if $l=0$ use $(r+1,1)$ to force c=0. The reverse uses twice-the-product ≤ sum of squares. [quadratic](Adjoint.lean#L228) · [gramIff](Adjoint.lean#L302).
4. **Eliminate block lengths.** Each mode contributes exactly the list of powers k through 2k−1, inclusive, to the Boolean test. [eliminate](Adjoint.lean#L320) combines the finite loops with the block criterion. The inequalities are weak: equality can be bounded without decay.

## Challenge cases

- [Atlas example](Adjoint.lean#L344): the original numerator and its transpose at m=4 fail k=1 and 2 and pass k=3. This module checks the same explicit constants without importing the earlier proof.
- [Closure removed](Adjoint.lean#L364): a singleton mapping $(x,y)\mapsto(2y,0)$ has at most fourfold squared amplification and vanishes in two ticks. It fails the k=1 test despite being bounded.
- [Residence can fail for every k](Adjoint.lean#L413): take $S=\left(\begin{smallmatrix}0&2\\1/2&0\end{smallmatrix}\right)$ and its transpose. Each has square I, so the individual systems are bounded, **not strictly contracting**. A two-tick-only test passes. For every k there is a legal odd length with the same gain as S itself. Alternating that block and its transpose destroys boundedness. Thus the fixed Atlas threshold cannot be generalized to “just wait sufficiently long” for merely bounded versions. This does not contradict sufficiently slow switching for a finite family of strictly stable linear maps.

## Reduction to prior mathematics

This is a formal construction, **not a first-discovery claim**. [Dehghan, Ong and Chen, 2011, §III, Eq. (5)](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc-2011/data/papers/1493.pdf) explicitly use the k…2k−1 decomposition for dwell-time invariance. Their set constraints and assumptions need not be identified with our arbitrary finite bound and unfinished tails. [Boyland and Harrington, Proposition 4.6](https://arxiv.org/pdf/1103.1829#page=20) give the transpose argument for a maximal two-norm matrix.

For a reduction on paper, apply that argument to the finite **block** family $P=(A/m)^n$, k ≤ n < 2k. If a maximizing P has norm above one, $P^\mathsf{T}P$ has an eigenvalue above one; repetitions are legal at those block lengths. If all norms are at most one, decomposition and submultiplicativity suffice even at equality, with a finite unfinished-prefix factor. The three inequalities are precisely the 2×2 positive-semidefinite test on $H I-(A^n)^\mathsf{T}A^n$. This explains the core by existing mathematics rather than relying on novelty by vocabulary. The Lean necessity argument works directly on the nonnegative integer domain. The real-matrix reduction is separate. Transposition closure is a convenient sufficient hypothesis for the equivalence, not claimed minimal.

## Reproduction

Extract outside the Theory Atlas folder. In this directory with Lean 4.19.0 and Python 3.12 run `LEAN_NUM_THREADS=2 python3 -B verify.py`. Do not use the initial evidence-recording option. The [runner](verify.py) rebuilds [Adjoint.lean](Adjoint.lean) in an empty temporary directory with warnings as errors, compares direct and imported axiom output under `--trust=0`, audits explicit declarations, checks eight deliberately false [controls](Reject.lean), and compares [Lean enumeration](Compare.lean) with independent trace/determinant tests. The [6,144 rows](evidence/runs.csv) are keyed by the four base-4 digits of the matrix (least significant first, row order), denominator 1…4, and k=1…6. The last column is the predicate result for the matrix and its transpose. A zero there is not a failed proof. [Axioms](evidence/axioms.log) · [types](evidence/types.log) · [expected failures](evidence/negative.log).

This supplement and the Atlas are separately reproducible. The general criterion covers an explicitly restricted switching architecture, not a universal classifier of RSI or an assurance of physical shutdown.
