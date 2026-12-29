# RCC v1.8.0 — independent local rebuild and mathematical challenge

**Disposition: pass for the inspected Lean statements. Scope restrictions below are material.**
Separate AI-agent run on Apple Silicon macOS. This is neither independent human
peer review, independent proof-assistant verification, nor Linux provenance.
The reviewer also constructed the earlier hand counterexamples in
ADVERSARY.md and collaborated on EFFECTIVE.md; review of those parts is not
independent of their authorship.

## Rebuild and integrity

- Lean 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94. A fresh
  stock directory linked only 92 inherited non-V object files. LEAN_PATH
  contained that directory only. Recompiled all 16 new V modules from
  byte-identical sources in an independently computed topological order
  with warnings as errors and maxHeartbeats 240000. All 163 new theorem
  names and source locations match the inventory. A separate joint import
  of all 108 modules checked 797 public names, 141 without axioms. All
  797 dependency sets match the release axiom manifest. The 22 declared
  positive controls compiled together. Each of 22 deliberately negated
  types rejected the corresponding witness with a type mismatch. These
  negative controls test the checker, not theorem independence.
- Lean 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d. Used the
  local native compile function with separate peer output and home. Only
  inherited RateCore, Numeric, Series, VerifiedRate, Transfer17, Joint and
  Mathlib artifacts were linked from the prior check directory, alongside
  prepared dependency/public library paths. No earlier Transfer18, Phase,
  Physical, Risk or Transitive18 object in that path. All four new proof
  assemblies compiled; analytic-only name counts are Phase 9, Physical 5,
  Risk 10. Rechecked all 24 analytic declaration entries including source
  line and axiom set. A fresh import of Physical plus Risk checked 47
  names including the 23 ported packet/clock theorems. The release
  Transitive18 import and independent PEERImportCheck agreed on all 47.
  The native and grouped assembly hashes in the release manifest match the
  generated sources. Only the grouped dependency arrangement was used for
  this local analytic recompilation.
- Five deprecation warnings in generated Transfer18 concerned if_pos and
  dif_pos. The first peer wrapper treated every warning as fatal after a
  successful compile. I inspected all five, allowed only that diagnostic
  class on this bridge, retained the log and continued. Stock diagnostics
  remained warning-fatal. There were no proof or elaboration errors in the
  rebuilt modules.
- **187 distinct new theorem names** (163 stock + 24 analytic), not 187
  independent mathematical discoveries. Nine of the new stock theorems
  had no axioms. Every detected dependency was among propext, Quot.sound,
  Classical.choice. Eight repeated names reported Classical.choice in
  4.37.1 but not 4.19.0: Raw.live, Raw.nextRecord, Time.regularIff,
  Time.compare, Time.prefixDominance, Time.widthStep, Time.count and
  Time.irregular. Do not substitute one toolchain's dependency vector for
  the other. No ported name was counted twice. This peer check does not
  replace a kernel dependency graph traversal, upstream library build,
  proof-source audit of Matveev, clean public archive extraction or CI.
- All 19 Lean source hashes remained unchanged over this run. The transport
  harness was being assembled concurrently: Risk was compiled explicitly
  and the added Transitive18 assembly was later independently compiled.
  The final harness output was matched byte-for-byte for each proof assembly;
  the early transport.py hash in sources.json is not the final harness hash.
  An interim comparison to a changing manifest was superseded by checking
  both full 11-entry assembly sets and both joint imports.

## Equivalence challenges

1. **Rate cuts and admissibility.** Resource.Sustains represents a lower
   liminf cut only for q positive. The tolerance 1/(kq) is taken for k>0.
   A single optimizer realizes all rational cuts in System.optimum; this
   is stronger than the existence of varying policies below the supremum.
   EndToEnd.frontier requires Full, a fixed helper budget and a code
   supporting every stage, even if the completion clock is bounded or idle.
   If the hint condition fails, the formal Operational class is empty,
   including at p=0. Do not call zero attained unless separately adjoining
   idling or allowing truncated codes. The equations do not verify that
   any real update improves a deployed system.
2. **Wire versus physical time.** Physical.deadline assumes zero cumulative
   origin and at least one additional bit at every sampled deadline. It
   constrains B composed with tau; it does not itself certify ordered real
   deadlines, fresh evidence or usable transport. Phase.simple and loglog
   are for nonnegative coefficients, using Lean's total logarithm and
   natural ceiling at small indices. The clipped rotation calendar and
   dyadic obstruction disprove an unrestricted sum converse, even at unit
   asymptotic delivery. They are hand proofs, not consequences of replacing
   a signed subtraction with natural subtraction.
3. **Finite state and source anticipation.** VMargin and VWindow establish
   bounded positive slot flow iff uniform service window on a monotone
   calendar. VInterface gives the deterministic-state necessity and VBlock
   actually proves Block.stateIff and Block.previewIff, including transcript
   locality, not merely bounded arithmetic. State updates are specified
   extensionally on reachable inputs; the state can depend on public time.
   A bounded persistent state is not bounded construction time, scratch
   space or maximum packet length. The separate phase-independent dictionary
   and the polynomial-time logarithmic-lookahead argument are by hand.
   Causal.noPreview disallows future dependence of the preamble as well.
   Causal.strict and near range over finite state limits chosen per design,
   not one prescribed uniform limit shared by the approximating family.
4. **Optimization.** System.Plan uses cumulative completion bounds and
   constant-duration lanes. It does not enforce release-dependent or
   serially dependent candidates, nor adaptive causal decisions about
   unknown future service. Delaying the optimizer by fixed L preserves
   asymptotic cuts for the simple stronger start-bound convention but not
   every deadline. The composed witness need not win pointwise: the forced
   first unary digit needs no packet. Portfolio.sharp checks given primal
   and dual certificates; existence of these by finite LP arguments is not
   encoded in that theorem. Feedback.realize reverse-designs service from
   the requested clock, rather than predicting its physical availability.
5. **Failure events.** Risk proves real-algebraic survival and budget
   identities, not construction of a probability space. The interpretation
   requires hazards conditional on survival, and the infinite event union
   uses probability continuity. Raw marginals cannot be multiplied without
   extra structure. Risk.correlated is one hazard schedule, not a
   mechanized coupling of events. Mean work divergence additionally needs
   the exponential lower hazard floor, positive scale and exponent, and a
   lifetime budget below one. Queue containment needs inclusion by actual
   job identity and checker soundness; a count inequality alone cannot
   establish deployment safety.

## Novelty and attempted invalidation

The source cut, integer recursion, series transfer, hazards, inverse clocks,
bankable resource rows, fixed-duration lane coloring and matching-price
certificates are reductions or model-specific combinations. The bounded
window necessity follows by odd/dyadic divisibility and a uniform loss count,
or from the earlier weighted lower bound after a segment reduction. The
burst counterexample exploits anticipatory block coding and irrational
rotation; the converse obstruction uses only a doubling orbit. None alone
supports a new general law of self-improvement. The finite-query selector
with supplied budget is a narrower contribution candidate: a computable
family of finite code sets does not by itself select a compatible infinite
code stream. Priority would require comparison with existing effective
selection theorems with identical one-sided modulus and overhead. This run
did not conduct a new external literature search.

The finite checker was rerun: first two blocks through cuts 0/5/18 passed
for the regular and paired calendars. It certified 6,634,656 and 8,086,662
occupied cells by interval respectively, not that many independent full
paths. The nine reset blocks and dyadic counterprofile controls also passed.
These finite outputs are not infinite proof or empirical RSI evidence.

## Receipt pointers (SHA-256)

- Frozen Lean source map: dc3d60b30e84ada7abfe2aef3535d9d2ea0f8402d1f0967f8dafac44d7ff69ae
  (sorted compact JSON mapping all 19 repository-relative Lean paths to SHA-256).
- Final transport.py inspected: 7c57c8949c4e3699c98f231030e4d0c5debf9b0b4a029e2176d7b6d5ed4b830e
- Analytic release manifest: a31ee618afc24989923209c036bf1dfa47ff6374bf9bd99dba1f9c22639656e0
- Peer audit.json: 61568985f20fbfa1a9d42da45959d50acc37ea48018b57c99cf893d0c5941612
- stock/JointStock.log: 245168490b4c141514a1bcfb53fd1eac0e3f50f7c96b4f717f1d0e05a5e14da8
- analytic/PEERImportCheck.log: 06df9c4b4197bed380d369316420c41461dcc634ca5511a7c3477edfb964fa8c

No release, remote operation or repository source edit was performed in this
verification pass. This receipt refers only to the inspected snapshots.
