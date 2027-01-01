# Verification, source boundaries and challenges

[English paper](README.md) · [한국어](REPORT.ko.md) · [Proof index](INDEX.md) · [Historical map](SOURCES.md)

## Reproduce

Check the published archive digest and extract into a fresh directory. Use Lean 4.19.0 and Python 3.12 (recorded on macOS arm64, CPython 3.12.16). No Mathlib, model calls, credentials or devices are required for the new core. From inside RCC-Control-Synthesis:

```sh
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -B verify.py
```

Do not put temporary files or other ZIPs inside the study root. [verify.py](verify.py) checks the inventory before and after execution. The authoring flag `--record` is not a replay and requires the proof record directory not to exist. Replaying verifies the regenerated proof directory byte for byte, and reconstructs the [offline viewer](Sandbox.html) payload. Open the HTML file locally. Optional separate browser checks with Node, Playwright and Chromium: `CHROME=/path/to/chromium node check-viewer.cjs`. See [viewer log](evidence/viewer.log). Recompilation from an empty extraction on this machine is not independent Linux replication.

### Input ledger

|Included in the current proof build|Modules|Theorem/lemma statements|
|---|---:|---:|
|Pinned Open Horizon parent|83|674|
|Additional historical RCC modules, unmodified|7|35|
|New Control Synthesis work|8|46|
|This dependency closure|98|755|

The [parent ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/dbd7d9def5937d0085e393a3bf0665b34c89c773/research/rcc-open-horizon/archives/RCC-Open-Horizon.zip) is external to this package. Save it outside the study and optionally run `python3 -B check-origin.py /path/to/RCC-Open-Horizon.zip`. [Parent digest and source pins](basis.json) · [Receipt](evidence/origin.log). The historical manifest in evidence/origin belongs to the parent only. The seven [additional inputs](anchors.json) are direct copies from the pinned commit: RCCBoundary, RCCAdoption, Reality, Team, Growth, Stop and Control. All 90 retained inputs have pinned SHA-256 values. [sources.json](sources.json) maps 50 selected historical files to their blobs by path, size and content hash; it is a research reading inventory, not a statement that every historical experiment or separate branch was executed anew.

Compilation checks each module with warnings as errors. The single-unit Lean check under `--trust=0` retains Std, concatenates the module bodies without local imports, and replaces standalone dependency print commands from five inherited files with a common audit. The dependency output must match the modular build. The scanner rejects placeholders, added axiom declarations and selected escape hatches. It covers 1,446 named explicit source declarations in the proof tree, not generated internals or test drivers. Of the proof statements, 93 report no axiom dependencies and 662 use a subset of Classical.choice, propext and Quot.sound. No inference of empirical validity follows from these counts.

[Build log](evidence/build.log) · [Formal receipt](evidence/proof/formal.json) · [Index](evidence/proof/index.json) · [New signatures](evidence/proof/types.log) · [Axioms](evidence/proof/axioms.log). The 148 inherited and 20 added [negative controls](Reject.lean) must be rejected with the expected false-decision diagnostic on the exact line. [Negative log](evidence/proof/negative.log). These are different from the mathematical deletion witnesses proved inside SevenCuts.

## Reference checks

[Grid.lean](Grid.lean) writes four headerless integer tables. [explore.py](explore.py) checks the exact cases and outputs in order, using a separate finite representation. The tests are diagnostics; the executable enumeration itself is not proved equivalent to the abstract theorem by Lean. No selected numerator is a system reliability estimate.

1. [Controller decisions](evidence/proof/controllers.csv): 8,192 cases. Columns: table, visibility, law, duty, cap, feasible. States, actions and initial credit cap range over {0,1}; the initial state is 0. Bit 4s+2a+t in table indicates a possible outcome t from s under action a. If the s-th law bit is set, action s is mandatory at that state. The observation is either constant or the current state. Duty 1 forbids an infinite tail of steps entering 0. The transition 0→1 costs one. The Lean grid searches the region, credits and cell-wise action; the only useful descending wait edge goes from 1 to 0. The Python grid executes every observation-only policy against nondeterministic outcomes, keeping reachable state/charge pairs and detecting a perpetual 0 self-loop. 1,868 feasible, 6,324 infeasible. Changing only visibility from clear to hidden loses 134 feasible cases. Requiring progress loses 1,500; reducing the cap from one to zero loses 460. Each comparison has its own matched pairs; never sum these overlapping effects.
2. [Menus](evidence/proof/menus.csv): 512 triples. Columns: three 3-bit allowed-action masks, pairwise feasibility, joint feasibility. Python checks set intersections. Six ordered triples pass pairwise checks but fail the joint test.
3. [Stop timing](evidence/proof/deadlines.csv): 1,600 combinations. Columns: k, R, T, M, feasible. Values k=0…8 cap J(g)=min(g,k); **9 is a sentinel for J(g)=g**, not a cap. R=0…3, T=0…9, M=0…3. D(g)=g, B(g)=g+1. Python constructs the two possible signal words at each of the first eleven generations. This covers the cap and exposes a finite failure for every tested serial deadline. The unbounded result is proved in [Ladder](proof/Ladder.lean), not extrapolated from these eleven generations. 260 grid points pass.
4. [Time](evidence/proof/rates.csv): 65 rows, N=0…64. Columns: advances, sum of increasing sample durations, sum of unit durations. A second running-total calculation agrees. The exact formula for all N is in [CutsAndRates](proof/CutsAndRates.lean).

[Summary](evidence/proof/summary.json). The bilingual viewer uses the 1,600 checked outcomes and the time table. It is for the two-code model, not a measurement of AI performance or a hardware simulator.

## Falsification guide

- For Spine, try a controller that chooses at incompatible lengths on two histories with the same shorter decisive prefix. A causal deterministic first response forbids that. A reader consulting an unobserved state or recording free side information is a different interface.
- Challenge the common-menu quantifier with overlapping but jointly empty menus. A proof by pairwise checks alone fails. Dropping any of the seven listed clauses gives a concrete countermodel. This does not prove every possible axiom basis needs seven members.
- In the distributed theorem every local action, including the response label, must have a finite determining prefix on the applicable region. Test private views separately, not their pooled union. A full-stream oracle that reacts correctly only at infinity is insufficient.
- In Ladder, try to avoid the worst generation by staying on a lower step. A stationary wrong response stalls on the same mode; strict progress is then absent forever. Conversely a finite stall in a different plant need not violate progress.
- The intervention deadline is meaningful for physical time only if transition charges cover sensing, delivery, computation and execution with a justified clock. Repeated proposals, physical side effects outside E, an ineffective stop path, changing the external target or resetting duty identities invalidate that mapping. A virtual model does not establish their absence.
- The nondecreasing score is stipulated externally. A generation counter is not independent evidence of a genuine capability gain. Finite observations do not establish future invariants, and an existence proof may not yield an efficient controller.
