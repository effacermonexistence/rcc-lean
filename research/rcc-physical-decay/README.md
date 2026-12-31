# RCC · What can still arrive after a stop?

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Research supplement · 2026-12-31 UTC

A source can already be off while the last load is still receiving work. A source-side cap on individual outputs can also miss the total received at a single instant. This supplement asks how to compute the remaining exposure and which assumptions a deployment would have to justify.

[Full research ZIP](archives/RCC-Physical-Decay.zip?raw=true) · [SHA-256](archives/RCC-Physical-Decay.zip.sha256) · [한국어 보고서](packages/RCC-Physical-Decay/REPORT.ko.md) · [Paper & assumptions](packages/RCC-Physical-Decay/README.md) · [All proofs](packages/RCC-Physical-Decay/INDEX.md) · [Earlier research](../rcc-effect-coverage/README.md)

## Results worth challenging

1. **An exact receiving-window bound.** If a delivery may be up to L slots late, to bound arrivals in [D,D+W) inspect releases as early as max(0,D−L). With the specified monotone, nonexpansive storage law and independent delays, waiting then spending greedily attains the upper bound. Nondecreasing arrival times still allow coalescence. [Theorem](packages/RCC-Physical-Decay/proof/Arrival.lean) · [Counterexamples](packages/RCC-Physical-Decay/proof/DecayCases.lean)
2. **Exact silence is different from a positive threshold.** Guaranteed additive discharge can yield a finite zero-output deadline. A positive multiplicative retention model instead admits a positive release arbitrarily late. [Additive](packages/RCC-Physical-Decay/proof/Tail.lean) · [Geometric](packages/RCC-Physical-Decay/proof/Geometric.lean)
3. **A robust deadline under bounded variation.** For one hypothetical RC calibration the first sufficient grid time changes from 2.7 s at nominal values to 3.9 s across the stated parameter box. These are conditional results for a 100 μJ example, not measured hardware ratings. The [box proof](packages/RCC-Physical-Decay/proof/ParameterBox.lean) concerns rational energy bounds. Mapping an actual circuit to that model is a separate obligation.
4. **A source cut and a load bound must both hold.** [Board integration](packages/RCC-Physical-Decay/proof/FaultJoin.lean) evaluates the declared fault family; [the transfer theorem](packages/RCC-Physical-Decay/proof/EnergyGate.lean) exposes the completeness assumption for outcomes.

## Check it

Extract the ZIP and open `Sandbox.html` locally. Change the component values, time, failure configuration and delay. The interface uses the verified fixture data; it has no live control path. Or use the extracted directory below with Lean 4.19.0 and CPython 3.12:

~~~sh
shasum -a 256 -c PUBLICATION.sha256
cd packages/RCC-Physical-Decay
python3 -Bu verify.py
~~~

- [Cumulative checks](recorded/RCC-Physical-Decay.replay.txt): 91 proof modules; 714 theorem/lemma declarations, 640 retained and 74 added; 67 expected negative controls.
- [Simulation report](packages/RCC-Physical-Decay/evidence/proof/summary.json): 34,992 arrival rows, 1,800 board configurations, 1,377 retention tests with separate Python comparisons.
- [Catalog](CATALOG.json) · [Publication inventory](PUBLICATION.sha256) · [Inherited notices](packages/RCC-Physical-Decay/notices/REUSE.md).

No universal RSI or physical installation certification. The proof applies to the declared transition laws, admissible deliveries, fault worlds and observation boundary. No actual equipment was controlled.
