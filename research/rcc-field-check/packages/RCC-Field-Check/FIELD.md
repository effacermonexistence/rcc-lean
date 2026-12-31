# Evidence ledger · HOLD

**Live object:** Does the physical deployment satisfy the prior [EnergyGate.physical](https://github.com/effacermonexistence/rcc-lean/blob/f18928770a1456a4d544b712165f39278f22f776/research/rcc-physical-decay/packages/RCC-Physical-Decay/proof/EnergyGate.lean) assumptions? The GPU trace exercises a different endpoint. A file block is not an energy quantum. The answer for an external installation remains unresolved.

| Claim | Present evidence | Required to promote |
|---|---|---|
| Multiple source outputs may accumulate | Separate and grouped Metal commands observed at a shared event boundary. | Define the real sink, aggregation window, clocks and all routes. Measure delivered effects there, including duplicates and delegated work. |
| A local stop can reject uncommitted work | Early staged controls; late committed control still emitted. | Inventory all in-flight work, protect the receiver, specify and test failure, timeout and recovery semantics. No immediate success message for an incomplete drain. |
| A physical board isolates every feed by the modeled deadline | No connected target board or independent trip record in the evidence. | Revision-specific route inventory, terminal measurements of command, contact and load, fault coverage, common-cause and independent timebase evidence. |
| No new source or backfeed after cut | Not measured. | Independently reviewed power paths and storage inventory, including backup sources, recovery, other conductors and re-energization. |
| Stored energy and retention fit the uncertainty box | No calibrated voltage/current/energy observations for that load. | Equipment-specific initial upper bound, time resolution, voltage/current uncertainty, load-side calibration, aggregate residual energy and evidence about unmeasured tails. |
| Arrival delayed by at most 0.2 s | Not established. Event scheduling was imposed, not measured as a site bound. | A conservative end-to-end latency bound through the actual load, with clock errors and outstanding transfers covered. |
| Energy below 100 µJ rules out the target hazard | Not established. This is an illustrative threshold. | Independent hazard model establishing the implication for that particular effect. Data already sent or a remotely powered actuator need a separate analysis. |

The prior **2.7 s / 3.9 s** values are conditional illustrative bounds, not a Mac shutdown time, an energy measurement or certification. Do not map a single test result to an all-future guarantee. Supply a qualified test record or use a suitable isolated, low-energy test fixture for the deployment-specific questions; do not use a laptop battery, charger or mains circuit as the test load.

The first useful two-Mac test would give the receiver an independent stop channel and measure whether queued work survives endpoint retirement, disconnection and restart. That would be a distributed software test only. No second-host connection was attempted.
