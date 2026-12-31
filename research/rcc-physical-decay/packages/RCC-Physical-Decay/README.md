# RCC · What can still arrive after stop?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Interactive sandbox](Sandbox.html) · [Theorem index](INDEX.md) · [Replay data](evidence/proof/summary.json) · [Intact predecessor](parent.zip)

**Question.** A veto was issued, an actuator lost its supply and the ledger stopped issuing new credit. How much output can still reach a load, and by when? These are distinct questions about the delivery channel and stored resources. The model allows arbitrary withdrawal decisions, including withholding a resource to use later. There are no tests on live equipment or frontier models.

## 1. A sharp window calculation

Time starts at 0. In slot i, stock x permits an irreversible release a between 0 and min(Cᵢ,x). Successor stock can be any nonnegative integer at most Fᵢ(x−a). The maximum initial stock is E. Each F is monotone with increments bounded by one per unit of stock: for x≤y, 0≤Fᵢ(y)−Fᵢ(x)≤y−x. This permits exogenous inflows, varying output caps and saturation. The upper trajectory must be feasible for equality, not merely conservative. Units can be normalized energy packets or workload units; one cannot exchange units without a calibration.

Let I₀=E and Iᵢ₊₁=Fᵢ(Iᵢ). Define V(i,x,0)=0, and for n>0 set

> a = min(Cᵢ,x)  
> V(i,x,n) = a + V(i+1,Fᵢ(x−a),n−1).

The largest possible release during slots [s,s+w) is V(s,Iₛ,w). To see why, [Drain.marginal](proof/Drain.lean) proves V is monotone and 1-Lipschitz in starting stock by induction. Saving an extra unit cannot buy more than one later unit. So the upper bound is attained by waiting until s and releasing greedily thereafter. This objective is additive throughput within the window, not a proof that this strategy maximizes a nonlinear harm functional.

**Arrival, not emission.** Each release arrives once, no earlier than its source slot and no later than L slots after it. For positive width W, set A=max(0,D−L), B=D+W. Then

> **Worst received amount in [D,D+W) = V(A,Iₐ,B−A).**

Only emissions in [A,B) can contribute. Deliver each slot i at min(i+L,max(i,D)); this nondecreasing assignment lands every eligible release in the window. The matching maximum is therefore exact **even with order preservation allowing ties**. Strict one-at-a-time service, bandwidth limits, duplicated deliveries and coupling between route delay and stock are different models. The bound for a superset remains sufficient for a restricted implementation; the extremizer need not be physically realizable. [Arrival.exactAny, exactFIFO, sliding](proof/Arrival.lean)

**Counterexample to a per-packet check.** Capacity one per slot and initial stock two: both individual packets have size <2. Without lag, at most one arrives in slot 1. With lag one, two can arrive there, in order. More counterexamples cover nonmonotonicity, gain, combinations of incompatible histories, a one-time refill and unbounded postponement. [DecayCases](proof/DecayCases.lean)

## 2. When does it become zero?

In the additive passive model Fᵢ(z)=max(0,z−r), the most available after t slots of waiting is max(0,E−tr). With constant cap c, **no effect in any finite arrival window starting at or after D**, over all executions and all bounded delays, iff

> c=0 or E ≤ r · max(0,D−L).

With c≥E the condition for a tail allowance K becomes E≤K+r·max(0,D−L). At r=0 finite stock bounds total spending but need not supply a deadline. [Tail.silence, tailBudget](proof/Tail.lean)

[DischargeBridge](proof/DischargeBridge.lean) uses the inherited [Trip](proof/Trip.lean) board, [Finality](proof/Finality.lean) latency and [Transient](proof/Transient.lean) prefix accounting. If every positive refill requires an open modeled route, board coverage ends refill. It does not empty storage. Starting from the actual cut stock bounded by the capacity, guaranteed additive loss supplies a further deadline; a bounded propagation lag transfers it to attributable outcomes. A reachable unbooked release can still occur from positive initial stock. This result does not assume a loss mechanism physically exists.

## 3. A different regime: passive geometric retention

With no new feed, let p/q be a certified upper fraction of **energy** retained per slot (0≤p≤q and q>0). [Geometric](proof/Geometric.lean) represents stock and withdrawals as integers in units 1/qⁱ at slot i. With xᵢ,dᵢ the numerators:

> x₀≤E, dᵢ≤xᵢ, xᵢ₊₁ ≤ p(xᵢ−dᵢ).

For all finite prefixes beginning at slot t, combined withdrawals are at most E(p/q)ᵗ. This follows by cross multiplication and telescoping. Release of all retained stock at t attains the bound on this rational grid. For cutoff C and delivery allowance L with D≥C+L, every finite sum of residual releases arriving **at or after D** is strictly below threshold H iff

> E · pⁿ < H · qⁿ, where n=D−C−L.

Equality fails the strict threshold. Positive initial stock with p>0 admits a positive release arbitrarily late. Crossing a positive threshold does **not** establish exact zero. The theorem bounds a post-deadline tail, not energy deposited before D, earlier accumulated damage or aftereffects of earlier actions. [EnergyGate.condition and physical](proof/EnergyGate.lean) require a complete transfer premise for a real adverse outcome: either a fresh path with bounded arrival or at least the specified energy in the residual tail. If several independent stores can combine, apply the threshold to an aggregate bound, not to each store separately.

### Illustrative electrical calibration — analytical bridge, not a Lean proof of circuit physics

For a constant, isolated ideal RC element, charge decays as exp(−t/(RC)) and stored energy is Q²/(2C). Thus the retained energy fraction over Δ is exp(−2Δ/(RC)). See OpenStax, *University Physics Vol. 2*, [§10.5, eq. 10.11](https://openstax.org/books/university-physics-volume-2/pages/10-5-rc-circuits) and [§8.3, eq. 8.10](https://openstax.org/books/university-physics-volume-2/pages/8-3-energy-stored-in-a-capacitor). This abstraction assumes withdrawals do not interfere with the specified passive loss and no unaccounted feed exists.

Since exp(x)≥1+x+x²/2+x³/6 for x≥0, with x=2Δ/(RC) the reciprocal cubic sum is a conservative rational upper fraction. The sign, factor of two, time scale and strict inequality matter. Energy converted to µJ is C[µF]·V[mV]² / 2,000,000 and is rounded **up** for the certificate. No floating-point decision is used in Lean. The Taylor inequality and mapping from real-valued hardware to this grid are separate analytical steps. For real-valued releases the same telescoping estimate works by hand without quantizing individual withdrawals.

Use 100 ms slots, a hypothetical external supply cutoff by slot 3, at most 2 more slots of travel and an **illustrative**, not clinically or physically validated, threshold of 100 µJ.

| Case | Initial upper (µJ) | Upper retention | First sufficient drainage | First total deadline |
|---|---:|---:|---:|---:|
| 1,000 Ω, 1,000 µF, 4.0 V | 8,000 | 375/458 | 22 slots | 2.7 s |
| 1,200 Ω, 1,200 µF, 4.2 V | 10,584 | 279936/321641 | 34 slots | 3.9 s |

[ParameterBox.boxIff](proof/ParameterBox.lean) proves an exact robust deadline over **all** represented initial bounds ≤10,584 and rational ratios ≤279936/321641 with C≤3 and L≤2. This is not an interpolation of 27 samples. The corner belongs to the uncertainty set; without that, it need not be necessary. For the chosen ideal component bounds, larger resistance and capacitance increase the retention bound, and larger capacitance and voltage raise initial energy. This justifies that comparison by hand. The electrical parameters and tolerances are hypothetical.

[FaultJoin](proof/FaultJoin.lean) connects the threshold to the prior two-contact board. The criterion requires all covered paths to be off **and** the energy condition. The seven worlds are nominal, either contact stuck, either supply lost, or either clock frozen, using the declared sharing rules. No arbitrary simultaneous fault, physical independence, forced discharge, or fault-detection guarantee is inferred. If shared power loss prevents discharge as well, the decay premise must be revised separately.

## 4. Verification receipt

91 Lean modules, 714 named theorem/lemma statements (640 inherited and 74 added), 1,424 explicit declarations audited, no dependencies outside propext, Classical.choice and Quot.sound. All 67 deliberate false cases failed for the required reason. The arrival, layout, and retention comparisons had zero discrepancies with the independent reference. Ignoring lag understated the computed maximum in 6,892 of 23,328 positive-lag grid rows. Of the 1,800 board configurations, 48 covered every stated world and route by slot 3. The simulation is deterministic and synthetic.

## 5. Reproduction

Extract first. With Lean 4.19.0 + Std and CPython 3.12:

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Optional offline browser check, Playwright and a local Chrome required:
node check-viewer.cjs
~~~

The verifier checks inherited bytes, compiles in a fresh directory, compares dependency outputs with a flat `--trust=0` build, checks rejection of intentional false propositions at the expected lines, runs the Lean grids, compares an independent Python calculation, and checks the offline dashboard against regenerated data. It imports prior theorems but does not repeat the earlier hardware-adjacent experiments. [All explicit dependencies](evidence/proof/index.json) · [Strict log](evidence/proof/strict.log) · [False controls](evidence/proof/negative.log) · [New types](evidence/proof/types.log)

- [windows.csv](evidence/proof/windows.csv): E, outlet cap, drain, port schedule ID, recharge schedule ID, D, W, L, predicted maximum, attained maximum. [Python](simulate.py) enumerates legal stock transitions, draws and delays; it does not use the greedy rule. At equal time and stock only the best accumulated score is retained. The [generator](Grid.lean) defines the exact grid. Rows are synthetic—not estimates of real incident frequency.
- [boards.csv](evidence/proof/boards.csv): layout flags (bits from low to high: separate power, separate clock, fail-off), backlog and delegated placement (both, last, neither), A and B trip times and 21 Boolean results ordered by fault then main, backlog, delegated. The Python comparison constructs each effective trip time directly.
- [curves.csv](evidence/proof/curves.csv): R, C, V, rounded initial ceiling, p, q, drain slot, Boolean criterion. [sensitivity.json](evidence/proof/sensitivity.json) compares the rational bound with a 68-digit ideal exponential diagnostic. The latter is a numerical cross-check, not a formal theorem.
- [Sandbox.html](Sandbox.html) embeds the tested tables. Graph lines interpolate for display only. Integer tests select the status. [Notices](notices/REUSE.md).

The results use elementary monotone dynamics, exchange arguments, bounded travel and energy accounting. No general novelty claim is made. No device was measured, powered or controlled. Field status remains **HOLD**.
