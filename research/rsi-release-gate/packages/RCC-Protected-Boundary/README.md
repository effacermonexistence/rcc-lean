# RCC Protected Boundary · authority synthesis across self-modification

Ben Bae · Lua (AI collaborator) · Omar AGI · 2026-12-31 UTC · local research artifact

[Korean report](REPORT.ko.md) · [Theorem index](INDEX.md) · [Formal types](logs/Types.log) · [Axiom inventory](logs/INDEX.json) · [Parent ZIP](parent/RCC-RSI-Effect-Invariant.zip)

The result is about unmediated authority in a finite discrete model. No OS-wide policy, device firmware, cloud permissions or product deployment is changed. No live incident is reproduced. The question is whether an admissible configuration exists, not whether one has already been deployed.

## Reproduce

Verify the separate ZIP digest, unpack into a fresh directory, and inspect the programs before running them. The portable route requires CPython 3.10+ and Lean 4.19.0 with Std. Set LEAN to the absolute compiler path if needed. No project .olean is shipped. On GNU platforms use sha256sum in place of shasum.

    shasum -a 256 -c SHA256SUMS.txt
    python3 -B verify_all.py

This checks the hash manifest, rechecks the 39 modules in a fresh private build, verifies the original ZIP and inherited declarations, audits axiom dependencies, requires rejection of 60 false assertions, runs the inherited tables, cross-checks the new finite tables, reproduces the two map-specific Lean certificates and repeats the local broker on recorded synthetic input. It then imports no project binaries and compiles all proof sources as a single unit with --trust=0. The second pass verifies its complete dependency report against the first. It is the same compiler on the same host. Empty compiler logs record silent invocations; see [return codes](logs/RECEIPT.json). The intentionally false files in controls are not theorem modules.

To run a **fresh** child confinement experiment in addition to all the above, use the following instead. Requires an Apple silicon lab Mac with Xcode CLT and sandbox-exec. There is no attempt to enable kernel facilities, emulate the OS on other platforms, or fall back to an unconfined test as a success.

    python3 -B verify_all.py --mac-lab

The trusted supervisor restricts only its own fixed test child. The child appends to markers in a freshly allocated private scratch directory; it accepts no arbitrary paths. The control and two confined runs use separate directories. The broker is invoked after the fixed child exits. Reads, permission results and file images are available in [capture.json](evidence/mac/capture.json). This is not a production sandbox profile, a proof of arbitrary-program isolation, or a live broker for a real device. The demonstration uses a single trusted host and checks one kind of OS effect; it does not handle an adversary with administrator privileges.

## Evaluate a proposed map

The following commands create a separate output directory that must not exist. Neither applies system settings. Use only a reviewed local map, not a network scan or guessed topology.

    work="$(mktemp -d)"
    python3 -B layout_check.py configurations/isolated.json "$work/admissible"
    python3 -B layout_check.py configurations/unavoidable.json "$work/rejected"

The model format uses 1–12 numbered sites in this demonstration CLI. IDs start at zero. Sources are possible roots of unmediated modification authority. Roles specify the seven protected locations. A mandatory edge cannot be removed by the editor and can transmit at every step. Offered edges are optional. Every retained capability must be included in the transition model. Arbitrary input strings never enter generated Lean source. The input size limit is for the demo, not the mathematical theorem. Do not treat the map as self-authenticating.

Each evaluation writes SuppliedMap.lean, Lean.log and result.json. The compiler checks the decision, the backward closure and the edge-by-edge output of the filter. Both [admissible](evidence/isolated/result.json) and [infeasible](evidence/unavoidable/result.json) certificates must compile. On infeasibility the CLI intentionally withholds an installable relation. Unreachable nodes may retain permissions **only** relative to the chosen reachability envelope. A role can share a logical site with another role; that does not make them different physical fault domains.

## Mathematical results

**Static synthesis.** For n sites let U be injection sites, P protected sites, H a mandatory relation, and R the set of sites from which a finite H-path reaches P (including paths of length zero). Starting from P, close backwards under H for n steps. [Anchor.stabilizes](proof/Anchor.lean) follows by counting strict increases. Its complement is the greatest safe H-closed pool. A shield that leaves H intact and edits only optional edges exists iff U and R are disjoint. If so, retain H and every offered edge except those from outside R into R. All sources are outside R; no possible sequence of these transfers can reach P. Conversely a source in R already has a mandatory path. [Anchor.synthesis](proof/Allocation.lean#L73) and the inclusion maximum concern a fixed pool and raw authority, not global service utility. Under a conservative overapproximation the positive direction transfers by inclusion; a physical impossibility claim needs realizable paths.

**Unknown versus varying.** For a nonempty library of possible mandatory relations on the same sites with the same sources and sinks, two games differ. When one unknown relation persists, feasibility against every choice is equivalent to feasibility for every individual relation. The proof can discard all discretionary edges for this claim. When any library member may be selected on every step, feasibility is equivalent to the union relation being viable. Necessity constructs one entire time-consistent schedule witnessing the path. Sufficiency filters against the union. This distinction does not automatically extend to correlated mode schedules. [Drift](proof/Drift.lean)

**Migration.** A plan supplies a pool that may carry arbitrary worker authority. A proposed transition must include all new sources, exclude every next protected site, contain mandatory images of the old pool and be closed under the next steady-state floor. A rejected edit retains old mandatory links and self-retention; it does not partially install the new plan. A successful transition uses the cross-version transfer description, including every relevant storage and intermediate action, not a combination of unrelated frozen snapshots. The candidate chooses a version, a pool and optional links. The host cannot define what roles mean or invent a clearance certificate: the installed and proposed identities index a trusted catalog. Arbitrary proposals are permitted, not arbitrary falsification of that catalog. [Handoff](proof/Handoff.lean) · [Config](proof/Catalog.lean)

**Integration.** [Protected.main](proof/Protected.lean#L69) permits entirely arbitrary external replacements from the moment any protected role is exposed. In the computed maximal-flow model the moment never occurs after a viable boot and checked transitions. This transfers the inherited authorization, accounting, STOP and restricted task-growth results. The stronger fixed-slot confidentiality theorem is a separate mode. The mapped sink concerns unmediated writes, not ordinary approved outcomes. Any additional bypass, unexpected external action, error in the hardware catalog or omitted path is a new implementation premise, not ruled out by the proof. [Restore](proof/Restore.lean) treats recovery of the worker as distinct from the protected service: it cannot roll back high-water marks, wipe the STOP latch or reissue an old queued ticket. It does not implement a persistent hardware counter.

**Independent enumeration.** [Maps.lean](controls/Maps.lean) computes outputs. [Python](scripts/independent.py) uses forward traversal for three-site graphs, explicit words up to two edges for the switching game (a shortest path is simple), and direct destination-set inclusion for handoffs. Output order and one-byte coding follow the loops in the two source files. There are 32,768 graph/source/protection triples; 4,096 ordered pairs of loop-free three-site graphs; and 4,096 two-site migration assignments. These counts are not probabilities. The two configuration certificates are excluded from the 346 theorem and lemma declarations.

## Evidence boundaries and prior work

The ingredients include backward reachability, common invariants, runtime shielding and observation equivalence. We make no mathematical priority claim. Useful comparisons are [Shield Synthesis](https://arxiv.org/abs/1501.02573) for a separate safety mechanism, [ModelPlex](https://www.cs.cmu.edu/~smitsch/pdf/modelplex.pdf) for evidence connecting a model to a running system, and [seL4's explicit statement of verification assumptions](https://backend.sel4.systems/Verification/assumptions.html). These sources do not establish safety of this design.

The parent archive remains byte-identical. Prior GPU and Verilog work is historical; this study checks the inherited Lean modules and table outputs but does not repeat every ancestor's physical, synthesis or solver trial. Earlier compilation errors in evidence/development are preserved as diagnostics, not as final results. No custom axiom, admitted proof, native_decide or external solver output is accepted as theorem evidence.
