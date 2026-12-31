# Independent checks, data dictionary and falsifiers

[English paper](README.md) · [Korean report](REPORT.ko.md) · [Index](INDEX.md)

## Replay from an empty extraction

Verify the archive with its sibling SHA-256 before extraction. From inside RCC-Commit-Recovery, run:

```sh
lean --version     # 4.19.0; see lean-toolchain
python3 --version  # tested: 3.12.16, including sqlite3
python3 -B verify.py
```

No Mathlib, network, access token, device or model is needed once the toolchain is installed. Keep the extraction clean, with temporary files outside it. Use a UTF-8 locale. For optional visual testing with Playwright installed, use `CHROME=/path/to/chromium node check-viewer.cjs`. Opening [Sandbox.html](Sandbox.html) locally reads only embedded records. The viewer does not issue commands.

[verify.py](verify.py) checks the inventory, starts with fresh module artifacts, compiles the 55 source modules in order, checks every explicit indexed item and compares the modular axiom log with a second single-unit Lean check using `--trust=0`. The single unit keeps Std and the source bodies; local imports are removed, and standalone axiom-print commands in Moving, Unbounded and Bridge are replaced by the common audit. The modular files themselves remain unedited. It rejects placeholders, custom axioms and selected escape hatches. [Index data](evidence/proof/index.json) covers the 836 named, explicitly written declarations captured by the project scanner, not compiler-generated declarations, diagnostics or the Lean implementation. Of 450 theorem/lemma statements, 54 have no reported axioms and 396 use only a subset of Classical.choice, propext and Quot.sound. No proof of physical correspondence or originality follows from this.

The checker demands that all 80 false examples in [Reject.lean](Reject.lean) fail at the intended lines with false-decision diagnostics, not generic build failures. Sixteen new examples precede 64 preserved controls. It reruns the finite and local DB checks, compares the full new evidence directory byte for byte to the stored one, regenerates the viewer string and verifies the inventory again. Do not pass `--record` for replication: this authoring mode requires a new output directory. Cross-platform text differences should be investigated, not silently rebaselined. Evidence was recorded on macOS arm64. Fresh compilation on this host is not an independent Linux replication of the new study.

[Build](evidence/build.log) · [Axioms](evidence/proof/axioms.log) · [New signatures](evidence/proof/types.log) · [Negative log](evidence/proof/negative.log) · [Viewer checks](evidence/viewer.log)

## Exact inputs

- [Amendment Closure, df312f0](https://github.com/effacermonexistence/rcc-lean/tree/df312f0bcfc3505a08ea4186c29f05454a40c0f1/research/rcc-amendment-closure): 34 modules, 302 statements. [Full replay](evidence/upstream/closure.replay) includes 27,993 prior rows and 64 expected rejections.
- [Cross Meaning, 9cbf4d8](https://github.com/effacermonexistence/rcc-lean/tree/9cbf4d89a7e5fe55ee856c6727cc332999ef69fe/research/rcc-cross-meaning): six imported Meaning dependencies contribute 26 indexed statements; Bridge contributes nine. [Standalone Meaning replay](evidence/upstream/meaning.replay) checks nine modules including Progress, Attacks and a separate Merge. Its standalone count of 26 additions is a **different set**; do not add the two. Its five failed `trivial` attempts are weak controls and not counted in the 80. Its finite checks recorded 87,381 agreements and the n+3 values for n=2…64. The two source trees each have a Merge file; only the Closure version is in the integrated tree.
- [Effect, 121d117](https://github.com/effacermonexistence/rcc-lean/tree/121d11713973f1ef15080dd73ab992bd3a68f83e/research/rcc-cross-meaning): Effect, Channels and TwinEffect contribute 19 more. [Bridge](evidence/upstream/bridge.replay) · [Effect](evidence/upstream/effect.replay). Incoming stages were run separately on macOS. The Bridge log matched in full. Meaning and Effect matched below the platform/version banner. No claim of rerunning the entire Linux shell wrapper unchanged. The integrated verifier rechecks retained log agreement, rebuilds the relevant declarations and compares their axiom reports. It does not redownload earlier releases or rerun unrelated experiments.
- **This study:** eleven modules, 94 additions. 302 + 26 + 9 + 19 + 94 = 450. Counts are for this dependency closure alone. An addition is a declaration new to this package, not a novelty judgment.

To compare original bytes, download the [pinned outer ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/121d11713973f1ef15080dd73ab992bd3a68f83e/research/rcc-cross-meaning/RCC-Effect.zip) outside the extraction, then run `python3 -B check-origin.py /path/to/RCC-Effect.zip`. [Hashes](basis.json) · [Receipt](evidence/origin.log). The historical [EFFECT-SHA256SUMS](evidence/upstream/EFFECT-SHA256SUMS) is for the original Effect ZIP contents, not this package. Older archive snapshots nested inside Cross Meaning are preserved in the upstream archive, not counted as new audits.

## Finite tests

[Grid.lean](Grid.lean) emits headerless decimal CSVs. [explore.py](explore.py) constructs independent reference results, not by reusing the tested threshold or step implementation. All rows must compare equal.

|Table|Rows|Fields|
|---|---:|---|
|[channels](evidence/proof/channels.csv)|576|n, a, b, H, public works, hidden works. n=0…8, a,b,H=0…3. Compare 1,152 decisions to explicit panel-set intersections.|
|[tags](evidence/proof/tags.csv)|256|code, tag at positions 0,1,2,3, works. Four symbols, base-4 least-significant digit first; empty loss borrows position 0. Exactly 24 work.|
|[sessions](evidence/proof/sessions.csv)|7,776|code, effects A/B, spent A/B, retired A/B. Five base-6 digits, earliest first: offer A, offer B, intact restore, retire A, retire B, repeat A from another worker. The reference counts first offers before retirement.|

[Summary](evidence/proof/summary.json) · [Two-step illustration](evidence/proof/counterexample.json) · [Colorings](evidence/proof/palette.json). The latter uses backtracking over maximal losses, breaking label permutation symmetry. It checks the assigned coloring on all smaller loss subsets as well. A null minimum denotes a self-conflict, not missing data. Only the general collision criterion and the stated H=1 alphabet result are Lean proofs of the corresponding price claims. The finite records are not probability estimates.

[SQLite](evidence/proof/transaction.json): for each of three storage modes and four connection-close cuts, reopen the local database, count committed outputs and markers in that order, retry serially three times with the same key, and count again. Cuts 0…3 are before writes, after the first operation (already committed in split mode), after the second write before final commit, and after commit without relying on an acknowledgement. An outstanding transaction rolls back on close. The output is a row, not a physical actuator. This is not sudden process death, power removal, network partition, consensus testing or a proof about SQLite durability. The mechanism is deliberately exposed rather than inferred from a timeout.

## Reduction and remaining questions

- `Repair.criterion` factors a required decision through observational equivalence; `ReplayMemory.minimum` is a distinguishability/pigeonhole argument. `Tagged` reduces to overlap of error sets and loss-pattern graph coloring. There is no claim to have invented these methods.
- For a fixed reading, interpret D as the set of events with L ⊆ D and abstract a set of successor debts by union. This produces `Envelope.lift` directly, the best one-step sound transformer in this order. Compare the [Cousots' abstract interpretation framework](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL77.shtml). The distinct RCC application here is showing strictness and the exact-input tradeoff on authorized reachable transitions. The stronger requirement is robustness for **any** compatible upper bound; restricting the abstraction to a particular reachable summary may change the optimum.
- A belief sufficient to conservatively read outstanding debts does not imply a winning policy in an arbitrary game. Compare [Chatterjee and Doyen, abstract](https://arxiv.org/abs/1107.2141) on different stochastic reachability objectives. Self-review by a model is not the proof method here; see also [Huang et al., abstract](https://arxiv.org/abs/2310.01798) on intrinsic self-correction. Recompilation, explicit rejected statements and separate finite checks test different properties.
- Stable request IDs, durable completion records, retry rendezvous, migration and safe reclamation have direct prior art: [Lee et al., RIFL, §§3–5](https://web.stanford.edu/~ouster/cgi-bin/papers/rifl.pdf). Our single-sink model is weaker than a full distributed implementation: no return-value consistency, concurrent algorithm, consensus or lease protocol is proved. The specific integration with the earlier shutdown bound and the explicit reachability witnesses are the results to review, not a claim of priority.

Try to defeat the proofs by constructing an *admissible* prefix losing a debt under the new update, two distinct final counts for one key under the allowed handoffs, or a shared report at the strict survivor threshold. In contrast, a second independently writable sink, retagging a replay as a new ticket, a cut that can be undone, a common-mode failure beyond the budget, or unobserved external effects invalidate deployment premises. A client without an eligible delivery tests liveness, not at-most-once safety. Efficient belief compression and a physical refinement preserving atomicity are open here.
