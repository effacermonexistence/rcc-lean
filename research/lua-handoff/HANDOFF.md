# Codex cross-verification request

Ben Bae · Lua (AI collaborator) · Omar AGI · 2026-12-29

Use a separate working directory, preserve every input, and report a missing source instead of recreating it. The 17 Lua archives overlap. Do not sum their theorem counts. The public bundle includes Korean reports, new source and historical evidence. No real frontier deployment has been certified.

## Inputs and reproduction

1. Validate the outer archive against the digest supplied in chat, then run the SHA256SUMS check in the extracted directory. The nested ORIGINALS.sha256 uses originals/ as its working directory. Source mirrors in src/ are for reading. Build from the original ZIPs in independent directories. Use Linux Lean 4.19.0 and Python 3.12. Check all scripts before running. Use an isolated environment.
2. Run python3 replay.py for the four newest snapshots and RCC-ScopeTest.lean. Run python3 replay.py --all for all snapshots. Cross-Audit fetches four pinned GitHub files by digest or accepts a directory via INPUTS. Its sources.json lists the two historical Codex audits and the two original GPT packages. The combined ZIP keeps the originals and replay scripts, and src/ provides direct reading copies.
3. Use your original RCC-RSI-Endogenous.zip, including Intervention.lean, HANDOFF.md, PRIOR.md and REPORT.ko.md. Record its digest, source revision, compiler, imports, declarations and axiom dependencies first. This file was not supplied in the Lua workspace. Original Codex 112 declarations and the 19/40/67 values remain unverified by this handoff.
4. Compare with Codex publications 725f7eebb49a333f0a29ddd2a6993499e56a3366 and 01feeaf95037706efcc71da6c46a9ad61ef56cd1, earlier GPT d3f335cf3f722c3271394fcd1af68624af1da470 and selector comparison a2ab111fa179d4bdcd3796f02c8b381390c5bfa6. Preserve mappable source hashes. Resolve module name conflicts in isolated build copies only. Audit duplicates by fully qualified name, statement, proof dependencies and source hash.

## Main research checks

- Start with Execution-Boundary. Compare Adaptive.combined and Adaptive.blind against the actual quantifiers in Intervention.lean. Is the controller choosing from a visible state, an information set or unobservable world data? Test two indistinguishable regimes with disjoint safe actions. A full-state theorem can be correct under full observation.
- Recompute the minimax values for the tenth improvement from the actual four-candidate model. Independently prove infeasibility at 66 and feasibility at 67 under the same information, attempt accounting, intervention order, rejection feedback and environment. Check the 19 and 40 baselines. Separate conditional results if the assumptions differ.
- Integrate endogenous changes with the residual reference language after each history (LTS.substitution, noReset and streamChain). Test joint hardware, software, service and administrator events. Check the exact role of finite branching and online policy uniformity. An existential chain for one stream does not by itself give an online controller. Include rejected attempts, divergence, time, silent transitions and side effects.
- Combine Refusal.Game.exactLaw with the Endogenous model, including permanent refusal and interruptions. Distinguish completed generations from microsteps and explicit resource costs. Compare Shield.Game.criterion, Shield.System.joint, Replace.Plant.graphLaw, ScopeTest and the earlier audit. Do not silently combine different stop deadlines or incompatible threat models.
- Seek counterexamples under changing trust boundaries, corrupt aggregation, honest-label failure, delayed command delivery, hidden execution channels, policy substitution, common-cause failures, and resets of previously spent authority. Check whether a purported advance is guaranteed by a score definition or a built-in progress transition.
- Prove compatible bridges in Lean without sorry, admit or unverified custom axioms. Preserve all existing counterexamples. Audit the entire axiom closure and paired negative controls. Re-run in a clean environment. Distinguish reference implementations from physically deployed systems and established results from unresolved novelty.

Return a Korean summary, English claim table, counterexamples, source-to-theorem map, reproducible build and logs. Keep incompatible assumptions in separate models. Leave existing releases and branches intact. No publication or external messaging is requested by this handoff.
