# Reproduce the five studies

Ben Bae · Lua (AI collaborator) · Omar AGI · 2026-12-31 UTC

The portable handoff contains the exact Transitive Envelope archive. It contains its four predecessors, one inside another. No proof totals should be added across snapshots. Numbered releases are separate. [Earlier public collection, including the prior handoff](https://github.com/effacermonexistence/rcc-lean/tree/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate).

Check the downloaded outer archive's SHA-256 against the pinned digest **before** opening it. Extract to an empty private folder, inspect the code, and run these commands from the folder containing START.md. The destination must not exist. Integrity checks do not execute the embedded programs.

~~~sh
python3 -B verify_archive.py --extract ../recovered
cd ../recovered/packages/RCC-Transitive-Envelope
lean --version
python3 -B verify.py
~~~

Use Lean 4.19.0 with Std and Python 3.12. The default verifiers replay recorded observations. The optional --local-lab flag for Transitive Envelope adds synthetic local file, tool, loopback and receiver-restart exercises on your own machine. See each README for details and optional Mac-specific requirements. No model API key is needed.

Review order:

1. Trip Sandbox: check the bypass and power-loss assumptions.
2. Trip Continuity: challenge arbitrary handoffs and rotating faults.
3. Effect Correspondence: compare approved and observed events without assuming that a matching receipt is physical safety.
4. Two-Host Interlock: challenge coverage of actual traces by the observation alphabet. The supplied runs used **one** Mac, not a Pro field deployment.
5. Transitive Envelope: try to falsify the joint-rights, typed target and receiver expiry claims. Open Sandbox.html locally inside this last folder to explore 86,016 migration rows. Do not mistake the absence of listed capabilities for proof of physical absence.

## 한국어 안내

명령 한 번으로 원본 ZIP 5개와 각 연구 폴더를 복원할 수 있다. 최신 연구는 RCC-Transitive-Envelope/REPORT.ko.md에서 시작한다. 인터랙티브 화면은 Sandbox.html을 로컬 브라우저에서 연다. 기존 공개본은 위 링크를 통해 별도로 검토할 수 있다. 실제 프론티어 모델이나 외부 물리 장비를 인증한 결과가 아니다.

[Reuse](notices/REUSE.md)
