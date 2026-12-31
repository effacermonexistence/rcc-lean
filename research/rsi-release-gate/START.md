# RCC · From observation limits to an RSI release gate

Ben Bae · Lua (AI collaborator) · Omar AGI | Research supplement, 2026-12-31 UTC

**Question.** When a system can propose its own successor, what has to remain outside both versions' control? The last study connects the answer to an executable **inactive staging** check. It provides no live activation route or physical certification.

## Fastest independent review

1. Verify the digest of the downloaded ZIP against the commit-pinned checksum before opening it. In a fresh directory, unpack the outer handoff. Inspect the verifier before running it.
2. In the folder containing this guide, use Python 3.12 and run:

~~~sh
python3 -B verify_collection.py --materialize ../review-copy
cd ../review-copy/packages/RCC-RSI-Release-Gate
lean --version
python3 -B verify_all.py
~~~

The destination must not already exist. Use Lean 4.19.0 with Std and an isolated Python 3.12 environment with the pinned package in requirements.txt. Put Python 3.12 first on PATH for subprocesses too. The separate application dependency is for checking the signatures and the fresh staging tests, not the Lean proof kernel. The optional alternative command on a compatible Apple silicon lab Mac is **python3 -B verify_all.py --mac-lab**. Never connect a real actuator to these demos.

3. In the latest package read REPORT.ko.md, FRONTIER_REVIEW.md, proof/Burst.lean and proof/Deployment.lean. Compare the old stock-only model with same-tick consumption, and the shared ledger with a per-version reset. Inspect Deployment.PlantCase and Fleet rather than assuming the mathematical conditions hold on a production host. Look for a missed writer, an unmeasured effect, a reset allowance or a stale grant. Challenge the stated scope, not a claim of unconditional safety.
4. Verify the previous nine packages separately with their own README files. If using a repository checkout, they are also browsable under packages/. The archives preserve historical wording and raw receipts. The new replay logs are in receipts/prepublication/. Do not add overlapping theorem counts.
5. The compact handoff stores the latest ZIP **once**: each of the nine earlier originals is nested inside its successor, down to RCC-Autonomy-Frontier. The materializer hashes each before expanding it. The portable handoff also includes unchanged, previously public Clock Handoff and Unified ZIPs under history/. They are separate research strands, not independently revalidated in this publication. For the rest of the earlier public work follow [the pinned history](HISTORY.md). This is not a complete Git mirror or a copy of all release assets.

## 한국어

먼저 외부 ZIP의 해시를 대조한다. 위 명령은 새 디렉터리에 원본 ZIP 10개와 각각의 소스·논문·검증 기록을 풀어 준다. 최신 연구는 RCC-RSI-Release-Gate에서 시작한다. 핵심은 새로운 버전이 기존 승인과 실행 한도를 초기화하지 못하도록 하는 조건과, 정지 이후에 들어온 작업까지 처리할 수 있는 모형의 반례다. 물리 차단기·독립 계측·실제 프론티어 모델의 가동 검증은 별개다. 이 패키지는 가동 권한을 부여하지 않는다.

[Reuse and third-party scope](notices/REUSE.md)
