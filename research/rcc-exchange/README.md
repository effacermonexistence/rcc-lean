# RCC Exchange and control across upgrades

Ben Bae · Lua (AI collaborator) · Omar AGI

[Original archive](RCC-Exchange.zip) · [한국어 원본](RCC-Exchange.ko.md) · [Lean extension](extension/Continuity.lean) · [Offline designer](extension/design.py) · [Reproduction log](extension/verification.log)

Original ZIP SHA-256 `f2d11091747bb2437608cfcb967d15ac197e8a94bbdcb6239faaa1e39ef4d0fc`. The source folder is the unchanged unpacked archive. The new extension is separate.

## 업데이트를 허용해도 되는 조건

현재 정보 상태에서 사람이 정지를 요청하면 정해진 두 예산과 기한 안에 안전하게 정지할 수 있어야 한다. 계속 진행을 선택하면, 진전으로 승인한 업데이트 중 가능한 결과가 하나 이상이고 그 결과가 전부 같은 조건을 유지하는 선택지가 있어야 한다. 진전 인정 기준과 허용되는 모든 결과는 설계자가 입력한다. 사람이 정지를 요청한 분기에서는 추가 업데이트를 요구하지 않는다.

For public information state s, let Stop(s) be the Exchange guarantee over its compatible hidden states. Define

    F(W) = {s | Stop(s) and some approved update a has
                nonempty successors Next(s,a) contained in W}.

Continuity.exact equates existence of a history-dependent controller on reachable histories with membership in some W contained in F(W). The union of all such sets is the largest winning region. Necessity uses the reachable set. Sufficiency selects one action per state and proves closure by induction. Continuity.bridge instantiates Stop with the bounded physical game of Hybrid.exact. Continuity.upper and stable justify iterating from Stop until stable, which terminates on finite graphs by descending set inclusion. Continuity.late produces a different delayed failure for each finite inspection depth. For an unbounded state space, a finite convergence time is not assumed.

## Reproduce on Linux

Use Lean 4.19.0, Python 3.12 and standard shell tools in this directory.

```sh
sha256sum -c MANIFEST.sha256
bash source/verify.sh
bash extension/test.sh
python3 extension/design.py extension/example.json
```

The original 19 Lean declarations and 6 new declarations include helper lemmas. The Python solver is independently tested, not certified by Lean. In the first development test an iteration checked dictionary keys instead of action values. The corrected solver agreed with exhaustive enumeration of closed subsets on 5,120 graph and stop-set inputs (two states with two actions or three states with one action). These cases test the graph algorithm, not real agents.

## Example and limits

Each state has one working route among N, arbitrary exact binary subset queries, harmless failed attempts and persistent shutdown. Read and act each take one step. For fixed reserved caps m,n and deadline T the solver tests whether some r ≤ m satisfies r + ceil(N/2^r) ≤ T with ceil(N/2^r) ≤ n. It minimizes read*m + act*n over caps reusable at each intervention. State identifiers must represent available information, not hidden versions. The policy is valid only on the retained states. The first removed group fails the local stop check and later groups lose all viable updates.

예시에서는 5단계 안에 정지해야 한다. 현재 4개 경로와 다음 시험 버전의 4개 경로는 각각 감당할 수 있다. 그 뒤 강제되는 32경로 버전에는 최소 6단계가 필요하다. 따라서 fast를 제외하고 guarded를 선택한다. 최적 예약은 관측 3회와 집행 2회로 비용 13이다. guarded를 없애면 불가능하고 기한을 6으로 늘리면 비용 16으로 fast가 가능하다. 비용과 기한은 합성 예시다.

The policy assumes effective control over update selection, trustworthy stop requests at decision points, sound transition coverage and protected budgets. Include intermediate versions as states if intervention can occur mid-update. The model does not establish physical completeness, human autonomy, sustained intelligence gains, or a lifetime harm bound. Cycles allow unbounded update counts with no guarantee of increasing capability. No live service is controlled.
