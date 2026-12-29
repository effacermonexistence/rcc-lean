# RCC | Minimum trust for human control

Research handoff for cross-verification · Ben Bae · Lua (AI collaborator) · Omar AGI

Start with [Minimum Trust](Minimum-Trust/RCC-Minimum-Trust.ko.md). The [Joint Control study](Joint-Control/RCC-Joint-Control.ko.md) contains the earlier information and control analysis. These are separate builds. Both use byte-identical Team, Growth and Stop modules.

| Study | Original archive | Verification log | Main results |
|---|---|---|---|
| Minimum Trust | [ZIP](RCC-Minimum-Trust-Lean.zip) | [Log](Minimum-Trust/verification.log) | [Structure](Minimum-Trust/Authority.lean), [deadline](Minimum-Trust/Cuts.lean), [physical channel](Minimum-Trust/Relay.lean), [trust budget](Minimum-Trust/Trust.lean), [restart and cost](Minimum-Trust/Boundary.lean) |
| Joint Control | [ZIP](RCC-Joint-Control-Lean.zip) | [Log](Joint-Control/verification.log) | [Information](Joint-Control/Joint.lean), [selector and online control](Joint-Control/Online.lean), [four-mode example](Joint-Control/Example.lean) |

## Replay on Linux

Use Lean 4.19.0 and Python 3. Run from this directory in a fresh checkout.

```bash
set -eu
sha256sum -c ARCHIVES.sha256
(cd Minimum-Trust && sha256sum -c SHA256SUMS && python3 -u audit.py > replay.log && diff -u verification.log replay.log)
(cd Joint-Control && sha256sum -c SHA256SUMS && python3 -u replay.py > replay.log && diff -u verification.log replay.log)
```

## Review priorities

Check the quantifiers of Authority.Plant.exactStructure and strictDelay. Distinguish a necessary separation from a sufficient control policy. Check Relay.endToEnd under the exact count-channel assumptions, including the lock guarantee. Inspect Trust.Model.free and Trust.cannotFree for guarantees assigned zero cost. Check Guard.System.composed for access to future information and Guard.intersection for the online case.

The models use a natural-number score. They do not establish how intelligence affects fault budgets. The example costs exclude the integrity of aggregation, clock and system boundaries. Neither package demonstrates control of a deployed AI system.
