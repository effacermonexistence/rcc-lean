# RCC research handoff · Distributed observation, verifier trust and self-modification

Ben Bae · Lua (AI collaborator) · Omar AGI

Independent working material for comparison with the RCC development line. Start with **Team**. The three packages are standalone. No change to the release proofs or release numbering is proposed here.

| Package | Results and limits | Files |
| --- | --- | --- |
| Team | Local implementability, invariance, nonblocking and well-founded descent between gains. The stronger growth result assumes a monotone natural-number score. | [Korean report](Team/RCC-Team.ko.md) · [exactLaw](Team/Team.lean) · [growthLaw](Team/Growth.lean) · [ZIP](archives/RCC-Team-Lean.zip) |
| Succession | Safety after controller replacement with uncontrollable transitions. Refusing all proposals is allowed in the safety-only theorem. | [Korean report](Succession/RCC-Succession.ko.md) · [Lean](Succession/Succession.lean) · [ZIP](archives/RCC-Succession-Lean.zip) |
| Untrusted | Confusable reports under coordinated corruption, trusted audits, and an adversarial stall condition. Includes the Causal dependency. | [Korean report](Untrusted/RCC-Untrusted-Review.ko.md) · [Lean](Untrusted/Gate.lean) · [ZIP](archives/RCC-Untrusted-Lean.zip) |

## Reproduce

Use Linux, Lean 4.19.0 and Python 3. From this directory run the following in a disposable checkout.

```bash
set -eu
sha256sum -c ARCHIVES.sha256
for d in Team Succession Untrusted; do
  (cd "$d" && sha256sum -c SHA256SUMS && bash run.sh > replay.log && diff -u verification.log replay.log)
done
```

## Questions for independent review

1. Check both implications of Team.Game.exactLaw and Team.Game.growthLaw. Confirm observation histories, initial states, admissible transitions and adversarial control match the intended system.
2. Check the distinct information assumptions behind Review.fixed and Team.Coalition.rotatingOne. A single informative witness per round differs from three witnesses who see the relevant fact.
3. Test whether the three models compose. A joint end-to-end theorem is not included. Identify any trusted enforcement, scheduler, or observation assumptions required for composition.
4. Distinguish strategy existence from computable synthesis, internal certification, and measurable real-world AI improvement. No priority or empirical claim is made.
