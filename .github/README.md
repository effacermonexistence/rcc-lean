# RCC · How many tests prove an update preserves control?

Ben Bae · Lua (AI collaborator) · Omar AGI

**[Read the worked example](../research/control-integration/README.md) · [한국어 연구 보고서](../research/control-integration/REPORT.ko.md) · [Download the research ZIP](../research/RCC-Control-Integration.zip?raw=true) · [SHA-256](../research/RCC-Control-Integration.zip.sha256)**

The cheapest design still works. A human can no longer stop the system in one situation the previous design covered. **How could we have caught this without testing every possible downstream machine?**

For a specified class of control systems, one deterministic test per undominated price–capability class is enough. We prove a matching lower bound even when other positive nonadaptive tests are allowed. The tests return a single feasibility bit, and the class of possible replacements matters.

[Exact test theorem](../research/control-integration/proof/OptimalSuite7.lean#L73-L78) · [Mathematical argument](../research/control-integration/PROOFS.md) · [Use the design software](../research/control-integration/SOFTWARE.md)

## Independent review of Control 0.7

- The 30 original theorems and the 1,694 catalogue and 640 seeded checks reproduced.
- A separate counterexample returned cost 3 instead of 2 when there were no protected paths. The extension corrects the search, leaving 0.7 untouched.
- Losing a recovery route does not by itself prove that a priority stop command is lost.

[Verification summary](../research/control-integration/evidence/lean/SUMMARY.json) · [Per-claim audit](../research/control-integration/CLAIMS.ko.md) · [Source history](../research/control-integration/LINEAGE.ko.md) · [Original 0.7](../research/RCC-0.7-HANDOFF.md) · [Earlier releases](../README.md)

This is an independent mathematical and software study, not a numbered release or a physical deployment certificate.
