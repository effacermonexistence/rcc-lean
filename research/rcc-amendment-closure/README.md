# RCC · Who approves the next approval rule?

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Offline research supplement

A change can produce no output now, preserve the ledger and still make the next command unsafe. The proof separates the reviewers that can detect a bad edit from the reviewers that can remember and exclude a rival activation. The model rotates the entire logical roster across successive decisions **without allowing the incoming threshold to decide its own installation**.

[Download the 68-file ZIP](archives/RCC-Amendment-Closure.zip?raw=true) · [Checksum](archives/RCC-Amendment-Closure.zip.sha256) · [한국어 보고서](packages/RCC-Amendment-Closure/REPORT.ko.md) · [Paper & assumptions](packages/RCC-Amendment-Closure/README.md) · [Predecessor](../rcc-executor-succession/README.md)

## Inspect the claims

- [Receipt-only feasibility](packages/RCC-Amendment-Closure/proof/WitnessCut.lean) and [cardinality conditions](packages/RCC-Amendment-Closure/proof/Charters.lean): both a validation witness and a retained non-equivocation witness are needed under the stated saturated fault model.
- [Inductive handoff](packages/RCC-Amendment-Closure/proof/OldAuthority.lean): derive successor qualification and connect it to the earlier executor deadline. [Four-role construction](packages/RCC-Amendment-Closure/proof/Carousel.lean) · [Rotation and normal service](packages/RCC-Amendment-Closure/proof/Rotation.lean).
- [Failure paths](packages/RCC-Amendment-Closure/evidence/proof/witnesses.json): checking only the current edit or letting the incoming threshold decide can make weaker rules reachable.
- [Memory retention](packages/RCC-Amendment-Closure/proof/Retention.lean) and [reduction to existing quorum conditions](packages/RCC-Amendment-Closure/proof/PriorQuorums.lean). No priority claim.

## Check it yourself

Extract the ZIP, open `Sandbox.html` locally, or run these commands in the extracted directory with Lean 4.19.0 and CPython 3.12:

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
~~~

[Replay log](recorded/RCC-Amendment-Closure.replay.txt) · [Proof index](packages/RCC-Amendment-Closure/INDEX.md) · [Experiment tables](packages/RCC-Amendment-Closure/DATA.md) · [Catalog](CATALOG.json) · [Inventory](PUBLICATION.sha256) · [Notices](packages/RCC-Amendment-Closure/notices/REUSE.md)

302 named statements (206 retained + 96 additions), 64 expected negative controls and 27,993 compared rows. The proof assumes authentic predecessor mediation, correct binding and a specified fault environment. It is not a claim of hardware certification or protection against unrestricted changes to the physical authority path.
