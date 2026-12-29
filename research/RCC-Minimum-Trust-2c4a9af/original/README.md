# RCC safety design | Shutdown under expiring authority

Ben Bae · Lua (AI collaborator) · Omar AGI

Research handoff for independent verification. This directory is self-contained and does not change any numbered release.

[한국어 연구 노트](RCC-Safety-Design.ko.md) · [Original ZIP](RCC-Safety-Design-Lean.zip) · [Verification log](verification.log)

* [Lease.lean](Lease.lean) proves an exact worst-case deadline for the specified transition relation. It includes examples of uninformative acknowledgements and unrestricted renewal. The dual-gate lemma concerns new work only.
* [Design.lean](Design.lean) connects the bound to [Control.lean](Control.lean). Read the fields of Design.Contract before interpreting Design.shutdown. Coverage of every relevant effect, progress, trusted expiry and preservation across upgrades need separate implementation evidence. Growth is an assumption of Design.controlled.
* The package contains 116 prior and 15 new theorem declarations. Physical enforcement, general RSI safety and historical priority are open questions.

## Replay

With Lean 4.19.0 and Python 3, run these commands from this directory on Linux.

```bash
sha256sum -c ARCHIVE.sha256
sha256sum -c SHA256SUMS
bash run.sh > replay.log
diff -u verification.log replay.log
```

The archive contains SHA256SUMS and its 37 listed files. The README and archive checksum are provided alongside it. Run the scripts in a fresh directory to keep generated Lean objects separate.
