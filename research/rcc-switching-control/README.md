# RCC · Switching supervision under delayed approval

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Independent offline research supplement

**The same approvals in a different order can require a different decision.** With one persistent exception per regime and one additional fault per epoch, AB → CD → AB cannot be explained by faults alone if at most one change is allowed. AB → AB → CD can. Allow a fresh fault regime on every epoch and both histories become explainable.

[Original 44-file ZIP](archives/RCC-Switching-Control.zip?raw=true) · [Checksum](archives/RCC-Switching-Control.zip.sha256) · [한국어](packages/RCC-Switching-Control/REPORT.ko.md) · [English & assumptions](packages/RCC-Switching-Control/README.md) · [Predecessor](../rcc-field-check/README.md)

## Three results

1. [Hidden change points](packages/RCC-Switching-Control/proof/HiddenChanges.lean): the maximal rule on these observations rejects exactly the histories compatible with a stopped system. With a possible reset every epoch the guard reduces to one sufficiently strong row.
2. [Service frontier](packages/RCC-Switching-Control/proof/Integrated.lean): for n identities and w rows spanning at most k regimes, an obligation to process every record with n−r distinct names while excluding every stopped explanation is feasible iff k·b+w·f < n−r. This is a property of the specified transcript model, not a consensus threshold.
3. [Delay](packages/RCC-Switching-Control/proof/Switching.lean): a protected issue-time check and a bounded effect tail give a sharp last-output bound under stated assumptions. Changing the clock to time of receipt or losing the authoritative stop can break it. [Seven simulated schedules](packages/RCC-Switching-Control/evidence/proof/schedules.json).

## Check the result

Extract the ZIP and open `Sandbox.html` in a browser. Or from the extracted folder, using Lean 4.19.0 and CPython 3.12:

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
~~~

[Replay log](recorded/RCC-Switching-Control.replay.txt) · [Simulation counts](packages/RCC-Switching-Control/evidence/proof/summary.json) · [Proof index](packages/RCC-Switching-Control/INDEX.md) · [Inventory](PUBLICATION.sha256) · [Catalog](CATALOG.json) · [Notices](packages/RCC-Switching-Control/notices/REUSE.md)

108 statements within this proof closure (39 inherited and 69 additions), 20 expected rejections, 12,026 table rows compared with a separate Python implementation. No empirical capability gain, mathematical priority or physical safety certificate is claimed.
