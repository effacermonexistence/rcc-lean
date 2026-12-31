# RCC · The last cancellable step

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Controlled Apple Silicon experiment and Lean supplement

[Download the 32-file kit](archives/RCC-Field-Check.zip?raw=true) · [SHA-256](archives/RCC-Field-Check.zip.sha256) · [한국어 보고서](packages/RCC-Field-Check/REPORT.ko.md) · [English report & replay](packages/RCC-Field-Check/README.md) · [Prior physical model](../rcc-physical-decay/README.md)

Two commands were already pending when a local stop arrived. Could their effects still be withheld? We compared direct, staged and capped writes in the same 64 KiB synthetic mapped file. The release order was intentionally controlled. This is a real GPU bench, **not electrical certification**.

| Stop point | Controlled trials | New blocks via staging after stop |
|---|---:|---:|
| Before the final copy was committed | 16 | 0 |
| After the final copy was committed | 8 | 16 |

Another 16 trials exercised normal service. The direct path wrote 24 blocks in the early-stop trials. The capped branch still wrote one block per late-stop trial. This experiment separates acknowledging a request from acknowledging the completion of outstanding effects. See [recorded outcomes](packages/RCC-Field-Check/evidence/proof/checks.json), [model and counterexamples](packages/RCC-Field-Check/proof/Sink.lean) and [remaining field requirements](packages/RCC-Field-Check/FIELD.md).

## Reproduce

After extracting the ZIP, run the following from its top-level RCC-Field-Check directory. Choose a new local receipt directory for a fresh run.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
# Recorded data + proof subset; Lean 4.19.0 and CPython 3.12
python3 -Bu verify.py
# Optional fresh non-root Apple Silicon experiment; xcrun clang, Metal, Python
python3 -Bu verify.py --fresh ../RCC-My-Independent-Run
~~~

[Publication replay](recorded/RCC-Field-Check.replay.txt) · [File inventory](PUBLICATION.sha256) · [Catalog](CATALOG.json) · [Notices](packages/RCC-Field-Check/notices/REUSE.md)

The proof subset is 30 earlier + 9 new statements. No claimed measurement of a remote shutdown, an independent power path, a capacitor or a production AI service. No change to releases.
