# RCC · independent review handoff

**Ben Bae · Lua (AI collaborator) · Omar AGI**

Open the latest package first. The older collection is context, not a second batch to add to the total. Each original ZIP retains its own bytes. No product credentials or unpublished system policies are required.

## Offline on Linux or macOS

Verify the outer ZIP's published SHA-256, then extract it into a new empty directory. From the directory containing this file's parent folder review/:

```sh
python3 -B review/verify_bundle.py
unzip -q RCC-Five-Rate-Frontier.zip
python3 -B review/contrast.py
cd RCC-Five-Rate-Frontier
lean --version
python3 -B verify.py
```

The last command needs Lean 4.19.0 on PATH, Python 3.12 and no provider API. Read REPORT.ko.md, MATHEMATICS.md, ORIGINALITY.md and HANDOFF.md. For proof details use INDEX.md and logs/lean/INDEX.json. The full verification package includes estimates, assumptions, counterexamples and controls, not just the paper.

## Optional: replay the two source archives exactly

Use a separate empty working directory and absolute paths to the extracted files. The upstream shell driver assumes GNU realpath (-m), a python command pointing to Python 3.12 and Lean 4.19.0. The destination 'moving-output' must not exist.

```sh
unzip -q RCC-Control-Integration.zip
mkdir RCC-Moving
unzip -q RCC-Moving.zip -d RCC-Moving
bash RCC-Moving/run.sh "$PWD/RCC-Control-Integration" "$PWD/moving-output"
```

RCC-Local-Audit.zip is preserved separately. Moving carries its Local.lean byte-for-byte. The 22-study RCC-Review-Pack.zip has a separate catalog and replay tools inside it. It includes four of the Five-Rate parents; Control Integration, Local Audit and Moving provide the other three. For the wider collection, use each study's toolchain and assumptions. The historical 18-ZIP session transport is not a public input to the default build.

## Suggested independent challenge

- Can a protocol depending on earlier reads evade the opposite-pair cut? Specify what new observations it uses.
- For the example requiring 4 versus 6 physical slots, keep both per-lane marginal lists fixed and swap only their matching. Compare with a direct policy search.
- Try to refute the 16/30 width distinction at depth three. Do not equate failure-certificate size with query count, physical latency, or sample complexity. Test the same maneuver when short dialogues can be padded with an inert action.
- Compare MovingSuite's static feasibility-bit tests with mutable libraries. Read review/READING.ko.md for the two different pruning rules.
- Identify the weakest deployment assumptions missing from the mathematical contract. Separate an abstract implication from evidence of physical enforcement.
- Report the first counterexample under unchanged assumptions, a reduction with both directions where applicable, or a scope limitation. Do not treat lack of prior-art hits as a novelty proof.
