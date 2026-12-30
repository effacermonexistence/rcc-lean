# When does a change in observation preserve control?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
RCC research supplement · Action-dependent observation and interruption-safe growth

[한국어 연구 보고서](RCC-Action-Dependent-Control-20261230/REPORT.ko.md) · [Lean index](RCC-Action-Dependent-Control-20261230/INDEX.md) · [Verification summary](RCC-Action-Dependent-Control-20261230/verification/SUMMARY.json) · [Original ZIP](RCC-Action-Dependent-Control-20261230.zip) · [SHA-256](RCC-Action-Dependent-Control-20261230.zip.sha256)

Suppose a new interface combines two reports. A controller that could stop each case separately might have no action that works for both. Can we tell whether the **existence of a safe policy** transfers before committing to a particular downstream machine?

[JointUniversal.universal and oneTest](RCC-Action-Dependent-Control-20261230/proof/Universal.lean) give a necessary and sufficient condition for that transfer in the stated model, and a separating machine when the condition fails. A failed comparison means that **some** admissible continuation breaks the guarantee, not that the actual implementation is unsafe. Physical transitions do not read the remaining time or harm accounts. The result concerns the existence of policies, not reuse of the same policy.

### Three checks for reviewers

| Question | Result in the stated model |
|---|---|
| Can a shared intervention always go first? | [Switch](RCC-Action-Dependent-Control-20261230/proof/Switch.lean): the fixed-tree exchange survives, but a choice that delays future evidence can incur an arbitrarily large additive penalty. |
| Are signal quality and timing enough? | [Alignment](RCC-Action-Dependent-Control-20261230/proof/Alignment.lean): changing the alignment between the first action and the reports changes an optimal clearance deadline from four ticks to five, with matching report sizes and pairwise confusability. |
| Is a lower exact rate always safe if a higher one is safe? | [RateJoint](RCC-Action-Dependent-Control-20261230/proof/RateJoint.lean): one constant-pace model admits exactly {0,1,2,3,5}. [Slope](RCC-Action-Dependent-Control-20261230/proof/Slope.lean) gives a sharp increment bound for a specific family. This is not a universal speed limit or a comparison of minimum guaranteed rates. |

### Reproduce

The frozen snapshot contains 398 inherited and 79 additional named theorems and lemmas across 65 modules. It records a local arm64 macOS Lean 4.19.0 build and 35 negative controls. The original documents retain their status at capture. The Python example is a finite diagnostic, not a verified implementation of the theorem.

From this directory with native Lean 4.19.0 and Python 3.12:

```sh
shasum -a 256 -c RCC-Action-Dependent-Control-20261230.zip.sha256
cd RCC-Action-Dependent-Control-20261230
shasum -a 256 -c SHA256SUMS.txt
python3 -B transfer.py < examples.json
d=$(mktemp -d)
python3 -B verify.py "$d/check"
cmp "$d/check/INDEX.json" verification/INDEX.json
```

[Reproduction details](RCC-Action-Dependent-Control-20261230/README.md) · [Prior work and handwritten reductions](RCC-Action-Dependent-Control-20261230/prior/PRIOR.ko.md) · [Resource model](RCC-Action-Dependent-Control-20261230/rate/RATE.ko.md)

The independent archive comparisons are documented separately; the original multi-project archive is not required for the Lean build. No claim of historical priority or physical deployment certification is made.
