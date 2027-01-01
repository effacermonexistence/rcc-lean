# Reproduction and verification boundaries

[한국어 보고서](REPORT.ko.md) · [English paper](README.md) · [Theorems](INDEX.md) · [Source coverage](SOURCES.md)

## 1 · Clean replay

Check the archive against its published SHA-256 and extract into an empty directory. Use **Lean 4.19.0** with its standard library and **Python 3.12**. From inside RCC-Theory-Atlas, leave all other files outside the study directory:

```sh
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -B verify.py
```

The first build used macOS arm64, CPython 3.12.16 and the pinned Lean release. This archive needs no model calls, network, Mathlib, system reset, or physical hardware for replay. A new extraction on the same machine is a repeatability check, not an independent cross-platform run. [verify.py](verify.py) checks the file inventory before and after, builds in a temporary directory, and requires byte equality of all regenerated proof evidence and of the rendered HTML. Do **not** use `--record` on the distributed archive: that is an authoring operation, not verification. A harmless compiler log formatting change can still fail the strict byte comparison; examine it rather than modifying the frozen evidence.

Optional parent verification: download the [pinned earlier ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a/research/rcc-control-synthesis/archives/RCC-Control-Synthesis.zip) outside the study, then run `python3 -B check-origin.py /path/to/RCC-Control-Synthesis.zip`. See [pin set](basis.json) · [origin log](evidence/origin.log). The earlier archive is not repacked inside this one. The [historical notice](notices/REUSE.md) and citation in notices are retained for attribution of previous work; the current paper is the Theory Atlas, not v1.8.0.

Optional browser test: open [Sandbox.html](Sandbox.html) from the extracted directory. With Node, Playwright and Chromium available run `CHROME=/path/to/chromium node check-viewer.cjs`. Recorded [browser checks](evidence/viewer.log) run offline at two widths. Display values are floating-point approximations; numeric checks use integers. The 48-step charts illustrate particular schedules, not the all-prefix proof.

## 2 · Evidence

| Unit | Original control synthesis | Added here | Integrated |
|---|---:|---:|---:|
| Proof modules | 98 | 13 | 111 |
| Named theorems and lemmas | 755 | 193 | 948 |
| Explicit indexed declarations, including those proofs | 1,446 | 341 | 1,787 |
| Expected false controls | 168 | 58 | 226 |

- [Build](evidence/build.log), [formal totals](evidence/proof/formal.json), [index](evidence/proof/index.json), [new signatures](evidence/proof/types.log), [dependencies](evidence/proof/axioms.log). All inherited module bytes and the inherited declaration records, ignoring new/retained classification, must match the parent. The source inventory tracks explicitly named declarations in this corpus, not implicit compiler auxiliaries. The two top-level Lean harnesses are not included in module or proof counts.
- Modular compilation uses warnings as errors. The checker combines sources in dependency order under Std, removing per-module imports and redundant inherited axiom printouts, and repeats the audit with `--trust=0`. Axiom reports must agree. Of the 948 proof statements, 142 (49 added) reported no axioms. The others used subsets of propext, Classical.choice and Quot.sound. No extra assumptions were introduced as custom axioms. Hypotheses **inside statements** still matter. The script also screens proof bodies for placeholders and unsafe shortcuts.
- [Reject.lean](Reject.lean) must **fail**, with a kernel decision proving the proposition false at each specified line, and no other compiler errors. [Rejection transcript](evidence/proof/negative.log). Lines 3–18: switching, parameter ambiguity and observer checks; 19–24: motion; 25–29: fitting; 30–36: two layers, identity and phase; 37–44: projection; 45–52: joint records, purpose and density; 53–60: geometry. Lines 61–228 preserve all previous examples. These tests do not prove the fidelity of the definitions.
- [Grid.lean](Grid.lean) emits keyed integer rows, [explore.py](explore.py) checks the keys, lengths and values with a separate implementation. Some checks use direct enumeration, some reevaluate the same mathematical expressions. They test agreement, not independent evidence for scientific premises. [Summary](evidence/proof/summary.json).

## 3 · Finite domains and CSV schema

No header. In each file the columns after the input keys are the results. The three motion series and the two alternative parameter records are **not** one experiment on human subjects.

| File / rows | Input keys and outputs |
|---|---|
| [matrix](evidence/proof/matrix.csv) 4,410 | m=2…6, 0≤a,d<m, u,v=0…6; witness x,y and updated numerator pair. Direct weight search bounded by m+6 includes the explicit witness. 2,315 strict, 212 critical, 1,883 above threshold. |
| [switch](evidence/proof/switch.csv) 4,096 | Every length-12 word, low bit first (1=A), initial (2,3); x,y and squared length of numerator. 1,898 end above initial norm; 82 obey the 3-tick minimum on completed blocks. Those counts are not probabilities. |
| [paths](evidence/proof/paths.csv) 294 | Alternating runs h=1…6, t=0…48; x,y and common denominator. Initial (2,3); the distinct lower-bound witness for h=2 starts at (7,12). |
| [views](evidence/proof/views.csv) 1,024 | Four masks on two visible bits; all 256 Boolean tasks on three bits; decodability by fiber agreement vs enumeration of decoders. Task counts 2,4,4,16. |
| [purpose](evidence/proof/purpose.csv) 64 | All triples of unary Boolean functions F,G,H; outputs of F∘H∘G at 0 and 1. In 36 cases the composite agrees with F. |
| [identity](evidence/proof/identity.csv) 243 | Five ternary digits as one base-3 index; scalar sum. Only 11 distinct sums. |
| [motion](evidence/proof/motion.csv) 17 | t=2…18; raw base 1 and 2 oscillations, alternating positive-rate example, two equal sign-ambiguous records. |
| [phase](evidence/proof/phase.csv) 1,344 | E=1…7, d=1…6, b=0…7, phase index 0…3; d times the modulated output. |
| [fit](evidence/proof/fit.csv) 1,440 | A=1…5, frequency index 1…9, damping base 2…5, n=0…7; signed numerator and denominator. |
| [ensemble](evidence/proof/ensemble.csv) 7 | n=0…6; count, synchronized numerator, second count, cancelling numerator, denominator. |
| [density](evidence/proof/density.csv) 1,024 | Five base-4 digits as one index; sum N, square sum Q, spread 5Q−N². |

Total **13,963** comparisons; zero recorded discrepancies. Varying the formal assumptions can change the answer even with perfect computational agreement.

## 4 · How to challenge the result

- A legal residence-3 prefix whose squared norm exceeds twice its nonzero initial squared norm would defeat the explicit upper bound. An unbounded family would be needed to disprove the existence of *any* bound. A single transient amplification at k=2 would not prove the converse; the repeated word supplies it.
- An identifiability objection must specify whether α is measured or fixed, whether both proposed laws are permitted and what is actually in the record. Excluding one law is a restriction, not a decoder for the original pair.
- An empirical countertest must fix signal, population, clock, noise model, allowed dynamics, initial states, reader access, and desired action independently of the observed trace. In particular, passing STOP in this example is not evidence of an independent physical shutoff.
- Distinguish disagreement about a site's model from a false implication within the formalization. Use the [page map](SOURCES.md) to locate the original and [index](INDEX.md) to locate the checked statement.
