# Nine theory revisions · Why eight observations can still be too few

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어로 읽기](packages/RCC-Nine-Repairs/REPORT.ko.md) · [Nine proposed English amendments](packages/RCC-Nine-Repairs/REVISIONS.en.md) · [Mathematical paper](packages/RCC-Nine-Repairs/README.md) · [Download ZIP](archives/RCC-Nine-Repairs.zip?raw=true)

**최대 주기 5의 깨끗한 신호라면 8칸이면 충분하다. 상수 신호에 오기록 한 번을 허용하면 3칸이면 충분하다. 그런데 어느 조건인지 모르면 정확히 10칸이 필요하다.** 이 차이는 더 좋은 추정기로 없어지지 않는다. 아홉 칸까지 같은 기록을 만드는 서로 다른 원신호가 실제로 있기 때문이다.

## Try the counterexample

The tape **000010000** is either a clean repetition of 00001 or a constant zero with one mistaken observation. The tenth value separates these two histories. More strongly, [ten is necessary and sufficient](packages/RCC-Nine-Repairs/proof/Action.lean#L57) for one decoder to restore the future profile for *all* admitted records in the stated machine. The target is the signal, not the name of the recording regime.

With arbitrary hidden regimes, each specifying an upper period bound, substitutions and marked erasures, the [exact test](packages/RCC-Nine-Repairs/proof/Regime.lean#L91) checks every ordered pair. The extra observation cost relative to the known-regime worst case has [no universal constant factor](packages/RCC-Nine-Repairs/proof/Reconstruction.lean#L8). This concerns periodic binary signatures, not the measurement of consciousness.

## Reading paths

| Text | Checked question |
|---|---|
| RCC | [When is eventual correctness possible?](packages/RCC-Nine-Repairs/proof/HorizonR.lean#L13) |
| DLCA-U | [What can a linear comparison certify locally?](packages/RCC-Nine-Repairs/proof/WindowD.lean#L27) |
| UCEQ | [Can three carrier samples isolate the exponential sign?](packages/RCC-Nine-Repairs/proof/Carrier.lean#L57) |
| UCT | [When does every phase path escape?](packages/RCC-Nine-Repairs/proof/Modulated.lean#L56) |
| OUFT | [Can local frames agree around a loop?](packages/RCC-Nine-Repairs/proof/Frames.lean#L18) |
| TDR | [When is renewal unavoidable?](packages/RCC-Nine-Repairs/proof/Renewal.lean#L60) |
| ISEI | [When does a rhythm restore behavior?](packages/RCC-Nine-Repairs/proof/Reconstruction.lean#L65) |
| TALEK | [What makes a growing ensemble fade?](packages/RCC-Nine-Repairs/proof/Cohort.lean#L54) |
| Collapse Cosmology | [What changes with the time resolution?](packages/RCC-Nine-Repairs/proof/Resolution.lean#L59) |

## Reproduce

Verify the [archive checksum](archives/RCC-Nine-Repairs.zip.sha256) and extract into a fresh directory. Open **Lab.html** locally or run `LEAN_NUM_THREADS=2 python3 -Bu verify.py` inside RCC-Nine-Repairs with Lean 4.19.0 and Python 3.12.

208 theorems and lemmas (124 additions, 84 retained) · 21 expected rejections · 10,468 Lean/Python comparisons. [Proof index](packages/RCC-Nine-Repairs/INDEX.md) · [Two-OS replay](recorded/RCC-Nine-Repairs.replay.txt) · [Linux console](recorded/RCC-Nine-Repairs.linux.log) · [Guide](packages/RCC-Nine-Repairs/VERIFY.md) · [Catalog](CATALOG.json) · [Hashes](PUBLICATION.sha256)

These amendments are separate from the original website texts. The underlying periodic distance theorem has prior art. [Scope, reductions and unverified claims](packages/RCC-Nine-Repairs/SCOPE.md).
