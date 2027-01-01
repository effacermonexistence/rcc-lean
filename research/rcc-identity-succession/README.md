# RCC × ISEI · Identity under self-modification

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](packages/RCC-Identity-Succession/REPORT.ko.md) · [English paper](packages/RCC-Identity-Succession/README.md) · [Lean proofs](packages/RCC-Identity-Succession/INDEX.md) · [Download ZIP](archives/RCC-Identity-Succession.zip?raw=true)

**변하지 말아야 하는 것과 더 잘해야 하는 것을 같은 기준으로 두면, 둘을 동시에 달성할 수 없다.** 보호할 행동을 고정하고 개선할 능력을 분리하면, 행동의 연속성을 유지하면서 해결 가능한 과제가 매번 하나씩 늘어나는 수학적 예가 있다. 그다음 문제는 여러 구현 중 하나를 안전하게 고르려면 무엇을 관측해야 하는가다.

## Can improvement preserve identity?

A protected behavior is a function from every finite continuation of ordinary inputs to an observed profile. One replacement is safe for that contract if it leaves the function unchanged. This condition is [necessary and sufficient](packages/RCC-Identity-Succession/proof/Continuum.lean#L57) for preserving the protected reading after every finite interleaving of ordinary inputs and replacements, with all starting states admitted.

If the only performance score is a function of that same behavior, [strict gain is impossible](packages/RCC-Identity-Succession/proof/Continuum.lean#L71). When performance is separately measured, a [concrete construction](packages/RCC-Identity-Succession/proof/Continuum.lean#L134) changes internal encoding, preserves a responsive protected bit, and expands a separate task interface. [Indefinite succession](packages/RCC-Identity-Succession/proof/Indefinite.lean#L17) requires an available next improvement inside a sustainable region. Arbitrarily long demonstrations alone [need not suffice](packages/RCC-Identity-Succession/proof/Indefinite.lean#L73).

## How many contexts can be needed to demonstrate an impossible update?

An adaptive installer has D questions, r choices per round and at most b successful commands per hidden context. The following are sharp worst cases for the size of a minimal impossibility witness, not sample recommendations. The last column uses r=b=2, D=3.

| Contract | Worst case | Example |
|---|---:|---:|
| [Shared meaning, complete coverage and universal gain](packages/RCC-Identity-Succession/proof/Dictionary.lean#L41), two replies | $(r+1)r^{D-1}$ | 12 |
| [Contextual but frozen](packages/RCC-Identity-Succession/proof/Transfer.lean#L94), two replies | $(br+1)r^{D-1}$ | 20 |
| [Contextual but frozen](packages/RCC-Identity-Succession/proof/Transfer.lean#L99), three replies | $(b+1)r^D$ | 24 |
| [Fixed reference, mutable valid commands](packages/RCC-Identity-Succession/proof/Rewrite.lean#L124), two replies and exact depth | $(b+1)r^D$ | 24 |

The difference in the two contextual binary regimes is [independent of b](packages/RCC-Identity-Succession/proof/Rewrite.lean#L129). See [the mathematical reductions and unresolved priority question](packages/RCC-Identity-Succession/ORIGINALITY.md). The study does not determine consciousness or certify a deployed AI system.

## Verify independently

- [ZIP](archives/RCC-Identity-Succession.zip?raw=true) · [SHA-256](archives/RCC-Identity-Succession.zip.sha256) · [54 extracted files cataloged](CATALOG.json) · [Publication manifest](PUBLICATION.sha256)
- [macOS and Linux replay](recorded/RCC-Identity-Succession.replay.txt) · [Linux guest output](recorded/RCC-Identity-Succession.linux.log) · [Three earlier Linux replays](packages/RCC-Identity-Succession/history/linux-prior.log)
- [Axiom log](packages/RCC-Identity-Succession/evidence/axioms.log) · [91 added signatures](packages/RCC-Identity-Succession/evidence/types.log) · [Protocol](packages/RCC-Identity-Succession/VERIFY.md)

Lean 4.19.0 / CPython 3.12.16 · 205 theorems and lemmas (114 retained, 91 added) · 17 negative controls. The same ZIP passed on macOS ARM64 and a network-isolated Linux ARM64 guest on the same host. To reproduce, extract to an empty directory and run `LEAN_NUM_THREADS=2 python3 -Bu verify.py` inside RCC-Identity-Succession.
