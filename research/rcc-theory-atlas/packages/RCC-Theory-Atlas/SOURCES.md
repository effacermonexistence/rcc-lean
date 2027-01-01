# Source map · 어떤 텍스트를 수학으로 옮겼나

[한국어 결과](REPORT.ko.md) · [English](README.md) · [원문 지문·링크 그래프](sources.json) · [추출 비교기](check-site.py)

영어 **Theory**의 본문 링크를 출발점으로 삼았다. 페이지 29개 = 목록 1 + 이론 본문 9 + RCC 탐색 페이지 4 + 추가 본문 15. **본문 24개**에 대해 검증 가능한 명제를 골랐다. 29개가 모두 독립 이론이거나 모든 문장이 Lean 명제가 된 것은 아니다. 미술 작품·이미지·다른 메뉴·외부 실험을 세지 않았다.

## 첫 화면의 아홉 글

원문 | 확인한 구절 (L) | 검증 경로
---|---|---
[Theory 목록](https://www.effacermonexistence.com/talek-1) | 001–018 | 목록의 표기와 실제 주소를 대조
[RCC](https://www.effacermonexistence.com/rcc) | 069–099, 144–177, 231–276 | [Read](proof/Reading.lean) · [해석](REPORT.ko.md) — 네 조건, 일곱 행동, OIL
[DLCA-U](https://www.effacermonexistence.com/dlca-u) | 030–051, 067–085, 103–140 | [두 층과 임계식](reports/mind.ko.md) · [교체](proof/BoundedSwitch.lean)
[UCEQ](https://www.effacermonexistence.com/uceq-1) | 022–079, 121–143 | [감쇠, 부호](reports/motion.ko.md)
[UCT](https://www.effacermonexistence.com/uceq-1-3) | 027–055, 077–095 | [위상과 단조성](reports/motion.ko.md) · [식별 불가능성](proof/Ambiguity.lean)
[OUFT](https://www.effacermonexistence.com/ouft) | 008–061, 089–125 | [관측 통합과 복원](reports/cosmos.ko.md)
[TDR](https://www.effacermonexistence.com/tdr) | 028–078, 079–102 | [목적과 재점화](reports/cosmos.ko.md) · [기억 소거](proof/Reading.lean)
[ISEI](https://www.effacermonexistence.com/isea) | 057–097, 099–130 | [재시작 후 행동 동일성](reports/mind.ko.md)
[TALEK](https://www.effacermonexistence.com/talek) | 002–070, 119–135 | [감쇠, 합산, 공간 확장](reports/mind.ko.md)
[Collapse Cosmology](https://www.effacermonexistence.com/collapse) | 003–060, 061–123 | [선형·이차 누적](reports/cosmos.ko.md)

## RCC 안쪽

- [Axioms](https://www.effacermonexistence.com/axioms): [Core I](https://www.effacermonexistence.com/core1) L019–071의 경계, [Core II](https://www.effacermonexistence.com/core2) L003–038, 055–076의 구조적 제약과 실패의 구분, [Core III](https://www.effacermonexistence.com/core3) L070–104의 강제 출력과 귀결을 [RCC 주석](REPORT.ko.md)과 [유한 모형](proof/Reading.lean)에서 대조했다. 자기 인식이나 물리적 거동 자체를 판정하지 않는다.
- [Unified System 목차](https://www.effacermonexistence.com/four-domain): 링크 텍스트 두 개가 같은 Fit 주소를 가리켜 아래에서는 한 번만 센다.
- [Core Sectors](https://www.effacermonexistence.com/sectormap)와 [Domain Sectors](https://www.effacermonexistence.com/domain-sector): 각각 7개 항목에 실제 본문 목적지가 없는 상태다. 이름만으로 이론을 구성하지 않았다.

추가 본문 | 감사한 대상 | 상세 식과 경계
---|---|---
[HRS](https://www.effacermonexistence.com/hilbert) | 진부분공간과 손실 | [Projection](reports/projection.ko.md)
[UREGT-Ω](https://www.effacermonexistence.com/uregt) | 임의 연산자의 자유도 | [Geometry](reports/geometry.ko.md)
[ESL](https://www.effacermonexistence.com/esl) | 점별 오차와 전체 복원 | [Projection](reports/projection.ko.md)
[ESC](https://www.effacermonexistence.com/esc-external-symmetry-collapse) | 대칭 보존 | [Projection](reports/projection.ko.md)
[ICC](https://www.effacermonexistence.com/unified-system-diagram-1) | 오차 및 대칭 수의 변화 | [Projection](reports/projection.ko.md)
[Observer–Embedded](https://www.effacermonexistence.com/observerembedded) | 감쇠 조화식 | [Fit](reports/fit.ko.md)
[RCC × UREGT-Ω](https://www.effacermonexistence.com/icc) | 투영, 자율성, CE-FSR | [Geometry](reports/geometry.ko.md)
[Experimental Fit Layer](https://www.effacermonexistence.com/experimental-fit-layer) | A/F/D 구별 가능성 | [Fit](reports/fit.ko.md)
[FEP](https://www.effacermonexistence.com/fep) | 유한 패널 검증 | [Fit](reports/fit.ko.md)
[ROD](https://www.effacermonexistence.com/rod) | 경계와 파동을 잇는 조건 | [Fit](reports/fit.ko.md) · [반례](proof/Atlas.lean)
[Unified System Diagram](https://www.effacermonexistence.com/unified-system) | 다섯 층과 오차식 | [Geometry](reports/geometry.ko.md)
[Five-Layer Architecture](https://www.effacermonexistence.com/fivelayer) | 서로 다른 다섯 층 | [Geometry](reports/geometry.ko.md)

**표기 보존.** RCC 사이트 제목은 복수형이다. 기존 저장소 표기는 바꾸지 않았다. ICC 본문은 `/unified-system-diagram-1`, 조합식은 `/icc`, ISEI는 `/isea`다. 이 문서의 ICC는 사이트의 Internal Collapse Constraints다. 다섯 층 목록 세 가지(TDR 포함)는 순서와 구성 요소가 다르다.

## Provenance / line references

The 2027-01-01 UTC review used the English HTML bodies at the URLs above. These are mutable pages. [sources.json](sources.json) records exact HTML and normalized text SHA-256, line counts, and outgoing body links after removing duplicate targets, home and empty targets. No mirrored site content, cookies, or original images are embedded. The hashes identify the local reading, not a signed source version or publication date.

To compare an independently obtained HTML set, save UTF-8 source as `<slug>.html` using the JSON keys (`index.html` for `/talek-1`). With optional lxml 6.1.1 run `python3 -B check-site.py /path/to/raw --notes /new/outside/folder`. L001 means the first nonblank text node in the first main element after removing script/style/noscript/svg descendants. Whitespace within each node is collapsed; the three-digit number, space and LF are included in the normalized hash. Byte variation can occur even if normalized body text is unchanged. The offline Lean replay does not fetch the website.
