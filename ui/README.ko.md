# RCC Control Lab 브라우저 회귀 검사

**원본의 판정 계산은 이 검사에서 맞았지만, 화면이 다른 입력을 보여 주거나 이전 입력의 결과를 다시 노출할 수 있었다.** 원본 `ui_test.py`는 원본과 수정본에서 모두 통과한다. 이 테스트만으로는 아래 다섯 실패 조건을 구별하지 못한다.

| 검사 | 원본 | 수정본 |
|---|---|---|
| 입력이 `{`인 잘못된 파일 | 이전 센서를 편집하면 이전 모형이 새 파일 이름 아래 복귀 | 파싱 전 이전 편집기 제거 |
| 서로 다른 센서값 `"x"`, `"x\n"` | 두 칸과 정책에 모두 `x`로 보임 | 줄바꿈 값은 JSON 문자열로 표시. 특수값은 JSON 편집기에서 수정 |
| 파일 읽기 대기 중 | 이전 결과를 저장할 수 있음 | 이전 판정 즉시 무효화 |
| 읽기를 기다리는 동안 다른 예제 선택 | 늦게 읽힌 파일이 최신 예제를 덮어씀 | 가장 최근 요청만 반영 |
| 파일 읽기 실패 | 처리되지 않은 오류와 이전 판정이 남음 | 입력을 보존하고 오류 표시. 이전 판정 및 결과 저장 비활성화 |

앞의 두 경우는 **일반 UI 입력**으로 재현했다. 뒤의 세 경우는 새 브라우저 컨텍스트 안에서만 `File.prototype.text`의 완료·실패 시점을 제어했다. 실제 파일 바이트를 읽은 뒤 반환할 Promise를 보류하거나 거절한다. 앱의 계산기, Worker, 판정값은 대체하지 않는다. 이 검사는 특정 순서에서의 동작을 입증하며, 현장에서 해당 순서가 발생하는 빈도는 측정하지 않는다.

[수정 전 센서 표시](original/desktop-sensor.png) · [수정 후 센서 표시](patched/desktop-sensor.png) · [정책 화면](patched/desktop-example-0.png) · [모바일 불가능 증거](patched/mobile-example-5.png)

## 범위와 판정 기준

- Python 3.12.14, Playwright 1.60.0, Chromium Headless Shell 148.0.7778.96. 독립 브라우저 컨텍스트에서 실제 HTML 파일을 열었다. 추가 검사에서는 네트워크를 오프라인으로 설정했다. 1240×830 데스크톱과 390×844 터치 모바일 에뮬레이션을 사용했다. 실물 스마트폰이나 다른 브라우저의 결과는 아니다.
- 각 조건에서 내장 예제 6개와 모든 탭, 데스크톱 2열·모바일 단일 열 배치 및 페이지 수평 넘침을 검사했다. 무기한 최소 비트는 예제 순서대로 `[1, null, 0, 1, 2, null]`이다. 입력 변경 시 기존 판정이 사라지는지 확인했다. 실제 파일 선택기로 불러온 후 센서 병합, 모형 다운로드, 다른 예제로 전환, 내보낸 모형 다시 열기, 결과 JSON 내용 대조, 원문 JSON 편집과 센서 표 동기화를 검사했다. 결과 파일은 `{model,result}` 증거 묶음이고 재입력용 파일은 `model` 자체다.
- 내려받은 작은 예제들의 상한 정책을 Python으로 재생하여 도달 가능한 모든 후보 집합과 명령, 센서별 신호 일관성, 행동 실행 가능성, 허용 여부, 관측별 정확한 후속 집합과 닫힘을 검사했다. 하한은 내보낸 노드의 실패 명령에 대해 센서→신호 및 신호→행동 함수를 직접 열거했다. 모든 함수 쌍이 차단·금지·더 낮은 순위 중 하나로 귀결되어야 한다. 순위 0에서는 금지 상태를 확인했다. 이는 작은 예제에서의 독립 반증 검사이며 각 `blocks` 필드의 완전성 검증이나 일반 알고리즘의 증명은 아니다.
- 누락된 규칙, 파일 크기 2,000,001바이트, 계산 한도 초과는 모두 **판정 보류**로 처리되어야 한다. 계산 한도 입력은 상태 9개·명령 6개·행동 9개이다. 모든 상태의 센서가 구별되고 각 상태에서 같은 번호의 행동만 허용되는 자기루프이므로 신호 9종으로 해가 있다. 한도 초과를 불가능으로 처리하면 오판이다.
- 최소 표시 반례에는 상태 2개, 명령 1개, 행동 2개를 사용했다. 상태별 허용 행동이 다르고 관측은 같으므로 실제 센서 문자열을 구별할 수 있으면 1비트가 필요충분하다. 화면상 같아 보였던 것은 렌더링 문제이며, 계산기에서 정보가 누출되었다는 증거가 아니다. 특수문자 이스케이프는 시험한 공백·제어문자 문제를 대상으로 하며, 임의의 유니코드 글꼴에서 시각적 구별을 보장하지 않는다.

원본과 수정본 비교: [원본 run.json](original/run.json) · [수정본 run.json](patched/run.json). 원본 테스트 출력: [원본](original/ui_test.txt) · [수정본](patched/ui_test.txt). 기록에는 스크립트·입력·HTML·캡처 SHA-256이 포함된다. 브라우저나 글꼴에 따라 그림의 픽셀과 해시는 바뀔 수 있다.

## 재현

`ui/`와 `lab/`가 들어 있는 디렉터리에서 실행한다. `ORIGINAL_ZIP`은 [원본 커밋의 ZIP](https://github.com/effacermonexistence/rcc-lean/blob/dd2d3285167a954b48de3ffa7f8fee441cc5c7d3/research/control-lab/archives/RCC-Control-Lab.zip) 경로다. 결과는 기존 증거를 덮어쓰지 않도록 새 작업 폴더에 쓴다.

```sh
set -eu
work=$(mktemp -d)
python3 -m venv "$work/env"
. "$work/env/bin/activate"
export PLAYWRIGHT_BROWSERS_PATH="$work/browsers"
python3 -m pip install playwright==1.60.0
python3 -m playwright install chromium --only-shell
ORIGINAL_ZIP=${ORIGINAL_ZIP:-originals/RCC-Control-Lab.zip}
echo "0031c14be2be4190929b3c30800fa2de1fa131328383d1f8557e2997448e5d40  $ORIGINAL_ZIP" | shasum -a 256 -c -
python3 -m zipfile -e "$ORIGINAL_ZIP" "$work/source"
(cd "$work/source" && python3 ui_test.py)
python3 ui/test_browser.py "$work/source" --out "$work/original" --baseline
cp -R lab "$work/rebuilt"
(cd "$work/rebuilt" && python3 build.py && node smoke.js && python3 ui_test.py)
cmp lab/RCC-Control-Lab.html "$work/rebuilt/RCC-Control-Lab.html"
python3 ui/test_browser.py "$work/rebuilt" --out "$work/patched"
```

`--baseline`은 원본 실패 5개와 읽기 실패 주입 시 미처리 오류 1개가 각 화면에서 정확히 재현되는지 검사한다. 기본 모드는 실패 및 미처리 오류가 없어야 통과한다. `-O`로 Python 검증문을 비활성화하지 않는다.

수정 방법은 도구로 관찰한 결과와 외부 피드백을 이용하는 절차를 참고했다. [ReAct 초록](https://arxiv.org/abs/2210.03629) · [Huang 외, 자체 수정의 한계 초록](https://arxiv.org/abs/2310.01798). 수정 효과의 근거는 논문이 아니라 동일한 검사에서 얻은 두 브라우저 실행 기록이다.
