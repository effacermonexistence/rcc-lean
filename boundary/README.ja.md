# システムの内側から現在を知ることはできるか

[English](README.md) · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · **日本語** · [Français](README.fr.md)

[トップ](../README.ja.md) · [RCC の理論](../RCC.ja.md) · [Q1–Q7 · v1.3.1](../scope/README.md) · [英語版論文](../paper/rcc.pdf)

**Ben Bae (OmarAGI) · Lua (AI 共同作業者) · Omar AGI**

観察者自身も対象となるシステムの一部です。判断時点までに得られる情報をすべて合わせれば、どの許容状態でも**その時点のシステム全体**を一つの規則で復元できるでしょうか。

## 一ステップの差

整数直線の各点は二ビットを持ちます。更新のたびに、最初のビットは右隣にあった二ビットの排他的論理和、二番目は左隣にあった最初のビットになります。初期配置は任意です。観察者は位置 0 にいて、位置 1 の最初のビットを知ろうとします。

| 利用できる履歴 | 問われる時刻 | 常に特定できるか |
|---|---|---|
| T まで | T | 過去の因果錐全体を与えても不可能。 |
| T+1 まで | T | T ≥ 1 なら二つの局所的な読み取り値で可能。 |
| T+1 まで | T+1 | 新しい現在については再び不可能。 |

初期配置のうち位置 T+1 の最初のビットだけを反転します。T までにその変化は位置 0 に届きませんが、位置 1 の値は変わります。位置 0 で時刻 T+1 と T−1 の最初のビットの排他的論理和を取ると、時刻 T の値を復元できます。区別できない対は期限ごとに異なり得るので、一つの経路で失敗が繰り返される証明ではありません。[証明](lean/Neighbor.lean#L86) · [有限環による検査](checks/sync.py)

## 議論の四段階

1. **観測の統合**。固定した観測と任意の数学的な復号関数の下では、全状態を区別できることと、すべての二択の問いに完全に答えられることは同値です。情報だけから回答の義務は導けません。[条件の簡約](lean/Compression.lean) · [観測計画](lean/MenuCriterion.lean)
2. **計算**。共通の基準モードが常に許されるなら、頑健な正しさには、プログラムの表現力とモードを超えた安定性も必要です。論理式の木で数えるのはゲート数であってトークン数ではありません。[モード](lean/Robust.lean) · [補正](lean/Calibration.lean) · [厳密な境界](lean/Results.lean)
3. **システムへの組み込み**。同期後の四状態では二つの内部ビットで外部の一ビットを復元できます。同期前も含めると結論が変わります。履歴をすべて残すことと最後の観測だけを残すことも異なります。[フィードバック](lean/Feedback.lean) · [履歴](lean/History.lean) · [開かれた未来](lean/Horizon.lean)
4. **因果的制約**。全観測が過去の因果錐から得られ、その半径の外の初期値を単独で変えることができ、差が現在まで残るなら、手元が同じでも外部の状態は異なり得ます。死角そのものを仮定する必要はありません。[伝播](lean/CausalCone.lean) · [定理](lean/PhysicalBoundary.lean#L88)

## 適用範囲

厳密な半径条件では、初期配置が任意で、各点に二つ以上の値があり、全体の更新が単射で、因果錐全体が利用可能だとします。一般の許容入力では初期の影響範囲だけで現在が決まるかが鍵です。[相関と消去の例](lean/LineWorld.lean)は速度の制限だけでは不十分だと示します。因果錐では同じでも現在の全体が異なる N 通りを区別するには、少なくとも N 種類の追加ラベルが必要です。[補助情報の境界](lean/SideInformation.lean)

[信号の定理](lean/IncomingWave.lean)は始点のない過去も扱います。第 13 節の連続波動方程式は別の解析例です。現実のすべての人間、AI、宇宙への適用には独立の論証が必要です。

## 出典と検証

各研究記録は累積なので総数は単純に加算できません。v1.3.0 では既存の 149 件に 182 件を追加し計 331 件、v1.3.1 ではさらに 38 件を追加し計 369 件です。数え上げの証明は共通です。

| 研究記録 | 追加モジュール | 追加宣言 | 有限検査 |
|---|---:|---:|---|
| [問い](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Four-Only.zip) | 3 | 24 | [センサー](checks/questions.py) |
| [観察者](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Observer.zip) | 7 | 71 | [モードとゲート](checks/observer.py) |
| [組み込み](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Embedding.zip) | 5 | 44 | [結合状態](checks/embedding.py) |
| [同期](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Sync.zip) | 6 | 43 | [有限環とラベル](checks/sync.py) |

[v1.3.0 · SHA-256](SOURCES.json) · [Lean](../study/RCCRounds.lean#L33) · [v1.3.0](INDEX.md)

[宣言](../scope/INDEX.md) · [公理](../scope/evidence/axioms.json) · [依存関係](../scope/evidence/kernel.json) · [検証記録](../scope/evidence/verification.txt)

[コード MIT](../LICENSE) · [報告書 CC BY 4.0](../REUSE.md) · [引用情報](../CITATION.cff) · [BibTeX](../references.bib)
