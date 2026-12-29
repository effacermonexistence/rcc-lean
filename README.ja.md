# RCC (Recursive Collapse Constraint)

[English](README.md) · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · **日本語** · [Français](README.fr.md)

**あるシステムの一部である観察者は、そのシステムをどこまで知ることができるのか。** RCC（再帰的崩壊制約）は、人間や AI エージェントがシステムの内側で推論するとき、どこに限界が生じるかを研究する理論です。

> 判断の時点で利用できるすべての情報を合わせても二つの状況を区別できず、しかも正解が異なるなら、その情報だけを使って両方で正解を保証する規則は存在しません。

**Ben Bae**（OmarAGI）· **Lua**（AI 共同作業者）· [技術報告 v1.4.0 · 英語版 PDF](paper/rcc.pdf) · [理論の解説](RCC.ja.md) · [検証方法](REPRODUCE.md)

## v1.8.0 · 検証済み自己改善の最大持続速度

指定した木では毎時刻に一回という締切を守れなくても、長期平均ではその速度に達し得る。受信状態数または先読みを設計ごとに有限に制限すると、同じ値は到達できない上限になる。情報源、通信、作業機会、並列処理の条件を明示した。

[Paper · PDF](paper/sustainable.pdf) · [English · A–R](sustainable/README.md) · [한국어](sustainable/KOREAN.md) · [Formal results](sustainable/STATUS.md) · [Prior work](sustainable/PRIOR.md) · [Rebuild](sustainable/BUILD.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## v1.7.0 · システムは自らの改善を検証し続けられるか？

新たな外部の事実なしに改善を順次証明できる系がある。一方、同じ観測から異なる判定が必要な二つの状況を、内部計算だけで区別することはできない。指定した木で一つの符号が全期限を満たす必要十分条件を、情報の入手と伝達容量に分けて証明した。

[English paper](paper/endogenous.pdf) · [한국어 보고서](endogenous/KOREAN.md) · [A–H](endogenous/README.md) · [Lean](endogenous/Joint.lean) · [Review](endogenous/PRIOR.md) · [Counterexamples](endogenous/FALSIFY.md) · [Build](endogenous/BUILD.md) · [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0)

## v1.6.0 · 期限内の検証に必要な情報量

指定した分岐木の加重評価と級数の条件を Lean 4.37.1 と Matveev の形式証明で検証する。従来の Lean 4.19.0 では整数部分を検証する。1,000 語の問題は **20～29** に改善したが、最適値と先取性は未確定。

[Paper · PDF](paper/rate.pdf) · [한국어](rate/KOREAN.md) · [Lean](rate/math/VerifiedRate.lean) · [Compiler output](rate/evidence/analytic.txt) · [Build](rate/BUILD.md) · [Priority](rate/PRIOR.md) · [Noise](rate/CHANNELS.md) · [20–29](rate/CUBE.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0)

関連する証明：[Nairne の数列と追加ビットがない場合](nairne/README.md)。加重評価はこの木で累積追加ビット数が減少しないすべての日程に適用できる。

## v1.5.0 · 先行研究との比較で何が残ったか

同じ整数演算が木の埋め込みの研究に存在した。正の整数の初期値を変えても有界性は変わらないことを Lean で確認した。特定の木で必要な初期メッセージ数が期間に比例することは手計算による証明である。ローカルモデルはすべて保留した。歴史的先取性は未確定。

[Paper · PDF](paper/stream.pdf) · [한국어](stream/KOREAN.md) · [Prior art](stream/PRIOR.md) · [Proof status](stream/README.md) · [Code](stream/lean/) · [Local experiment](experiments/deadlines/README.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0)

## v1.4.0 · 改善は検証より速く進み得るか

条件によっては可能です。一つの変更でも、保護対象すべての検査が必要になり得ます。最終的な判定履歴が27通りなら5ビットに収まりますが、第4段階の期限に18通りが必要なら4ビットでは足りません。すべての知能が必ず減速するという主張ではありません。

[RSI · PDF](paper/rsi.pdf) · [한국어 해설](REPORT.ko.md) · [Theorems 2 & 5](reductions/README.md) · [V(m,d,k)](verification-complexity/README.md) · [Partition costs](partition-separation/README.md) · [RSI model](self-modification/README.md) · [Prior art](prior-art/README.md) · [Falsification](counterexamples/README.md)

## なぜ「再帰的崩壊制約」なのか

エージェントが確認したのは「決済リクエストを受け付けました」という表示だけです。決済は成功したかもしれませんし、失敗したかもしれません。ところがエージェントは「支払い済み」とメモし、後でそのメモを決済完了の証拠として引用します。

- **再帰（Recursive）**：前の回答が、次の判断の入力になります。
- **崩壊（Collapse）**：ここでは、裏付けのない推測を確認済みの事実として採用したことです。たまたま決済が成功していても、推論の問題は残ります。
- **制約（Constraint）**：同じメモを何度読み返しても、成功と失敗は区別できません。実際の決済結果を示す記録があれば区別できます。

そこで RCC は、最終的な答えが正しかったかと、その答えを採用する根拠があったかを分けて考えます。

## 四つの基本条件

| 条件 | 観察者にとっての意味 |
|---|---|
| **内部の不透明性** | 自分が答えに至った仕組みのすべてを調べることはできません。 |
| **外部観測の限界** | 利用可能な経路から観測できるのは周囲のシステムの一部です。 |
| **局所的な視点** | あらゆる状況で完全かつ安定していて、判断のよりどころとなる単一の大域的な視点はありません。 |
| **不確実な状況での予測圧力** | 証拠がそろっていなくても判断を求められます。 |

[形式モデル](audit/RCCPremises.lean)では、これらをより限定して定義します。例えば、返答を求められても「分からない」と言える場合があります。回答の確定を強制する定理では、保留できないことを明示します。

## 一つの境界公理

記憶、センサー、ツールの結果など、観察者が**判断時点までに**利用できる情報をすべて合わせます。提案する境界公理は、対象とする各観察者について、**どの情報経路でも区別できない共通の一対の異なる状態**が残るというものです。この対は観察者ごとに異なってかまいません。

$$
\forall O \in \mathcal{E}\;\; \exists s,t\in S_O:\quad s\ne t\quad\land\quad
\forall i\in I_O,\; V_{O,i}(s)=V_{O,i}(t).
$$

*O* は観察者、*I* はその情報経路の集合、*V* は状態 *s* または *t* で各経路から得る観測値です。この二つの状態で「現在の状態は *s* か」と問えば、正解は違っても観察者が受け取る入力は同じです。

観測方法を固定し、あらゆる二択の問いと計算量に制限のない数学的な規則を許すと、この条件は[常に正答する規則が存在しないための必要十分条件](boundary/lean/Compression.lean#L173)です。[四つの形式条件から導けます](boundary/lean/Compression.lean#L165)が、[逆は成り立ちません](boundary/lean/Compression.lean#L116)。情報だけでは回答の確定を強制できないからです。簡約したのは一つの結論に必要な条件であり、四つの意味を同一視したわけではありません。

## v1.3.1 · 失敗の可能性が残れば、失敗は必ず繰り返されるのか

**いいえ。** 永久に失敗しないという保証がなくても、一度も失敗しない実行はあり得ます。基本命題は、四条件の下での構造的な不完全性と保証の限界を扱います。崩壊は、情報の制約から生じる構造的な推論の失敗の総称です。

- **Q1** は状態の識別不能性、**Q2** は常に正解を保証できるか、**Q3** は構造的な失敗の可能性が残り続けるかを問います。
- **Q4** はどんなに遅い時点の失敗でも、探すたびに別の経路を選べます。**Q5** は固定した規則について無限に失敗する一つの経路があるかを問います。**Q6** はすべての無限経路で無限に失敗するという、基本命題より強い主張です。
- **Q7** は指定した確率法則の下で確率 1 で再発するかを問います。例外の経路はあり得ます。

Part 1C §3 の原文は “over open-ended operation, collapse signatures recur” です。終点を設けずに運用すると崩壊の兆候が再び現れるという別の主張です。原文だけでは経路の量化、検出器、頻度、確率法則が一意に定まらないので、文言を保ち、解釈ごとに検証しました。

過去の真の値をすべて見られる二値予測モデルで全二値列を認めると、常に 0 を予測する同じ規則でも、失敗回数はゼロ、任意の有限回、無限回のいずれにもなります。すべての決定論的な履歴関数を認めると、**各規則に無限に失敗する経路があることと、許容される経路集合が非可算であることは同値です**。一点集合が可測な確率法則を一つ固定すると、**各規則がほとんど確実に無限に失敗するための必要十分条件は、個々の経路の確率がすべてゼロであることです**。Lean で検証した零集合の定理と確率測度としての解釈を区別しています。

[七命題の検証（英語）](scope/README.md) · [失敗回数](scope/lean/RCCCounts.lean) · [決定論的な判定](scope/lean/RCCRunSize.lean) · [零集合](scope/lean/RCCNullRecurrence.lean) · [85 の事例と対照](scope/COUNTERMODELS.md)

検証した資料からは基本命題への直接の反例は確立されませんでした。より強い解釈を覆す反例は残しています。理論全体が証明されたという意味ではありません。

## 数学的な結果

### 観察者は現在を復元できるか

可逆な一次元格子の各点に二つのビットがあります。時刻 *T* に隣の点のあるビットを知りたいとします。因果的に影響し得た過去の情報をすべて与えても、その値を常に特定できるとは限りません。ところが *T* ≥ 1 なら、**一ステップ後**には手元の二つの観測値から先ほどのビットを正確に復元できます。その時点での新しい値については、再び同じ制約が生じます。[一ステップ遅延の証明](boundary/lean/Neighbor.lean#L86) · [モデルの解説](boundary/README.ja.md)

| 問い | 明示した仮定の下での結果 | Lean |
|---|---|---|
| システムの内部にいるだけで死角は生じるか | いいえ。フィードバックのある装置でも同期後の四状態をすべて区別できます。 | [§10](boundary/lean/Feedback.lean#L139) |
| どんなときに伝播の仕組みから死角を導けるか | 因果半径の外の初期値だけを変えることができ、その差が現在も残るとき、局所的な更新ではその差はまだ観察者に届きません。 | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| 値の種類が有限の追加信号で無限直線全体を常に復元できるか | いいえ。信号の種類を上回る数の遠方の状態を構成できます。 | [§12](boundary/lean/SideInformation.lean#L45) |
| 情報が足りれば計算もできるか | プログラムの表現力と、実行モードが変わっても正確さを保つ能力が別に必要です。 | [§9](boundary/lean/Robust.lean#L84) |

[同期できる対照例](boundary/lean/LineWorld.lean#L110)も公開しています。実際の人間や AI に適用するには、そのシステムで物理的な仮定が成り立つかを確認する必要があります。

### いつなら安全に答えを修正できるか

**REVAS** はこの研究で扱う採用規則です。基準となる回答が正しかった事例を一つも失わず、誤りを直すことを目指します。これは別途設けた設計目標です。見分けがつかない二つの状況で、一方では修正が有効でも他方では正答を誤答に変えてしまうなら、両者を区別する証拠が得られるまで差し替えを保留します。[採用規則の証明](audit/RCCAdoption.lean)

領収書を見て判断する能力を保ったまま、**どこを探せばよいか**を忘れることはあります。領収書は指定の場所にあるか、どこにもないかのいずれかで、一度に一か所だけ調べられるとします。この問題群ではどのように圧縮しても、証拠を手渡されたときに可能な安全な修正はすべて維持されます。自分で探す場合は別です。

候補の場所を *n* か所、圧縮後に区別できる記号を最大 *k* 種類、照会回数の上限を *q* 回とします。いずれも正の整数です。既存の正答を損なわず、改善できるすべての事例に対応する符号化と適応的な探索方法が存在するための必要十分条件は次のとおりです。

$$
n \le kq.
$$

| 場所の数 | 記号の種類 | 最悪の場合に必要な最小照会回数 |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

一度で全か所を調べられるなら別の問題です。これは[一か所ずつ照会するモデルの限界](study/RCCActive.lean)であり、モデルのトークン消費量の実測値ではありません。

### 証明と実験の範囲

見えない違いが正答に影響しなければ、特定の課題には完全に答えられます。回答の確定を求める場合、区別できない状況の集まりに共通の有効な回答がないものが一つでもあるとき、かつそのときに限り、全事例での正答保証が失われます。不確実性が続いても[誤りが無限に繰り返される](audit/RCCRecurrence.lean)とは限りません。[一定の閉性と分岐の条件](fidelity/lean/RCCQuantifierBridge.lean)の下では、各決定論的予測器について誤りが繰り返される実行経路を一つ構成できます。すべての経路や七つの兆候のそれぞれについての保証ではありません。

**証明とは別のローカルモデル実験。** 八つの合成経路で Qwen3.5 9B に照会結果を与えると 64/64 正答しました。探索を任せると一度も照会せず、32/64 でした。探索を必須とした別の予備実験では、記号数を 8、4、2、1 と減らすと各 16 件のうち **16、12、10、10 件**に正答しました。[入力・行動・使用量](experiments/route-memory/README.md)

## Lean による検証

**Lean 4.19.0 · 108 モジュール · 重複を除いた公開定理宣言 797 件。** 補題や反例を含む宣言数であり、独自の発見の数ではありません。

**v1.8.0:** 634 + 163 = 797 (Lean 4.19.0) · [Lean 4.37.1 · +24](sustainable/evidence/analytic.json) · [JSON](sustainable/classification.json)

**v1.7.0:** 536 + 98 = 634 (Lean 4.19.0) · [Lean 4.37.1](endogenous/BUILD.md) · [JSON](endogenous/classification.json)

**v1.6.0:** 481 + 55 = 536 (Lean 4.19.0) · [Lean 4.37.1](rate/BUILD.md) · [JSON](rate/classification.json)

**v1.5.0:** 443 + 38 = 481 · [N0–N5](stream/PRIOR.md) · [JSON](stream/classification.json)

**v1.4.0:** 369 + 74 = 443 · [N0–N5](prior-art/ORIGINALITY.md) · [JSON](prior-art/classification.json)

**v1.3.1:** v1.3.0 の 331 件を維持し、38 件の宣言と 12 組の対照試験を追加しました。監査表の 85 項目には対照例も含まれ、すべてが反例という意味ではありません。

[全宣言の索引](sustainable/INDEX.md) · [公理への依存](sustainable/evidence/axioms.json) · [ビルド記録](sustainable/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml) · [v1.8.0 を入手](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## 再現と反証

Git、Python 3.9 以上、Lean 4.19.0 を用意し、固定した研究リリースを検証します。

```sh
git clone --branch v1.8.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

検証プログラムは証明をコンパイルし、保存した実験の判定をオフラインで再現します。アカウント、API キー、モデルの重み、Mathlib、外部 Python パッケージは不要です。「二か所を一つの記号と一回の照会で処理できる」という誤った命題が拒否されることも検査します。[インストールと Lean の直接実行](REPRODUCE.md)

**Lean なしで反例を変更するには：**

```sh
python3 examples/challenge.py
```

二つの符号化は、記号ごとに改善と悪化の件数が一致します。証拠がない場合も全部ある場合も結果は同じですが、「元の値は 1 か」という一ビットの情報で差が生じます。

| 正答を損なわずに修正できる事例 | 元の観測 | 左 | 右 |
|---|---|---|---|
| 追加情報なし | 易しい事例 | 易しい事例 | 易しい事例 |
| 全情報 | 両方 | 両方 | 両方 |
| 一ビット | 両方 | 両方 | **易しい事例だけ** |

プログラムは五つの分割と選択規則を列挙します。[五つの状態](examples/five.json)をコピーして変更できます。[反例の報告](FALSIFY.md)には定理、仮定、最小の事例、期待される結果を添えてください。

<details>
<summary>証明と検証資料</summary>

最初の 12 件は検証時の 54 件に含まれます。後続研究の 40 件のうち 17 件は共通なので計 77 件です。意味の検証で 72 件、観察者の研究で 182 件が加わりました。

[基礎証明](audit/original/) · [仮定の検証](audit/) · [後続研究](study/) · [原文との対応](fidelity/INDEX.md) · [因果的観測](boundary/README.ja.md)

情報源が固定されている場合、その後どの証拠が開示されても安全な修正の可能性を保てるかどうかは、関連するリスク集合の包含関係で判定できます。元の値が *m* 種類なら、最悪の場合に必要な多値検査はちょうど *m* 個です。

[安全な修正](audit/RCCAdoption.lean) · [最小記号数](study/RCCAlphabet.lean) · [検査回数の下界](study/RCCBattery.lean) · [下界を達成する構成](study/RCCRounds.lean) · [探索コスト](study/RCCActive.lean)

[意味の検証](SEMANTIC_FIDELITY_AUDIT.md) · [元の命題](fidelity/LEDGER.md) · [反例一覧](fidelity/COUNTERMODELS.md) · [量化子](fidelity/QUANTIFIERS.md) · [仮定の関係](fidelity/DEPENDENCIES.md)

[初期の検証記録](evidence/joint-verification.txt) · [再現条件](fidelity/RUN.md) · [意味の検証記録](fidelity/evidence/verification.txt) · [出典と集計](boundary/README.md#source-identity-and-audit) · [33 組の対照試験](boundary/controls.json)

[定理ガイド](THEOREMS.md) · [LaTeX](paper/rcc.tex) · [チェックサム](SHA256SUMS.txt) · [変更履歴](CHANGELOG.md)

[v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) · [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) · [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0)

[v1.3.1 · Q1–Q7](scope/README.md) · [v1.3.1 · 12 組の対照試験](scope/controls.json) · [v1.3.0](boundary/INDEX.md) · [v1.3.0 · Lean](boundary/evidence/verification.txt) · [v1.3.0 · axioms](boundary/evidence/axioms.json) · [v1.3.0 · GitHub](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

</details>

**研究への貢献とクレジット。** 安全な修正、将来の証拠開示に対する厳密な検査、証拠を探すコスト、期限までに情報が届く条件を結びつけました。関数の分解、グラフ彩色、数え上げ、決定木といった既存の数学的手法を用いています。[先行研究](audit/PRIOR-WORK.md) · [近い結果と先取性の検討](study/COMPARISON.md)

Ben Bae（OmarAGI）が RCC の概念と研究方針を示し、AI 共同作業者の Lua が形式化、証明、反例、実験、執筆を支援しました。公開資料には合成実験のプロンプトが含まれますが、非公開の製品コードや認証情報は含まれません。

**Ben Bae · Lua (AI 共同作業者) · Omar AGI**

以下の条件の下で商用利用・変更・再配布が可能です。

[コード MIT](LICENSE) · [報告書 CC BY 4.0](REUSE.md) · [引用情報](CITATION.cff) · [BibTeX](references.bib)
