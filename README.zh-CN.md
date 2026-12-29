# RCC (Recursive Collapse Constraint)

[English](README.md) · [한국어](README.ko.md) · **简体中文** · [日本語](README.ja.md) · [Français](README.fr.md)

**身处一个系统之中，观察者究竟能对这个系统了解多少？** RCC（递归坍缩约束）研究人或 AI 智能体作为系统的一部分，在推理时会遇到哪些限制。

> 如果在做决定时，所有可用的信息渠道都无法区分两种情况，而两者要求不同的答案，那么仅凭这些信息，任何规则都无法保证两次都答对。

**Ben Bae**（OmarAGI）· **Lua**（AI 协作者）· [技术报告 v1.4.0 · 英文 PDF](paper/rcc.pdf) · [理论详解](RCC.zh-CN.md) · [验证方法](REPRODUCE.md)

## v1.8.0 · 可持续的已验证自我改进速率上限

在指定的树上，虽然无法在每个时刻都完成一次判定，但长期平均速率可以达到每个时刻一次。若限制每种设计的接收状态数或预读长度，同一个数就成了无法达到的上确界。研究明确给出了信息源、通信、机会及并行处理条件。

[Paper · PDF](paper/sustainable.pdf) · [English · A–R](sustainable/README.md) · [한국어](sustainable/KOREAN.md) · [Formal results](sustainable/STATUS.md) · [Prior work](sustainable/PRIOR.md) · [Rebuild](sustainable/BUILD.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## v1.7.0 · 系统能否持续验证自身的改进？

有些系统不需要新的外部事实就能逐次证明改进。但若两个不可区分的情形要求不同的判定，仅靠内部计算无法解决冲突。对于指定的树，我们证明了单个编码方案满足全部期限的充要条件，区分信息来源和传输能力。

[English paper](paper/endogenous.pdf) · [한국어 보고서](endogenous/KOREAN.md) · [A–H](endogenous/README.md) · [Lean](endogenous/Joint.lean) · [Review](endogenous/PRIOR.md) · [Counterexamples](endogenous/FALSIFY.md) · [Build](endogenous/BUILD.md) · [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0)

## v1.6.0 · 按时验证需要多少信息？

对于指定分支树，使用 Lean 4.37.1 和 Matveev 定理的形式证明验证加权估计和级数收敛条件。4.19.0 另行验证整数推导。1,000 个值所需的二元测试数缩小到 **20～29**；精确值及历史首创性仍未确定。

[Paper · PDF](paper/rate.pdf) · [한국어](rate/KOREAN.md) · [Lean](rate/math/VerifiedRate.lean) · [Compiler output](rate/evidence/analytic.txt) · [Build](rate/BUILD.md) · [Priority](rate/PRIOR.md) · [Noise](rate/CHANNELS.md) · [20–29](rate/CUBE.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0)

相关证明：[Nairne 序列与无额外比特的情形](nairne/README.md)。加权结果适用于此树上所有累积额外比特数不减的安排。

## v1.5.0 · 与已有数学结果相比，还剩下什么？

树嵌入文献中已有同样的整数运算。Lean 验证了正整数初值不改变有界性。对于一个特定的树，初始消息数随期限线性增长的结论来自手工证明。本地模型每次都选择暂缓。尚未确定历史首创性。

[Paper · PDF](paper/stream.pdf) · [한국어](stream/KOREAN.md) · [Prior art](stream/PRIOR.md) · [Proof status](stream/README.md) · [Code](stream/lean/) · [Local experiment](experiments/deadlines/README.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0)

## v1.4.0 · 改进能比验证更快吗？

在特定条件下可以。一次修改可能需要逐一检查全部受保护的任务。即使五位能容纳最终的27种判定历史，第四个截止点也可能需要18种不同的前缀，而四位只能提供16种。这并不意味着所有智能系统都必然减速。

[RSI · PDF](paper/rsi.pdf) · [한국어 해설](REPORT.ko.md) · [Theorems 2 & 5](reductions/README.md) · [V(m,d,k)](verification-complexity/README.md) · [Partition costs](partition-separation/README.md) · [RSI model](self-modification/README.md) · [Prior art](prior-art/README.md) · [Falsification](counterexamples/README.md)

## 为什么叫“递归坍缩约束”？

假设智能体只看到“付款申请已提交”。这笔款项可能已经到账，也可能支付失败。智能体却记下“已付款”，后来又引用自己的笔记，证明这笔钱已经到账。

- **递归（Recursive）**：上一次的答案成了下一次判断的输入。
- **坍缩（Collapse）**：在这个例子中，智能体把缺乏依据的推断当成了已经核实的事实。即使钱碰巧到账，推理过程仍然出了问题。
- **约束（Constraint）**：反复阅读同一条记录，无法区分这两种结果。实际结算记录可以。

因此，RCC 既问答案是否正确，也问采纳这个答案时有什么依据。

## 四个基本条件

| 条件 | 对观察者意味着什么 |
|---|---|
| **内部不透明** | 无法完整审视自己得出答案的过程。 |
| **外部观测受限** | 可用渠道只揭示了周围系统的一部分。 |
| **只有局部视角** | 没有一个适用于所有情况、完整、稳定且具有权威性的全局视角。 |
| **不确定时仍面临预测压力** | 即使证据不全，也可能被要求做出判断。 |

[形式模型](audit/RCCPremises.lean)采用了更具体的定义。例如，必须回应并不等于必须回答“是”或“否”。需要强制作答的定理明确排除了暂不判断的选项。

## 一个边界公理

汇总观察者在**决策截止时刻之前及当时**能用到的所有记忆、传感器数据、工具结果和其他证据。RCC 提出的边界公理是：对研究范围内的每位观察者，仍有**同一对不同的状态**在所有渠道上都无法区分。不同观察者所对应的状态对可以不同。

$$
\forall O \in \mathcal{E}\;\; \exists s,t\in S_O:\quad s\ne t\quad\land\quad
\forall i\in I_O,\; V_{O,i}(s)=V_{O,i}(t).
$$

*O* 是观察者，*I* 是其渠道集合，*V* 是某个渠道在状态 *s* 或 *t* 下的读数。假如这样的状态对存在，只需问“当前状态是 *s* 吗？”两个正确答案不同，观察者得到的输入却相同。

在固定观测方式、允许所有是非问题且不限制数学求解规则的模型中，这一条件是[不存在普遍正确规则的充要条件](boundary/lean/Compression.lean#L173)。[四个形式条件可以推出它](boundary/lean/Compression.lean#L165)，但[反过来不成立](boundary/lean/Compression.lean#L116)：仅凭信息无法迫使观察者作答。这里精简的是推出结论所需的条件，并没有把四个概念等同起来。

## v1.3.1 · 失败的可能性持续存在，是否意味着失败必然反复发生？

**不意味着。** 无法保证永久免于失败的观察者，仍然可以在某次运行中从未失败。基础命题讨论四个条件下的结构性不完备与保证的限度。坍缩是因信息约束而产生的结构性推理失败的总称。

- **Q1** 问哪些状态无法区分；**Q2** 问能否保证永远正确；**Q3** 问结构性失败的可能性是否持续存在。
- **Q4** 允许在不同路径上找到任意晚的失败。**Q5** 问对给定策略是否存在一条无限次失败的路径。**Q6** 要求每一条无限路径都无限次失败。这不是基础命题。
- **Q7** 问在指定概率律下是否以概率 1 无限次失败。概率为零的例外路径仍可能存在。

Part 1C §3 原句为“over open-ended operation, collapse signatures recur”。它另行主张在无预设终点的运行中，坍缩的表现会再次出现。原文没有唯一指定路径量词、检测器、频率或概率律，因此保留原文，并分别检验不同解读。

在可以看到全部真实历史的二元预测模型中，允许所有二元序列时，同一个始终预测 0 的策略可以失败零次、任意有限次或无限次。允许全部确定性历史函数时，**每个策略都存在一条无限次失败的路径，当且仅当允许的序列集合不可数**。固定一个单点可测的概率律后，**对每个策略几乎必然无限次失败，当且仅当每条单独路径的概率均为零**。Lean 验证的是零集形式，概率测度解释另列。

[七个命题的分析（英文）](scope/README.md) · [失败次数](scope/lean/RCCCounts.lean) · [确定性判据](scope/lean/RCCRunSize.lean) · [零集判据](scope/lean/RCCNullRecurrence.lean) · [85 项案例与对照](scope/COUNTERMODELS.md)

本次审查未确认直接推翻基础命题的反例，但保留了推翻更强解读的反例。这并不等于整个理论已经得到证明。

## 数学结果

### 观察者能还原此刻的状态吗？

在一条可逆的一维格点链上，每个位置存储两个比特。要确定相邻位置在时刻 *T* 的一个比特，即使拥有截至当时的全部因果历史，也未必能做到。当 *T* ≥ 1 时，**再等一个时间步**，就能用本地的两个读数准确还原刚才的比特。但此时相邻位置的新值仍然无法保证确定。[一步延迟证明](boundary/lean/Neighbor.lean#L86) · [模型详解](boundary/README.zh-CN.md)

| 问题 | 在给定假设下的结论 | Lean |
|---|---|---|
| 身处系统内部就必然有盲区吗？ | 不一定。带反馈的装置可以区分同步后的全部四个状态。 | [§10](boundary/lean/Feedback.lean#L139) |
| 何时能从动力学推出盲区？ | 因果半径以外的某处初值可以单独改变，且其差异一直保留到现在。局部更新尚来不及把差异传给观察者。 | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| 加一条取值有限的消息，能保证还原整条无限链吗？ | 不能。远处的可能情况可以比消息的可取值更多。 | [§12](boundary/lean/SideInformation.lean#L45) |
| 信息充足就一定能算出来吗？ | 程序能表达什么，以及执行模式改变后能否保持正确，是另外两个要求。 | [§9](boundary/lean/Robust.lean#L84) |

研究保留了[可以同步的对照案例](boundary/lean/LineWorld.lean#L110)。把物理模型用于人或 AI 时，还需检验相应系统是否满足这些假设。

### 什么时候可以安全地修正答案？

**REVAS** 是本研究中的答案选择规则，目标是修正错误，同时保住基线原本答对的每个案例。这是另行设定的目标，并非四个条件的推论。如果替换答案能修正一种情况，却会破坏另一种看起来完全相同的情况，安全的做法就是等到有证据可以区分两者再替换。[采纳定理](audit/RCCAdoption.lean)

智能体可能仍然会核对收据，却忘了**去哪里找**。假设收据要么在指定位置，要么不存在，每次只能查一个位置。在这类问题中，无论如何压缩信息，只要直接提供证据，原本可以安全完成的修正就仍然可行。亲自寻找证据则不同。

设可能的位置有 *n* 个，压缩后最多保留 *k* 种符号，最多查询 *q* 次，三者均为正整数。存在一种编码和自适应搜索策略，能在不损失基线正确答案的前提下完成所有可行改进，当且仅当：

$$
n \le kq.
$$

| 位置数 | 保留的符号数 | 最坏情况下最少查询次数 |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

如果一次就能查遍所有位置，问题就变了。这是[逐个位置查询的界限](study/RCCActive.lean)，不是对模型实际 token 用量的测量。

### 证明与实验各自说明了什么？

如果隐藏的差异不影响答案，特定任务仍可完全求解。必须作答时，无法保证全部答对，当且仅当某组不可区分的情况没有一个共同有效的答案。持续的不确定性本身并不意味着[错误会无限次重现](audit/RCCRecurrence.lean)。在[特定的闭合与分支条件](fidelity/lean/RCCQuantifierBridge.lean)下，每个确定性预测器都至少有一条反复出错的运行路径。这并不意味着每条路径都如此，也不意味着七种行为表现必然一一重现。

**独立列出的本地模型试验。** 在八条合成路径上，Qwen3.5 9B 获得查询结果时答对 64/64；可以自行决定是否搜索时没有发起查询，答对 32/64。另一次要求搜索的探索性试验中，保留的符号数依次为 8、4、2、1，每组 16 例，分别答对 **16、12、10、10** 例。[提示、操作与用量](experiments/route-memory/README.md)

## Lean 形式验证

**Lean 4.19.0 · 108 个模块 · 797 条不重复的公开定理声明。** 总数包括辅助引理和反例，并不代表原创发现的数量。

**v1.8.0:** 634 + 163 = 797 (Lean 4.19.0) · [Lean 4.37.1 · +24](sustainable/evidence/analytic.json) · [JSON](sustainable/classification.json)

**v1.7.0:** 536 + 98 = 634 (Lean 4.19.0) · [Lean 4.37.1](endogenous/BUILD.md) · [JSON](endogenous/classification.json)

**v1.6.0:** 481 + 55 = 536 (Lean 4.19.0) · [Lean 4.37.1](rate/BUILD.md) · [JSON](rate/classification.json)

**v1.5.0:** 443 + 38 = 481 · [N0–N5](stream/PRIOR.md) · [JSON](stream/classification.json)

**v1.4.0:** 369 + 74 = 443 · [N0–N5](prior-art/ORIGINALITY.md) · [JSON](prior-art/classification.json)

**v1.3.1:** 保留 v1.3.0 的 331 条声明，增加 38 条声明和 12 组对照。审查表包含 85 项案例与对照，并不代表 85 个反例。

[完整索引](sustainable/INDEX.md) · [公理依赖](sustainable/evidence/axioms.json) · [构建记录](sustainable/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml) · [下载 v1.8.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## 复现与反驳

安装 Git、Python 3.9 或更高版本及 Lean 4.19.0 后，运行以下命令验证固定版本：

```sh
git clone --branch v1.8.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

验证程序在本地编译证明，离线重放试验记录。不需要账户、API 密钥、模型权重、Mathlib 或第三方 Python 包。程序还必须拒绝“两处位置只用一种符号、查询一次就够”的错误命题。[安装与直接运行 Lean 的方法](REPRODUCE.md)

**无需 Lean，也能修改反例：**

```sh
python3 examples/challenge.py
```

两种编码中，每个符号对应的改进和退化案例数相同。完全不提供证据或提供全部证据时，结果一致。但只问“原始值是 1 吗？”，差异就出现了：

| 不损失基线正确答案时可以修正的案例 | 原始观测 | 左侧编码 | 右侧编码 |
|---|---|---|---|
| 无额外证据 | 简单 | 简单 | 简单 |
| 全部证据 | 简单、困难 | 简单、困难 | 简单、困难 |
| 一个比特 | 简单、困难 | 简单、困难 | **仅简单** |

程序枚举全部五种划分以及相应的选择规则。可以复制并修改[五个状态](examples/five.json)。[提交反例](FALSIFY.md)时，请说明定理、假设、最小案例和预期结果。

<details>
<summary>证明与验证资料</summary>

最初的 12 条已经计入审查部分的 54 条。后续研究的 40 条中有 17 条重复，合计 77 条。语义审查另增 72 条，观察者研究再增 182 条。

[基础证明](audit/original/) · [假设审查](audit/) · [后续研究](study/) · [语义对照](fidelity/INDEX.md) · [因果观测](boundary/README.zh-CN.md)

在信息源固定时，能否在今后的各种信息披露下保持安全修正的能力，取决于相关风险集合的包含关系。若源数据有 *m* 种取值，最坏情况下恰好需要 *m* 项多值检验。

[安全修正](audit/RCCAdoption.lean) · [最少符号数](study/RCCAlphabet.lean) · [检验次数下界](study/RCCBattery.lean) · [达到下界的构造](study/RCCRounds.lean) · [搜索成本](study/RCCActive.lean)

[语义审查](SEMANTIC_FIDELITY_AUDIT.md) · [原始命题](fidelity/LEDGER.md) · [反例目录](fidelity/COUNTERMODELS.md) · [量词](fidelity/QUANTIFIERS.md) · [假设关系](fidelity/DEPENDENCIES.md)

[早期验证记录](evidence/joint-verification.txt) · [复现条件](fidelity/RUN.md) · [语义验证记录](fidelity/evidence/verification.txt) · [来源与计数](boundary/README.md#source-identity-and-audit) · [33 组对照](boundary/controls.json)

[定理导览](THEOREMS.md) · [LaTeX](paper/rcc.tex) · [校验和](SHA256SUMS.txt) · [更新记录](CHANGELOG.md)

[v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) · [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) · [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0)

[v1.3.1 · Q1–Q7](scope/README.md) · [v1.3.1 · 12 组对照](scope/controls.json) · [v1.3.0](boundary/INDEX.md) · [v1.3.0 · Lean](boundary/evidence/verification.txt) · [v1.3.0 · axioms](boundary/evidence/axioms.json) · [v1.3.0 · GitHub](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

</details>

**研究贡献与署名。** 本研究把安全修正、未来证据披露的精确检验、寻找证据的成本及证据能否及时到达联系起来。所用的函数分解、图着色、计数与决策树都是已有的数学方法。[相关研究](audit/PRIOR-WORK.md) · [相近结果与优先权问题](study/COMPARISON.md)

Ben Bae（OmarAGI）提出 RCC 的概念与研究方向。Lua 作为 AI 协作者，协助形式化、证明、反例构造、实验和写作。公开材料包含合成试验的提示词，不包含私有产品代码或凭据。

**Ben Bae · Lua (AI 协作者) · Omar AGI**

可按下列许可条款进行商业使用、修改与再分发。

[代码 MIT](LICENSE) · [报告 CC BY 4.0](REUSE.md) · [引用信息](CITATION.cff) · [BibTeX](references.bib)
