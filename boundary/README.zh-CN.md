# 身处系统内部的观察者何时能知道现在的状态？

[English](README.md) · [한국어](README.ko.md) · **简体中文** · [日本語](README.ja.md) · [Français](README.fr.md)

[首页](../README.zh-CN.md) · [RCC 理论](../RCC.zh-CN.md) · [Q1–Q7 · v1.3.1](../scope/README.md) · [英文论文](../paper/rcc.pdf)

**Ben Bae (OmarAGI) · Lua (AI 协作者) · Omar AGI**

观察者自身也是研究对象的一部分。把决策时能取得的所有信息合起来，能否用同一个解码规则，在所有允许的情况下还原**当时的整个系统**？

## 相差一个时间步

一条整数线上，每个位置都存储两个比特。每步更新时，第一个比特取右邻居原来两个比特的异或值，第二个比特取左邻居原来的第一个比特。允许所有初始赋值。观察者在位置 0，问题是位置 1 的第一个比特在时刻 T 的值。

| 可用记录截至 | 要还原的时刻 | 能否总是答对？ |
|---|---|---|
| T | T | 不能，即使知道整个过去因果锥。 |
| T+1 | T | T ≥ 1 时可以，只要两次本地读数。 |
| T+1 | T+1 | 不能，新的当前状态仍受同样限制。 |

只翻转初始时位置 T+1 的第一个比特。到 T 时，这一变化还没到达位置 0，却已经改变了位置 1 的目标比特。把位置 0 在 T+1 和 T−1 的第一个比特做异或，就能恢复位置 1 在 T 的第一个比特。每个截止时刻可以对应不同的状态对，这并不证明同一条实际路径上会反复出错。[证明](lean/Neighbor.lean#L86) · [有限环检验](checks/sync.py)

## 论证的四个环节

1. **联合观测**。固定观测方式并允许任意数学解码器时，所有布尔问题都能完全解答，当且仅当观测能区分所有状态。观测本身不产生作答义务。[公理简约](lean/Compression.lean) · [按问题选择观测](lean/MenuCriterion.lean)
2. **计算**。存在所有情形都允许的基准模式时，稳健正确性还取决于程序表达能力和跨模式稳定性。公式树的开销按逻辑门计，不是 token 数。[模式](lean/Robust.lean) · [校准](lean/Calibration.lean) · [精确界限](lean/Results.lean)
3. **系统内部的观察者**。在同步后的四个状态中，设备的两个内部比特足以还原第三个外部比特。允许未同步的初始状态，结论就会改变。保存全部历史也不同于只保留最后一次观测。[反馈](lean/Feedback.lean) · [历史](lean/History.lean) · [开放未来](lean/Horizon.lean)
4. **因果限制**。若所有读数来自过去因果锥，远处的初值能在因果半径外单独变化，且差异保留至今，那么即使本地状态相同，外部状态也可能不同。无需把盲区作为前提。[传播](lean/CausalCone.lean) · [定理](lean/PhysicalBoundary.lean#L88)

## 适用范围

精确半径判据假设初值任意、每个位置至少有两种取值、全局更新为单射且能读取整个因果锥。对一般允许输入，能否恢复当前状态取决于初始影响范围内的状态是否足以确定现在。[关联和信息消失](lean/LineWorld.lean)说明有限速度本身并不足够。若 N 种初始情形在锥内相同、当前全局状态却各不相同，则额外标签至少需要 N 种取值。[辅助信息界限](lean/SideInformation.lean)

[信号定理](lean/IncomingWave.lean)也涉及无起点的过去。第 13 节的连续波动方程是另行推导的解析例子。将这些结果应用于所有人、AI 或真实宇宙需要另行论证。

## 来源与验证

这些研究快照逐步累积，不能把总数相加。v1.3.0 保留此前的 149 条声明，新增 182 条，合计 331 条。v1.3.1 再增 38 条，合计 369 条。计数复用原来的证明。

| 研究快照 | 新增模块 | 新增声明 | 有限检验 |
|---|---:|---:|---|
| [问题](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Four-Only.zip) | 3 | 24 | [传感器](checks/questions.py) |
| [观察者](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Observer.zip) | 7 | 71 | [执行模式与逻辑门](checks/observer.py) |
| [嵌入](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Embedding.zip) | 5 | 44 | [耦合状态](checks/embedding.py) |
| [同步](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Sync.zip) | 6 | 43 | [有限环与标签](checks/sync.py) |

[v1.3.0 · SHA-256](SOURCES.json) · [Lean](../study/RCCRounds.lean#L33) · [v1.3.0](INDEX.md)

[声明](../scope/INDEX.md) · [公理](../scope/evidence/axioms.json) · [依赖图](../scope/evidence/kernel.json) · [验证记录](../scope/evidence/verification.txt)

[代码 MIT](../LICENSE) · [报告 CC BY 4.0](../REUSE.md) · [引用信息](../CITATION.cff) · [BibTeX](../references.bib)
