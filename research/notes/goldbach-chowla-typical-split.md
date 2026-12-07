# 单点反射典型消去二阶段拆题说明 / Stage-2 Split Note for Reflected Typical Möbius & Liouville Cancellation

*核验与文献检索日期：2026-12-05。配套公开预印本、数值核验与结构形式化仓库（Apache-2.0）：[Visio-Vanitas/goldbach-chowla](https://github.com/Visio-Vanitas/goldbach-chowla)。延续 Stage-1 拆题 PR `#8110`（[goldbach-chowla-single-point-split.md](goldbach-chowla-single-point-split.md)）。*

## 1. 现状与拆解动机

在 Stage-1（`#8110`）拆出的 5 个独立分析瓶颈中（截至 live catalogue snapshot `b01c69a9ad51b79ba6d32b77adf59b88c01d3ef1`，2026-12-04/05）：

1. **已核验入库（2/5）**：
   - `L-goldbach-chowla-reflected-exceptional-pairs` → `Conjectures.Goldbach.ChowlaReflectedExceptionalPairs`（`b5245cfb2`）；
   - `L-goldbach-chowla-hadic-fiber-equidistribution` → `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`（`404f9826d`）。
2. **在途已提交（1/5）**：
   - `L-goldbach-chowla-major-arc-rough-moebius`（`assignment: "submitted"`）。
3. **尚未拆细的单体目标（2/5）**：
   - `L-goldbach-chowla-typical-moebius-cancellation`（`proved: false`, `assignment: null`）；
   - `L-goldbach-chowla-typical-liouville-cancellation`（`proved: false`, `assignment: null`）。

这两个单体目标之所以无人认领，是因为它们各自同时把五层完全不同风格的分析工具打包在一题之内：
1. **光滑–粗糙 Vaughan 恒等式 + Rankin 光滑尾截断**（把全支撑和拆分为粗糙 Type I 与固定 $3k$-模式 $J$ 的粗糙 Type II，同时统一处理 $\mu$ 与 $\lambda$ 以及 `b = false / true` 例外掩码）；
2. **完全无条件的反射粗筛 Type I 消去**（短模 $q \le W^5 = \lfloor H^{1/100}\rfloor^5$、粗糙伴因子 $P^-(h) > z = \exp(L^{3/4})$，仅需筛法基本引理 + Bombieri–Vinogradov / Murty–Vatwani 2018 命题 3）；
3. **Ramaré 活性素数抽取 + 光滑 $\eta/\psi$ 窗 + 二进与 $K$-子盒剖分**（抽取 $3$-间隔子集 $J' \subseteq J$、剔除 $\gcd(m,H) > 1$ 与活性素数平方、控制每条斜线至多 $5$ 个边界盒，将固定模式粗糙 Type II 精确归约到 Cauchy–Schwarz 二次型 $S_Y$ 的主/次弧拆分）；
4. **纤维锁死主弧双线性核 $S_Y^{\mathrm{maj}}$**（在 $H_{\mathrm{maj}}$ 中保留 $\mathbf{1}_{H \mid t}$，通过 Option-2 $\bmod\,H$ Parseval、正交 $g = \gcd(n,qH)$ 拆分、Mellin 分离与 Hermitian Gram 对偶消费 `L-goldbach-chowla-major-arc-rough-moebius`）；
5. **$H$-进纤维锁死次弧行列式差 $S_Y - S_Y^{\mathrm{maj}}$**（直接导入已核验 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`，经 $H$ 条指数 $H$ 子格 $\Lambda_\alpha$ 的块对角插值与 $\mathcal{T}_R \to \mathcal{M}_R$ 传递执行 Lichtman §9–11 碰撞秩收缩）。

本 Stage-2 拆题把第 1 层与第 3 层全部在纯 Mathlib（Lean `v4.36.0`）中**零 `sorry` 形式化**于 [GoldbachChowlaTypicalSplit.lean](../reference-proofs/GoldbachChowlaTypicalSplit.lean)，同时将第 2、4、5 层及 Type II 桥梁拆为 **4 个统一覆盖 $\mu/\lambda$、可完全并行攻关的细粒度任务**（且不修改任何已有任务的冻结声明或 ID）。

## 2. 逐题双标准审核与参考文献表（检索日期：2026-12-05）

| 任务 ID | 类别 | 严格强于哪条公开定理（附精确链接）？ | 如何推动父猜想 & 剩余缺口 | 参考文献 | 去向 |
|---|---|---|---|---|---|
| `L-goldbach-chowla-reflected-type-i-cancellation` | `lemma` | 严强于 Murty–Vatwani ([JRMS 2018 Prop 3](https://www.mathjournals.org/jrms/2018-033-002/2018-033-002-003.html)) 与 LWW ([arXiv:2610.20242v2 §2](https://arxiv.org/html/2610.20242v2#S2))：后者仅处理固定移位 $n + h_0$；此处升级为任意大偶数（含素数阶乘）上的单点反射 $H - qh$、固定 $3k$-模式 $J$ 及 $\mu/\lambda$ 双分支。 | **完全无条件（无需 GRH）**；用筛法基本引理/截断 $z$-光滑反演将 $P^-(h)>z$ 化为模 $qd \le H^{1/10}$ 算术级数，经 BV / Murty–Vatwani 闭合。与 Type II 合并即由 `GoldbachChowlaTypicalSplit.lean` 零 `sorry` 推出两项典型消去目标。 | [Murty–Vatwani 2018](https://www.mathjournals.org/jrms/2018-033-002/2018-033-002-003.html), [LWW Prop 2.1](https://arxiv.org/html/2610.20242v2#S2.Thmlemma1), [Lichtman Prop 7.1](https://arxiv.org/html/2611.28392v1#S7.Thmtheorem1) | 新增 |
| `L-goldbach-chowla-major-arc-bilinear-form` | `target` | 严强于 Lichtman ([arXiv:2611.28392v1 §8](https://arxiv.org/html/2611.28392v1#S8)) 与 LWW ([arXiv:2610.20242v2 §4](https://arxiv.org/html/2610.20242v2#S4))：后者仅对固定移位 $H=1$ 处理多对数小模 $q \le L^{A_0}$；此处在 $H_{\mathrm{maj}}$ 中保留 $\mathbf{1}_{H \mid (bmn-ars)}$，对素数阶乘一致耦合宏模 $qH$。 | 直接消费 `L-goldbach-chowla-major-arc-rough-moebius`（已提交）与 `New.Main`（GRH），经 Option-2 mod-$H$ Parseval、正交 $g$-拆分、Mellin 分离与 Gram 对偶闭合；与次弧差合并由 `typeII_bilinear_of_major_minor` 零 `sorry` 推出 Type II 目标。 | [Lichtman §8](https://arxiv.org/html/2611.28392v1#S8), [LWW Prop 2.2](https://arxiv.org/html/2610.20242v2#S2.Thmlemma2), [goldbach-chowla](https://github.com/Visio-Vanitas/goldbach-chowla) | 新增 |
| `L-goldbach-chowla-minor-arc-determinant-form` | `target` | 严强于 Lichtman ([arXiv:2611.28392v1 §9–11](https://arxiv.org/html/2611.28392v1#S11)) 与 OpenAI (2026, [Poisson–Dirichlet](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf))：后者仅工作于幺模行列式 $1$ 格；此处在 $H$ 条行列式 $-H$ 的纤维子格 $\Lambda_\alpha$ 上对素数阶乘一致证明 $S_Y - S_Y^{\mathrm{maj}} \ll (MN_0)Y/L^{A_Q}$。 | 直接导入已核验 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`，经 $\det \widetilde{G}_H = -H$ 块对角插值 $\max_\alpha |\Lambda_\alpha^* \cap B| \ll DY$ 与 $\mathcal{T}_R \to \mathcal{M}_R$ 传递执行 Lichtman §9–11 碰撞秩收缩；与主弧核合并零 `sorry` 推出 Type II 目标。 | [Lichtman §9–11](https://arxiv.org/html/2611.28392v1#S11), [LWW Lemma A.1](https://arxiv.org/html/2610.20242v2#A1.Thmlemma1), [OpenAI PD 2026](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf) | 新增 |
| `L-goldbach-chowla-reflected-type-ii-bilinear` | `target` | 严强于 Lichtman ([Prop 7.1 Type II](https://arxiv.org/html/2611.28392v1#S7.Thmtheorem1))：将固定移位 $n+1$ 的粗糙 Type II 升级为任意偶数 $H$ 上的单点反射 $H - mr$、固定 $3k$-模式 $J$ 及 $\mu/\lambda$ 双分支。 | **已由 `GoldbachChowlaTypicalSplit.lean`（`typeII_bilinear_of_major_minor`）零 `sorry` 归约至上述主/次弧两题**；与 Type I 合并即由同一文件零 `sorry` 推出两个典型反射消去目标。 | [Lichtman Prop 7.1](https://arxiv.org/html/2611.28392v1#S7.Thmtheorem1), [LWW Prop 2.1](https://arxiv.org/html/2610.20242v2#S2.Thmlemma1) | 新增 |

## 3. 已零 `sorry` 核验的三条归约与剩余缺口

- **已在本 PR 零 `sorry`、零警告、纯 Mathlib（Lean `v4.36.0`）核验**：[GoldbachChowlaTypicalSplit.lean](../reference-proofs/GoldbachChowlaTypicalSplit.lean) 严格证明了三条核心归约定理（所有 6 条命题文本与 `research/gaps.json` 逐字一致，`#print axioms` 仅含标准三公理 `[propext, Classical.choice, Quot.sound]`）：
  1. `GoldbachChowlaTypicalSplit.typeII_bilinear_of_major_minor : MajorArcBilinear → MinorArcDeterminant → ReflectedTypeIIBilinear`
     - 内置构造光滑二进单位分解 $\eta$ 与偶数光滑窗 $\psi$（`HasContDiffBump ℝ`）、抽取 $3$-间隔活性子集 $J' \subseteq J$、剔除 $\gcd(m,H) > 1$ 与活性素数平方 $p^2 \mid (H-mr)$、执行二进 + $K$-子盒剖分（证明每条斜线至多 $5$ 个边界盒），再经 Ramaré 抽取与 Cauchy–Schwarz 闭合至 $S_Y \le \|S_Y - S_Y^{\mathrm{maj}}\| + \|S_Y^{\mathrm{maj}}\|$。
  2. `GoldbachChowlaTypicalSplit.typical_moebius_of_split : ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalMoebiusCancellation`
     - 内置 Chebyshev 素数倒数和界、有限 Euler 积 Rankin 光滑尾截断（$z = \exp(L^{3/4})$）、光滑–粗糙 Vaughan 恒等式、`b = true` 例外掩码仅依赖 $z$-光滑部的关键观察（所有段素数 $p \le \exp(L^{1/2-\varepsilon/8}) < z$）与 $3k$-模式分解。
  3. `GoldbachChowlaTypicalSplit.typical_liouville_of_split : ReflectedTypeICancellation → ReflectedTypeIIBilinear → TypicalLiouvilleCancellation`
     - 先剔除粗糙部非无平方项（$O(H/z)$ 误差）将 $\lambda(n)$ 精确分解为 $\lambda(\mathrm{smooth}_z(n)) \cdot \mu(\mathrm{rough}_z(n))$，再复用同一光滑–粗糙 Vaughan 与 $3k$-模式分解同时覆盖 `b = false` 与 `b = true`。
- **完整端到端剩余叶节点（3 个独立分析攻关点，连同已提交的 `L-goldbach-chowla-major-arc-rough-moebius`）**：
  1. `L-goldbach-chowla-reflected-type-i-cancellation`（无条件粗筛 + BV / Murty–Vatwani 2018 命题 3）；
  2. `L-goldbach-chowla-major-arc-bilinear-form`（Option-2 mod-$H$ Parseval + 正交 $g$-拆分 + Gram 对偶，消费 `L-goldbach-chowla-major-arc-rough-moebius`）；
  3. `L-goldbach-chowla-minor-arc-determinant-form`（指数 $H$ 子格 $\Lambda_\alpha$ 块插值 + Lichtman §9–11 碰撞秩收缩，直接导入已核验 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`）。
  - 一旦上述叶节点与 `L-goldbach-chowla-major-arc-rough-moebius` 闭合，经本 PR 的 `GoldbachChowlaTypicalSplit.lean` + Stage-1 的 `GoldbachChowlaSplit.lean` 即可**纯机械零 `sorry` 直接闭合** `L-goldbach-binary-chowla-moebius` 与 `L-goldbach-binary-chowla-liouville` 两个单点二元哥德巴赫–Chowla 目标！
