# 单点反射 $H$-进次弧行列式差三阶段拆题说明 / Stage-3 Split Note for $H$-adic Minor-Arc Determinant Form

*核验与文献检索日期：2026-12-05。配套公开预印本、数值核验与结构形式化仓库（Apache-2.0）：[Visio-Vanitas/goldbach-chowla](https://github.com/Visio-Vanitas/goldbach-chowla)。延续 Stage-1 PR `#8110`（[goldbach-chowla-single-point-split.md](goldbach-chowla-single-point-split.md)）与 Stage-2 PR `#8136`（[goldbach-chowla-typical-split.md](goldbach-chowla-typical-split.md)）。*

## 1. 现状与拆解动机 / Motivation

在 Stage-2（`#8136`）将单点反射典型 Möbius/Liouville 消去零 `sorry` 拆解为反射粗筛 Type I、纤维锁死主弧双线性核 $S_Y^{\mathrm{maj}}$ 与 **$H$-进纤维锁死次弧行列式差** `L-goldbach-chowla-minor-arc-determinant-form` 之后，后者仍是整个单点哥德巴赫–Chowla 路线中最厚重的单体分析目标——它把四套不同风格的未形式化现代解析数论文献引擎打包在一题之内：

1. **次弧前期组装与二进纤维双射**（非互素对与退化对角剔除、Chebyshev–Mertens 素数倒数段界、Lichtman `arXiv:2611.28392v1` 引理 9.3 的无平方列表展开、唯一 $c$ 纤维折叠、块对角 Hermitian $2^m$ 阶谱 Hölder，以及行列式 $-H$ 纤维子格的 $R$-无关确定性计数 $\max_\alpha |\Lambda_\alpha^* \cap B_D| \le 1040\,DY$）；
2. **纤维坏状态剔除**（Lichtman 引理 9.4 升级至 $\bigcup_\alpha \Lambda_\alpha^*$）；
3. **跨纤维算术 $2R$ 阶矩向剪切盒相对矩的传递**（Lichtman 命题 10.2 升级至行列式 $-H$ 简约基 $\widetilde{G}_H$ 诱导的 $H$-剪切盒）；
4. **剪切盒无链接单步算子范数与相对碰撞秩 $2R$ 阶矩收缩**（Lichtman `(11.9)–(11.11)` + LWW `arXiv:2610.20242v2` §4.4 + Lichtman 命题 9.6 & §11 + OpenAI 2026 *Poisson–Dirichlet* 升级至 $H$-互素素数段与 $H$-剪切盒）。

本 Stage-3 拆题将第 1 层的全部组合、测度、Fourier 正交、双射与谱 Hölder 组装在纯 Mathlib（Lean `v4.36.0`）中**零 `sorry`、零警告形式化**于 [GoldbachChowlaMinorSplit.lean](../reference-proofs/GoldbachChowlaMinorSplit.lean)，同时将第 2–4 层拆为 **4 个严格强于公开文献原定理、可高度并行攻关的细粒度社区任务**（且保持 `L-goldbach-chowla-minor-arc-determinant-form` 冻结声明及 SHA-256 `5a6edea956711a90b54d406a7aeaae1881d1fd4d304c71abfa3158559fbcacb5` 完全不变）。

## 2. 逐题双标准审核与参考文献表 / Task Audit Table (2026-12-05)

| 任务 ID | 类别 | 严格强于哪条公开定理（附精确链接）？ | 上游依赖与证明切入口 | 参考文献 | 去向 |
|---|---|---|---|---|---|
| `L-goldbach-chowla-hadic-bad-state-removal` | `lemma` | 严强于 Lichtman ([arXiv:2611.28392v1 Lemma 9.4](https://arxiv.org/html/2611.28392v1#S9.Thmlemma4))：后者仅处理 $H=1$ 幺模行列式 $1$ 格；此处升级为全部 $H$ 条行列式 $-H$ 纤维子格 $\bigcup_\alpha \Lambda_\alpha^*$ 与 $H$-互素活性素数段 $P_j$（对素数阶乘一致）。 | 直接导入已核验 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`，由 $r_{\mathrm{fib}}(\alpha,v)$ 等分布估计 Diophantine 与 `badT` 坏状态测度，再施 Schur / Cauchy–Schwarz。 | [Lichtman Lemma 9.4](https://arxiv.org/html/2611.28392v1#S9.Thmlemma4), [LWW Lemma A.1](https://arxiv.org/html/2610.20242v2#A1.Thmlemma1) | 新增 |
| `L-goldbach-chowla-hadic-moment-transfer` | `target` | 严强于 Lichtman ([arXiv:2611.28392v1 Prop. 10.2](https://arxiv.org/html/2611.28392v1#S10.Thmtheorem2))：后者仅在 $H=1$ 幺模无剪切盒上应用 LWW 引理 A.1；此处升级至 $\bigcup_\alpha \Lambda_\alpha^*$ 上由简约基 $\widetilde{G}_H$（$\det\widetilde{G}_H=-H$）诱导的 $H$-剪切盒 $1 \le t_0(w_1+\tilde{r}w_2) - \frac{H}{DYMN_0 s} w_2 \le 2$。 | 直接导入已核验 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`，展开 $2R$ 步闭路径为相对坐标 $w_j \in [-W_{\mathrm{bound}}, W_{\mathrm{bound}}]^2$，验证 $S \le H^{1/10000}$ 且 $\gcd(S,H)=1$ 后做三维立方体平均。 | [Lichtman Prop. 10.2](https://arxiv.org/html/2611.28392v1#S10.Thmtheorem2), [LWW Lemma A.1](https://arxiv.org/html/2610.20242v2#A1.Thmlemma1) | 新增 |
| `L-goldbach-chowla-relative-unlinked-operator-norm` | `lemma` | 严强于 Lichtman ([arXiv:2611.28392v1 §11 (11.9)–(11.11)](https://arxiv.org/html/2611.28392v1#S11)) 与 LWW ([arXiv:2610.20242v2 §4.4](https://arxiv.org/html/2610.20242v2#S4.SS4))：后者仅处理 $H=1$ 无剪切盒与全体素数段；此处升级至 $H$-互素素数段 $P_j$ 与剪切系数 $H/(DYMN_0 s) \le 1/(Ds)$ 的剪切盒 $W_{\mathrm{good}}$。 | **完全无条件、无上游依赖**（立即可并行认领）：展开次弧积分与 $\psi$ 的 Fourier 反演，沿 $d \mid (w_1 v_{d,2} - w_2 v_{d,1})$ 结合 `distInt > Y^(-7/10)` 与大筛法 / Montgomery–Vaughan 在 $A_d$ 上收割 $L^{-A_0}+Y^{-1/10}$ 算子范数。 | [Lichtman §11](https://arxiv.org/html/2611.28392v1#S11), [LWW §4.4](https://arxiv.org/html/2610.20242v2#S4.SS4) | 新增 |
| `L-goldbach-chowla-relative-moment-contraction` | `target` | 严强于 Lichtman ([Prop. 9.6 & §11](https://arxiv.org/html/2611.28392v1#S9.Thmtheorem6)) 与 OpenAI (2026, [Poisson–Dirichlet](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf))：将固定移位 $H=1$ 碰撞秩矩收缩升级至 $H$-剪切盒 $W_{\mathrm{box}}$ 与 $H$-互素素数段 $P_j$（对素数阶乘一致）。 | **完全无条件**；消费 `L-goldbach-chowla-relative-unlinked-operator-norm`，按碰撞秩分层压制 linked 步（`badT` 测度 $\le \exp(-\lambda_*/4)$）并收割 unlinked 步算子范数，取大 $A_0, k$ 闭合 $\|M_R\| \le C L^{-2R E_0}$。 | [Lichtman Prop. 9.6 & §11](https://arxiv.org/html/2611.28392v1#S9.Thmtheorem6), [OpenAI PD 2026](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf) | 新增 |

## 3. 零 `sorry` 机检核验的 Stage-3 归约 / Mechanically Verified Reduction

- **参考证明文件**：[GoldbachChowlaMinorSplit.lean](../reference-proofs/GoldbachChowlaMinorSplit.lean)（纯 Mathlib，Lean `v4.36.0`，零 `sorry`、零警告、`#print axioms` 严格为 `[propext, Classical.choice, Quot.sound]`）：
  - 主定理：`GoldbachChowlaMinorSplit.minor_arc_determinant_of_split : HadicBadStateRemoval → HadicMomentTransfer → RelativeMomentContraction → MinorArcDeterminant`
  - 核心形式化组件：
    1. **Chebyshev–Mertens 素数段界与列表倒数和上界**（`sum_inv_primes_exp_interval_le`, `sum_inv_primes_exp_interval_ge`, `Vj_bounds`, `prodCard_sum_inv_le`）；
    2. **精确主/次弧拆分、Fourier 正交与共轭对称**（`fourier_orthogonality_Icc`, `major_arc_measurable_and_vol`, `exact_arc_split_coprime`, `H_min_conj_symm`）；
    3. **五重互素剔除与退化对角界**（`excision_and_abs_bound`：同时剔除 $\neg(a\perp b), \neg(b\perp s), \neg(a\perp n), \neg(m\perp s), \neg(r\perp n)$，并借助 $m,r$ 的 $z$-粗糙性将 $\neg(m\perp s), \neg(r\perp n)$ 强制压至 $bmn=ars$ 对角线）；
    4. **Lichtman 引理 9.3 二进双射分解**（`primeList_union_bound`, `inFiber_gcd_iff_coprime`, `bijection_pairT_single_scale`, `lemma93_dyadic_sum_bound`）；
    5. **唯一 $c$ 纤维折叠、块对角 Hermitian $2^m$ 谱 Hölder 与确定性纤维盒计数**（`unique_c_in_fiber_of_rough`, `hermitian_spectral_holder_pow2`, `fiber_box_card_le` 证 $\max_\alpha |\Lambda_\alpha^* \cap B_D| \le 1040\,DY$, `sum_normSqF_le`, `pairA_D_le_of_TR`）；
    6. **三维平均界与参数闭合**（`norm_avgM_le`, `exists_H_aux`, 选取 $E_0 = A_Q + 2C_\beta + 2$ 与 $E_{\mathrm{bad}} = A_Q + 2$，由 $(DY)^{1/(2R)} \le e^9$、$|\mathrm{DyadicR}| \le L$、$V^2 \le L$ 精确闭合至 $\|S_Y - S_Y^{\mathrm{maj}}\| \le C (MN_0)Y/L^{A_Q}$）。
- **与上游 Stage-1 / Stage-2 归约无缝衔接**：Stage-1 的 3 个基础瓶颈（`ChowlaReflectedExceptionalPairs`、`ChowlaHadicFiberEquidistribution` 与 `ChowlaMajorArcRoughMoebius`）均已获社区核验入库；一旦 Stage-2 的反射 Type I 与主弧双线性核、以及本 Stage-3 的 4 个次弧精细叶节点全部闭合，经 `GoldbachChowlaMinorSplit.lean` → `GoldbachChowlaTypicalSplit.lean` → `GoldbachChowlaSplit.lean` 三段零 `sorry` 链条即可直接机械闭合单点二元哥德巴赫–Chowla 目标 `L-goldbach-binary-chowla-moebius` 与 `L-goldbach-binary-chowla-liouville`。
