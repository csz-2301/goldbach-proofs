# 圆法六格的固定目标拆分 / Fixed-target cuts for the six Type-II cells

这批拆题沿用研究台的六个冻结声明。Lean 把每组列出的待证输入接回对应父题，B23 的短步长直接由已核验定理支付。父题仍采用原宽弧补集、原 Vaughan 权和同一个偶数目标。B33 始终使用实部的下侧界。

The Lean certificates recover all six frozen statements from the proposed inputs. They retain the original deep-arc mask, Vaughan weights and even target. B23 reuses the verified short-step bound. Both B33 inputs are signed lower bounds.

## 拆题和已核验的接回 / Proposed inputs and checked recovery

| 格子 | 待证输入 | Lean 接回 |
| --- | --- | --- |
| B11 | 长因子距离不超过 \(\lfloor n^{23/32}\rfloor\) 的完整深弧项及其严格补集 | 用同一个有符号核按长因子划分。近端全圆和与同端宽弧修正均留在近端输入。 |
| B12 | 二次 Vaughan 混合项和双余项 | 逐个长因子使用二次 Vaughan 恒等式。左侧主项配原右侧权，左侧余项分别配右侧主项及余项，合计恰为原积分。 |
| B13 | 原非整除进程余项的内区和外区 | 使用已核验的 [双侧 Vaughan 归约](https://www.goldbach.tech/?lemma=L-goldbach-b13-bilateral-vaughan-reduction) 和 [非整除余数归约](https://www.goldbach.tech/?lemma=L-goldbach-b13-nondividing-residue-reduction)，再加回两对原内外和。 |
| B22 | 短因子尺度比不超过 \(\exp((1+\log n)^{3/50})\) 的项及其严格补集 | 直接划分原深弧的加权和。另核验大素数精确加和的同一划分，并在显式的中央弧节省前提下接回冻结命题。精确和的同尺度区内可以再扣除已控制的试验窗。 |
| B23 | \(d\ell>\lfloor n^{1/16}\rfloor\lfloor n^{111/256}\rfloor\) 的长步长 | 短步长来自 [站方定理](https://www.goldbach.tech/?lemma=L-goldbach-frontier-type2-b2-b3-short-step)。使用原短 Möbius 权的互补除子恒等式恢复第三带。 |
| B33 | 小标记区和其补集的两份单侧下界。小标记区是一侧长因子至多 \(\lfloor n^{7/16}\rfloor\)，或两侧均至多 \(\lfloor n^{59/128}\rfloor\) | 两份下界各分配一半误差，同一目标相加。原 \(\operatorname{Re}J_{33}\) 的单侧结论逐字核验。 |

每个输入的冻结候选公式在同名 v1 变更集和任务目录中。变更集中的接回节点对应 [CatalogueInterface.lean](CircleFixedTarget/CatalogueInterface.lean) 的桥接定理。接回节点随 PR 附证明证书，任务目录登记 11 条待证解析输入。 [六格路线中文入口](https://www.goldbach.tech/?lang=zh#route=frontier-type2-dyadic-matrix) · [English route](https://www.goldbach.tech/?lang=en#route=frontier-type2-dyadic-matrix)

## 局部推导的覆盖范围 / Scope of the checked local work

- **六格共用。** [Kernel.lean](CircleFixedTarget/Kernel.lean) 把积分拆成原加数、原短因子和短 Möbius 除子上的有限乘积和。核保留 \(ap+b\ell-n\) 的频率，因此全圆主项和相应宽弧修正可在同一分块上追踪。 [Splits.lean](CircleFixedTarget/Splits.lean) 核验拆分。其中 B12 的第二次 Vaughan 等式在算术函数卷积环中证明。
- **B11、B13 和 B23。** 近比例整点计数复用了原 B22 的本原等差方向。低逆元频率及超过当前 B23 截点的纸面估计仍依赖解析输入。 [Pascadi，推论 4.8–4.9](https://arxiv.org/html/2611.34917v1#S4) · [B13 证书](CircleFixedTarget/B13Residue.lean) · [B23 证书](CircleFixedTarget/B23Trusted.lean)
- **B22 的两倍素数试验。** [LocalEstimates.lean](CircleFixedTarget/LocalEstimates.lean) 核验共同因子只能是 1 或 2、原符号素数行的权重预算、加权 Cauchy–Schwarz 的两个指数恒等式，以及长素因子超过模型截点时的 Möbius 消去。纸面上界为 \(O(n(\log n)^{-2\delta}(\log\log n)^C)\)，其中 \(\delta=0.08607133\ldots\)。Lean 的窗口预算定理把均匀 Selberg 行上界列为显式前提。该指数所用的加权短 Möbius 二阶矩及支持估计仍属解析输入。完整的深弧任务仍覆盖一般偶数，试验窗只处理两倍素数目标的全圆素数和。 [短 Möbius 支持](https://arxiv.org/pdf/1606.06781)
- **B22 的三因子进程。** Lean 核对两种因子分组相接的开区间 \(5/24<\lambda<61/288\)，并核验截点 Möbius 模型在较小余因子完全落入截点时消去。纸面上在右侧小素因子约 \(n^{0.21}\) 的窗口把左截点从约 \(n^{1/6}\) 提到 \(n^{5/24}\)。这个提高还要用到 Jain 的有权进程、深筛代换和一致的小导子均值。 [Jain 命题 3](https://arxiv.org/pdf/2611.21136#page=7)
- **B33。** 低标记区的纸面能量和局部单位类十阶矩都还缺解析形式化。Lean 核对局部十阶传递的指数预算 \(1/2+(3/5)\alpha+(2/5)\beta\le1999/2000\)。原任务的其余尺度维持有符号求和。 [Bettin–Chandee](https://arxiv.org/abs/1502.00769)
- **B22 的整数标架。** [B22Determinant.lean](CircleFixedTarget/B22Determinant.lean) 用 Bézout 完成两列本原向量。在物理范围 \(0<sp+tr<2N\) 内，精确目标 \(sp+tr=N\) 等价于相对标架属于 \(\Gamma_0(N)\)。从自守核得到足够小的素数行参考能量仍需解析估计。
- **B22 此前的 Lean 研究。** 本检查点附上原有固定目标、窗口能量、本原进程、Poisson、Ramanujan、零频 Möbius、Fricke 代数和密度指数模块及其两个外弧依赖。 [B22Exact.lean](CircleFixedTarget/B22Exact.lean) 使用其中的全圆素数对恒等式，并把仍须给出的中央弧界放在单独前提上。

纸面推导曾用项目的 Dirichlet GRH 输入处理部分圆法解析删减。B22 的标记删减、高导子截断以及无条件粗合数代换的解析误差仍记在原研究笔记中。六条主接回定理直接消费冻结深弧对应的待证估计，因此无需 GRH 前提。查找已有局部结果可对照 [B11 第一格的已验拆法](https://www.goldbach.tech/?lemma=L-goldbach-frontier-type2-b1-b1)、[B22 近素数对估计](https://www.goldbach.tech/?lemma=L-goldbach-type2-b22-intermediate-prime-gap) 和 [B33 异包余项](https://www.goldbach.tech/?lemma=L-goldbach-cut-d4cbb1f294e0c1120a7e7eb9)。

## 复现 / Replay

~~~sh
cd lean
lake exe cache get
cd ..
python research/checkpoint/circle-fixed-target/replay.py
python research/checkpoint/circle-fixed-target/verify_plans.py
python research/build_catalogue.py
~~~

固定工具链为 Lean 4.36.0，Mathlib 固定在仓库清单的版本。复现脚本串行编译，并把检查点产物放在 lean/.lake/circle-fixed-target/。[Audit.lean](CircleFixedTarget/Audit.lean) 和 [AuditB22.lean](CircleFixedTarget/AuditB22.lean) 输出公理依赖。复现脚本最后从六份变更集逐字读取桥接类型，让 Lean 检查对应证明。可给 verify_plans.py 传入 --snapshot FILE，核对六个父题的在线哈希、开放状态、候选题面和无环依赖。
