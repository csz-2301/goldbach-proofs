# 勒让德猜想分站开题审核

取 $I_n=(n^2,n^2+2n]\cap\mathbb N$，$B=(n+1)^2-1$，$\Omega$ 按重数计。站点收录题面可由 Mathlib 表达，证明可调用已核验模块。对标使用 2026-12-04 可核对的论文与 Lean 声明。下文的预算均为待证目标。[研究笔记](../勒让德猜想.md) · [分站](https://www.goldbach.tech/problems/legendre/?lang=zh) · [变更集](../change-sets/legendre-opening.json)

## 文献基线

- Campbell 的 arXiv v2 定理 1.1 证明每对相邻平方之间有 $\Omega\le3$ 的整数。引理 2.1 给 $n^2\le10^{31}$ 时的 $\Omega\le2$。论文首页同时援引 Chen 1975 年《On the Distribution of Almost Primes in an Interval》，第 611–627 页，说明充分大的平方窗已有 $\Omega\le2$。所以开题要么加强到素数，要么给出能接上 Campbell 有限区段的**明确阈值**及粗筛定量质量。Sorenson–Webster 的有限核验提供素数见证的计算基线。[Campbell，定理 1.1、引理 2.1、命题 3.5](https://arxiv.org/abs/2603.10356v2) · [Dudek–Johnston，定理 1.2 和引言](https://arxiv.org/abs/2501.18048)
- Baker–Harman–Pintz 的素数间隙定理给 $x^{0.525}$ 量级。Dudek–Grenié–Molteni 的定理 1.1 在 RH 下给长度 $O(\sqrt x\log x)$，附录 A 给带相位零点和的消去。两者代入 $x=n^2$ 后的窗口都宽于 $I_n$。Matomäki–Radziwiłł 定理 1 在移动短窗上控制乘法函数偏差，允许起点例外。它没有给这里指定的粗筛样本和逐平方起点预算。[Baker–Harman–Pintz](https://doi.org/10.1112/plms/83.3.532) · [Dudek–Grenié–Molteni，arXiv v2](https://arxiv.org/abs/1503.05403v2) · [Matomäki–Radziwiłł，arXiv](https://arxiv.org/abs/1501.04585)
- Helfgott 的主弧分析保留靠近有理点的复指数和信息。将它用于单素数平方窗时，须控制相位 $e(-n^2t)$ 和长度 $2n$ 的核。上游 GRH 的 `eventually_primeRemainder_le_rpow` 则处理**单点**余项。两种输入与题单中的联合取值条件分别对标。[Helfgott](https://arxiv.org/abs/1305.2897) · [三元哥德巴赫圆法总论](https://arxiv.org/abs/1312.7748) · [上游单点余项](../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean)

## 蓝队题面

表中 ID 均接在 `L-legendre-` 后面。正性归约给出的渐近阈值需要有效化，并由有限证书覆盖先前的窗口。

| ID | 比较、切入口和下游余量 |
| --- | --- |
| `endpoint` | 与 Campbell 定理 1.1 使用同一全称范围。素数见证本身给 $\Omega=1$，从而恢复其 $\Omega\le3$。成功后覆盖全部 $n\ge1$。 |
| `rh-central-zero-band` | 使用 Dudek–Grenié–Molteni 附录 A 和迁移三角显式公式。将中段切到 $n/\log^2n<\lvert\gamma\rvert\le n$，只求带符号实部 $\le1/2$。相位必须以实际 $n$ 取样。 |
| `rh-upper-zero-band` | 同一归一化，在 $n<\lvert\gamma\rvert\le n\log^2n$ 求实部 $\le1/4$。倒平方尾界先消去更高零点，留下加权分块消去。两题在同一阈值以后的总亏损至多 $3/4$，替换了该平方尺度上的 $O(\log n)$ 绝对值预算。 |
| `quadratic-split-mass` | 用特征正交和 $\zeta_{\mathbb Q(\sqrt5)}=\zeta L(\cdot,\chi_5)$。目标是 GRH 下在同一平方窗给分裂的两类至少 $n/2$，蕴含真实素数正性。惰性素理想范数为平方，已排除。通用 GRH 剩余类误差不能直接给这个长度的正下界。 |
| `circle-central-gain` | 保留截到 $2n^2$ 的素数和与平方窗核，试从平滑显式近似恢复 $\lvert t\rvert\le1/n$ 的有符号下界 $3n/2$。 |
| `circle-peripheral-loss` | 将其余部分的合计亏损压到 $n$。可按小分母距离分层，再用 Vaughan 分解控制有负相位的贡献。两个界用同一积分，正交性给 $n/2$ 素数对数质量。三元主次弧结论控制三因子乘积，不能代入这两个单因子估计。 |
| `richert-weight-floor` | 在 Campbell 的加权筛骨架上固定 $z=n^{1/4}$、$y=\sqrt B$，重数计权。争取 $W\ge4n/(3\log n)$。用与两个污染上界相同的窗口、筛限和标记权。 |
| `richert-small-factor-cap` | $z\le q\le\sqrt n$ 的半素数正权上界为 $3n/(8\log n)$。在长度 $2n/q$ 的商区间联合处理误差。 |
| `richert-large-factor-cap` | $\sqrt n<q\le n$ 的预算为 $7n/(8\log n)$。靠近 $q=n$ 时采用双素数计数或沿双曲线切换。与上面两题相加后 $W-C\ge n/(12\log n)$。这组预算扣除半素数以后仍为正，强化了加权筛仅保证三几乎素数的输出。 |
| `rough-two-almost-primes` | 按 Chen 的充分大结果和 Campbell 引理 2.1 对标。新要求是从 $10^{15}$ 起逐窗给最小素因子至少 $n^{1/4}$ 的二几乎素数 $\gg n/\log n$。该阈值在 Campbell 的有限覆盖内，成功即把 $\Omega\le2$ 推到全部窗口。 |
| `liouville-rough2-sign-gap` | 普通 Liouville 的逐窗上界改为 $7M/8$。与上题共用一个集合，恒等式 $2A_1=M-F(-1)$ 给 $A_1\ge M/16$。可在同一 Buchstab 分解中保留奇偶差。 |
| `liouville-rough4-parity` | 在 $P^-\ge(n+1)^{2/5}$ 上，仅需普通符号和 $F(-1)\le M/3$。可用容斥拆短和，再按最小素因子切换大除数。 |
| `liouville-rough4-imaginary` | 只需 $\operatorname{Im}F(i)\ge-M/4$，把负项定位在 $\Omega=3$。与上一题合并得 $4A_1\ge M/6$。下筛 $s=9/4$ 保证 $M\gg n/\log n$。Matomäki–Radziwiłł 的平均结论和仓库的平移素数 Liouville 结论没有这个逐窗、粗筛和频率范围。 |
| `liouville-rough3-cubic` | 改在 Kuhn 的 $P^-\ge n^{1/4},\,\Omega\le3$ 集合上尝试三次根。要求 $\lvert F(\omega)\rvert<M/2$，余量可以趋零。该严格界排除空窗达到的精确投影 $-M/2$。 |
| `theta-three-cutoff-deficit` | 上游单点界在三个截点各自取绝对值得不到联合余量。用共同阶 $Y=(n(n+1))^2$，两组整数权分别为 $b$ 重复 $n$ 次、$a$ 重复 $n+1$ 次，以及 $c$ 重复 $2n+1$ 次。先实现同级的局部系数，再核对 Rallis、seesaw 的相对相位和同格余体积误差。冻结题面给固定 $q,d$ 的一侧联合余项界。正余量超过 $o(1)$ 的相对真幂质量后，即得该扭曲类的逐窗素数。 |

三种 Liouville 样本都按重数计素因子。普通符号和四次根虚部的合并，以及渐近见证与有限首段的衔接，可以直接复用 [Lean 归约](../reference-proofs/LegendreOpening.lean)。三次根的一步投影、三截点差分公式、已知下筛函数和平方之间的高次真幂扣除用作提示。

## 红队 A 题面

- `red-a-exact-divisor-model`。标准线性筛下函数在 $s\le2$ 消失。新检验要求在实际整数上构造同一组 $[0,2]$ 权，素数权为零，在 $d\le(n+1)^{2/5}$ 对每个 $d$ 匹配**精确**计数，同时保留粗三几乎素数的定量下界。可设 $d=1$ 先算总容量，再向粗合数搬移质量并检查其余模数。[下筛函数](../../lean/Migrated/lixiang90/AnalyticNumberTheory-Lean/AnalyticNumberTheory/SieveMethods/LinearSieveFunctions.lean)
- `red-a-major-arc-model`。模长相同的两个单项式可以给不同窗口质量。新模型在窗口两侧各 $4n$ 的范围内调整非负系数，同时保留所有 $q\le\log^2n$、所有剩余类的一阶矩及总质量，并在弧内保留复近似。可检验精确矩条件的对偶约束，随后用二阶 Taylor 界控制近弧误差。[主弧分析](https://arxiv.org/abs/1305.2897)
- `red-a-theta-remainder-model`。仅有连续函数的三点插值也能模拟零窗。新模型的权乘到**实际** von Mangoldt 支撑上。一个全局乘数在无界列的平方窗取零，且对每对固定 $q,d$ 的余项扰动至多 $O_{q,d}(x^{-3/4})$。在 Dirichlet GRH 下可尝试长度 $n^{5/4}$ 的不交缓冲区，逐步扩大共同模数，在每个剩余类同时守恒总量和倒数矩。题面检验上游单点余项的数据，真正的提升还涉及 Rallis 配对和同格指数。[单点余项](../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean)

要用一个模型检验方法的联合能力，还需让筛法、傅里叶和提升路线使用同一批系数，并加入完整的带符号配对约束。这是上述模型之后的共同可行性问题。

## 红队 B 题面

- `red-b-circle-band-loss`。总量为零已由 Fourier 正交给出。新估计要求在宽度 $n^{-1}$ 与 $n^{-3/2}$ 的两种 Fejér 投影之间定位至少 $n$ 的亏损。较长的整数尺度可用短区间素数定理校准。较短尺度的窗外泄漏必须在同一窗上估计。[Helfgott](https://arxiv.org/abs/1312.7748)
- `red-b-rough-factor-2`、`red-b-rough-factor-3`。Campbell 只确保至少一个幸存数。新题分别要求在真正空窗里找到 $\gg n/\log n$ 的中段粗半素数和更粗的三因子数。两个下界一起排除只有一个 Liouville 符号承担全部质量的计数剖面。三次根投影仍须饱和。可用 Richert 和 Buchstab 的分段权寻找两种质量来源，再把较小的下界常数用于同一窗。[Campbell，定理 1.1](https://arxiv.org/abs/2603.10356v2)
- `red-b-theta-large-moduli`。对每个 $r\in[n,2n]$ 的素数令 $q=18480r$，比较一切允许的 $d$。若某个 $d$ 的余项没有精确饱和，必有窗内真素数幂 $p^k$ 使 $r\mid p^k-1$。逐 $k$ 至多计一个底数，每个 $p^k-1$ 只有常数个这样的 $r$，给 $O(\log n)$。目标为 $O(\sqrt{\log n})$，可尝试改进同一平方窗的高次幂计数。这个结果会减少带模数族的精确饱和测试中须另外处理的模数。[三截点恒等式](../勒让德猜想.md#三个截点如何留下一个平方窗)
- `red-b-rh-exception-count`。Selberg 的 RH 二阶短区间界 $\int_X^{2X}\lvert\psi(x+h)-\psi(x)-h\rvert^2dx\ll Xh\log^2X$ 在 $h\asymp\sqrt X$ 时支持 $O(\log^2 M)$ 的二进块计数。每个空平方窗能取长 $\asymp M$ 的一段起点，其 $h$ 窗只含真素数幂，亏损 $\asymp M$。试用实际平方起点的零点相位，将计数改进为 $O(\log M)$。所得界仍允许无界的稀疏异常列。[Bazzanella 的条件例外集研究](https://doi.org/10.7169/facm/1323705816)

Liouville 致盲的共同条件是 $F'_{I_n}(0)=0$。所有参数和粗筛子集都要由同一个真实整数因子计数产生。这个系数恒等式用于把红队 B 的估计接回蓝队的正性判据。
