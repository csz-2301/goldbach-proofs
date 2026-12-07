# 临界负矩与莫比乌斯和（`neg-moments`）开题审核 / Opening Review

## 1. 研究目标与文献对标（超越前人结果）

本分站面向临界线附近 $L$-函数负矩及其对莫比乌斯/刘维尔和函数的应用，上游配套仓库为 [Visio-Vanitas/neg-moments-grh](https://github.com/Visio-Vanitas/neg-moments-grh)（Apache-2.0，锁定 `leanprover/lean4:v4.36.0` 与 Mathlib `fc4f59e5`，已零 `sorry` 形式化 49 个文件 / 213 条核心代数、组合、Schur 行界、欧拉除子权与曲围道障碍定理）。

| 主目标任务 ID | 论文定理 | 本站目标界 | 对标前人已发表文献与改进 |
| --- | --- | --- | --- |
| `L-neg-moments-critical-endpoint-zeta-moment` | Theorem 1.1(i) | RH 下 $I_{-1/2}(\eta,T)\asymp_c \eta^{-1/4}$（$c/\log T\le\eta\le 1/4$） | 补全 Bui–Florea–Heycock (2026) Theorem 1.2 在临界端点 $k=1/2$ 处未闭合的精确量级 |
| `L-neg-moments-critical-endpoint-dirichlet-moment` | Theorem 1.2(i) | Dirichlet GRH 下 $\mathbb{E}_{\mathcal{F}(Q)}|L(1/2+\eta+it,\chi)|^{-2k}\ll \eta^{-k^2}$（$0<k\le 1$） | 在二进全导子族上推进至 $2:1$ 大筛临界端点 $k=1$（负二阶矩 $O_c(\log Q)$），复用站内已验 `SharpMultiplicativeLargeSieve` |
| `L-neg-moments-mertens-liouville-rh-closure` | Theorem 1.3 | RH 下 $|M(x)|,|L(x)|\ll \sqrt{x}\exp(C\sqrt{\log x}/\log\log x)$ | 超越 Balazard–de Roton (2010) 的 $\sqrt{X}(\log X)^{5/2+\varepsilon}$，并在指数中比 BFH (2026) 节省 $\sqrt{\log X}$ 因子 |
| `L-neg-moments-ap-all-moduli-grh-closure` | Theorem 1.5 | Dirichlet GRH 下全模数 $q\ge x^\delta$ 的 $O_\delta(\sqrt{x}(\log x)^{5/4})$ 与全谱过渡 | 超越 Halupczok–Suger (2013) 与 Ye (2014)，消除全部合数模上的 $\log\log q$ 损失并给出亚多项式过渡 |
| `L-neg-moments-bdh-uncentered-variance-closure` | Theorem 1.6 | Dirichlet GRH 下 $V_g(x;x^\delta)\ll_\delta Qx\exp(C_\delta X^{1/2-\delta}/\log X)$ | 在 $0<\delta<1/2$ 上给出尖锐截断无中心 BDH 方差的连续超临界指数压缩 |
| `L-neg-moments-expsum-uniform-grh-closure` | Theorem 1.7 | Dirichlet GRH 下 $\sup_\alpha|T_g(x,\alpha)|\ll x^{3/4}(\log x)^{3/4}$ | 超越 Baker–Harman (1991) 的 $x^{3/4+\varepsilon}$，将 $x^\varepsilon$ 精确压缩为 $(\log x)^{3/4}$ |

## 2. 四条路线与 24 道纯 Mathlib 任务

全部 24 条冻结命题均仅使用 Mathlib 记号、不含任何自定义 `def`/`structure`，并通过 `research/check-statement-scope.lean` 与 `set_option autoImplicit false` 逐条类型检查。

- **路线 1 `01-unconditional-analytic-core`（9 题，全部无条件并发）**：消除上游 `EulerMaclaurinInputs`、`PrimitiveGramInputs`、`NormalizedGramOperatorInputs`、`HybridFejerIdentityInputs` 四个无条件解析接口，并补齐 Beurling–Selberg 优控、平方/任意次幂欧拉除子权、有理弧扭曲权、非本原高斯和 GCD 分层、短窗停止树块代数与 BDH $m=q/l$ 分组重排。
- **路线 2 `02-guinand-weil-explicit`（4 题，含 1 题无条件）**：广义莫比乌斯截断 Perron 公式（无条件，使用绝对收敛级数规避 `Complex.cpow` 支割问题），以及 RH/GRH 下 $\zeta(s)$ 与非主本原 $L(s,\chi)$ 的精确首项系数 1 的 Guinand–Weil 显式不等式。
- **路线 3 `03-stopping-tree-moments`（5 题，含 1 题无条件）**：二分停止树倾斜 Hoeffding 矩界（无条件）、单线负矩、单模数无密度损失混合负矩，以及临界端点 $k=1/2$（RH）和全导子 $k=1$（GRH）两大目标。
- **路线 4 `04-perron-ap-expsums`（6 题，含 1 题无条件）**：振荡 Mellin 核衰减（无条件，使用 `ContDiff ℝ 2` 避开 Mathlib `ContDiff ℝ ⊤` 解析陷阱）、无权 $\zeta$ 移位好高度，以及 Mertens/Liouville、全模数 AP、BDH 方差、一致指数和四大目标闭合。

## 3. 已验证社区模块复用与 GRH 约定

- 全站已验模块复用：
  - `Conjectures.Goldbach.SharpMultiplicativeLargeSieve`（已证无损乘法大筛 $(L+Q^2)\sum|a_n|^2$，直接注入 `L-neg-moments-critical-endpoint-dirichlet-moment` 与 `L-neg-moments-bdh-uncentered-variance-closure`）；
  - `Conjectures.Goldbach.RamanujanCoprimeMoebius`（注入 `L-neg-moments-primitive-char-gram-identity`）；
  - `Conjectures.Goldbach.ZetaZeroCountExplicit`（注入 `L-neg-moments-zeta-hadamard-vertical-deriv` 与 `L-neg-moments-zeta-guinand-weil-inequality`）。
- 12 道条件题均把 `RiemannHypothesis` 或 `DirichletLZerosOnLine` 显式写入冻结命题前提，既兼容站内开放的 `grh_show_term`（`import Main`），又能在验收后零修改、标准三公理地回灌上游仓库。
