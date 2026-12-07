# 陈氏筛法、自守色散与单点奇偶壁垒（`sieve-parity`）开题审核 / Opening Review

## 1. 研究目标与文献对标（超越前人结果）

本分站面向光滑移动余数色散世界纪录、Kloosterman–Weil–Kuznetsov 自守谱底座、单点双线性反射 Chowla，以及单点 Type-I 清零与奇偶容量壁垒，上游配套仓库为 [Visio-Vanitas/goldbach-sieve-parity-toolkit](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit)（commit `45d84ca`，Apache-2.0，锁定 `leanprover/lean4:v4.36.0` 与 Mathlib `fc4f59e5`，已零 `sorry`、标准三公理形式化 **49 个文件 / 6,645 条本地定理**，并附 **14 套零依赖 Python/C++ 验证程序**）。

> **诚实边界声明**：本分站全部 17 道题均为独立成立的解析数论、自守形式与奇偶障碍命题，**不声称攻破强哥德巴赫猜想 `1+1`**（奇偶壁垒依然开放）。

| 主目标任务 ID | 上游对应模块/定理 | 本站目标界 | 对标前人已发表文献与改进 |
| --- | --- | --- | --- |
| `L-sieve-parity-kloosterman-general-weil-bound` | `AutomorphicInterfaces.WeilKloostermanInput` | 全模数 $c \ge 1$ 上 $\|S(m,n;c)\| \le \tau(c)\sqrt{(m,n,c)c}$ | 填补 Mathlib Kloosterman–Weil 空白（经 Bombieri–Stepanov 初等路线绕开平展上同调） |
| `L-sieve-parity-smooth-moving-2factor-107-189` | `SmoothMovingHeckeShift` / `UniversalDivisorHeckeSquaring` | 无条件光滑移动余数 2-良可分素数分布水平 $\theta = 107/189$ | 仅用同行评议 ABL 基底，严格超越 Assing–Blomer–Li (2021) `249/448` 与 Zhu (2026) `505/896` |
| `L-sieve-parity-smooth-moving-twf-139-228` | `SmoothMovingHeckeShift` | 无条件光滑移动余数三可分素数分布水平 $\theta = 139/228$ | 严格超越 Maynard (2025) `3/5`、Lichtman (2023) `153/256` 与 Zhu (2026) `233/384`，导出 $r_2(2^k) \le 3.28732\,\mathrm{HL}$ |
| `L-sieve-parity-signed-titchmarsh-grh-closure` | `ZArith.TitchmarshAnalyticInput` (Thm 2A) | GRH 下单点 $\sum_{p<H} g(H-p)\tau_k(H-p) \ll H L^{k/2-2+\varepsilon}$ | 相对经典 Titchmarsh 主项 $H L^{k-2}$ 在单点固定偶数上节省 $k/2$ 整幂对数 |
| `L-sieve-parity-ford-divisor-parity-grh-closure` | `ZArith.FordAnalyticInput` (Cor 2B.1) | GRH 下单点 $\sum_{p<H} \mu(H-p)\tau_{[\sqrt{H},2\sqrt{H}]}(H-p) \ll \pi_<(H)/L^{1-\varepsilon}$ | 将 Ford (2008) 中段除数密度尺度推进至重数加权移位素数奇偶抵消 $L^{-1+\varepsilon}$ |
| `L-sieve-parity-z9-unconditional-type1-clearance` | Part III Track Z9 (Thm Z9-1) | 全偶数无条件幂次盒 Type-I 双中心方差清零至 $D \le \sqrt{ML}/L^B$ | 无需 GRH 即在全偶数上清零双线性 Type-I，精准隔离 6 变量纯 Type-II 硬核 |
| `L-sieve-parity-w18-real-chen-hb3-type1-closure` | Part III Wave-18 Eq. (9) | GRH 下任意 $D=H^\theta$ ($\theta<1$) 真实陈氏权 HB3 Type-I 界 $H^{1/2+\varepsilon}(z+\sqrt{D})$ | 完整覆盖真实 Rosser–Iwaniec 陈氏层级 $D=H^{3/5}$（给出 $H^{5/6+\varepsilon} \ll H/\log H$） |
| `L-sieve-parity-u4-beurling-capacity-obstruction` | Part III Wave-20 `U4` `(B1)-(B3)` | 无条件强制 0–1 稀疏 Beurling 合数替换满足 $K \ll H(\log\log H)^2/(\log H)^3$ | 证明即使 100% 保持精确欧拉乘积与全部 RH/GRH 零点，稀疏合数替换仍因容量缺 $\log H$ 因子而必败 |

## 2. 四条路线与 17 道纯 Mathlib 任务

全部 17 条冻结命题均仅使用 Mathlib 记号、不含任何自定义 `def`/`structure`，并通过 `research/check-statement-scope.lean` 与 `set_option autoImplicit false` 逐条类型检查（其中 **14 道完全无条件，不依赖 RH/GRH**）：

- **路线 1 `01-kloosterman-weil-core`（5 题，全部无条件并发）**：Kloosterman 扭转 CRT 乘性、Bombieri–Stepanov 初等素数模 Weil 界、Salié–Estermann 素数幂界（含 $p=2$）、一般模完整 Weil 界，以及 Kuznetsov 贝塞尔核 `Φ(y)` 的 `O(min(y², y⁻¹ᐟ²))` 双端衰减界。
- **路线 2 `02-hecke-oldform-spectral-core`（4 题，全部无条件）**：由素数幂 Hecke 递推证完整 Hecke 乘积与无平方因子 Möbius–Hecke 裂分、无平方因子旧形式 Gram 矩阵精确谱下界、全纯 Petersson 迹公式 Weil 尾项包络，以及互素固定级 Kuznetsov 几何边二阶矩包络（直连 5 行除数 Hecke 平方四阶矩）。
- **路线 3 `03-smooth-dispersion-and-zarith`（4 题：2 无条件 + 2 GRH）**：光滑移动余数 2-良可分 `107/189` 与三可分 `139/228` 两项无条件世界纪录，以及 `ZArith` 的单点有符号 $k$ 重 Goldbach–Titchmarsh（2A）与 Ford 除数奇偶性（Cor 2B.1）GRH 闭合。
- **路线 4 `04-type1-clearance-and-capacity`（4 题：3 无条件 + 1 GRH）**：将 Part III 全面 Lean 4 化——Track Z9 无条件双大筛 Type-I 清零、Wave-18 GRH 真实陈氏权 HB3 Type-I 闭合、Wave-20 `U4` Beurling 稀疏合数替换无条件容量壁垒，以及纯素数重加权 `2 vs 4/3` 劈裂与自由 $b(1)$ 归零引理。

## 3. 参数化自守谱接口与已验模块复用

- 上游 `lean/SieveParity/AutomorphicInterfaces.lean` 将谱指数 $\theta \in [0, 1/2)$ 参数化：社区可先通过路线 1–2 补齐 Weil 界与 Kuznetsov 几何边并按 Selberg $\theta=3/16$ 打通第一条无黑盒链，再独立升级 Kim–Sarnak $\theta=7/64$，无需等待 Langlands $\operatorname{Sym}^4$ 阻塞主线。
- 复用全站已核验模块 `Conjectures.Goldbach.SharpMultiplicativeLargeSieve`（直接注入 `signed-titchmarsh`、`ford-divisor-parity`、`z9-unconditional-type1-clearance` 与 `w18-real-chen-hb3-type1-closure`）。
- 3 道 GRH 条件题均将 Dirichlet GRH 显式写入冻结命题前提，既兼容生产开放的 `grh_show_term`（`import Main`），又可直接回灌上游仓库。
