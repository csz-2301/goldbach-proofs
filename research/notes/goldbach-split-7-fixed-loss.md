# 六个 Type II 格的固定亏损与中央粗半素数

对充分大的偶数 $n$，记 $R(n)=\sum_{p+q=n}\log p\log q$，有序计数。下文沿用主站的除数带、宽弧和算术权。两个新任务分别估计有多少目标需要逐点处理，以及在一个真实漏点上哪些补数仍能承担陈氏下界。

## 固定亏损集合

取 $U=\lfloor n^{1/16}\rfloor$，$B=\lfloor n^{2/3}\rfloor$，在 $U<a\le B$ 内保留所有满足 $ar\le n,\ r>U$ 的项，权为 $c(a)\Lambda(r)$，其中 $c(a)=\sum_{d\mid a,\ d>U}\mu(d)$。令 $S$ 为这些项在频率 $ar$ 的指数和，$D$ 为任务的深小弧。冻结声明使用

$$K(n)=\Re\int_D S(t)^2e(-nt)\,dt
=K_{11}+K_{22}+K_{33}+2K_{12}+2K_{13}+2K_{23}.$$

主弧模型下界为 $n/72$，用源码中同一误差取 $1/144$ 即得主弧 $\ge n/144$。公开声明把常数封装成存在量，显式数值可由同模块的模型下界及误差恢复。在两个换权误差以及含第四带的七个计重项中，每项可先取 $n/(9\cdot1152)$，并取所有阈值之最大值。于是 $|J_{\rm deep}-K|\le n/1152$。中间弧也取损失 $n/1152$。因此 $K\ge-n/288$ 时 $R\ge n/576$，而 $R=0$ 迫使 $K\le-n/192$。六格的计重总数为九，故必有一格 $\le-n/1728$。在主弧正性中用完 $1/144$ 后还要给其他误差留出余量。[主弧模型与误差](../../lean/Conjectures/Goldbach/ArcMajorFloor.lean) · [三区](../../lean/Conjectures/Goldbach/FrontierThreeZoneSplit.lean) · [中间弧](../../lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean) · [Vaughan 换权](../../lean/Conjectures/Goldbach/FrontierVaughanType1Elimination.lean) · [矩阵](../../lean/Conjectures/Goldbach/FrontierType2MatrixBridge.lean)

蓝队只数 $(X,2X]$ 上 $K(n)<-n/288$ 的偶数，目标为 $O(X^{1/2-\delta})$，其中 $\delta\in(0,1/2)$ 可取任何一个有效的固定值。这个集合允许含有已表示的偶数。若估计成立，沿二进区间作几何求和就得到同阶的全局漏点数，并恢复 Li–Liu 定理 2 关于两素数之和的界。该文处理的零点假设、平滑权和次弧与这里的逐目标截断应分别核对。仓库已核验真实零表示集合在二进区间有 $o(\sqrt X)$ 个元素。两种已有计数均不能给出这个负偏差集合上的幂节省。一个可以直接尝试的对偶和是 $\sum_{n\in F}-K(n)$，其中 $F$ 是发生亏损的偶数；它严格大于 $\sum_{n\in F}n/288$。估计时要保留随 $n$ 变化的截断、弧和相位。尚须处理 $F$ 内的单个目标和最终阈值之前的偶数。[Li–Liu v1，定理 1、2](https://arxiv.org/html/2610.26756v1#S1) · [已核验的零表示计数](../../lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean)

## 可以先去掉的部分

以下给出原权重的纸面估计。固定一格，令 $K_{ij}^{>G}$ 为只保留 $\gcd(a,b)>G$ 的除数对所得的实部。对 $1\le G\le n$ 和任意 $\varepsilon>0$，

$$|K_{ij}^{>G}|\ll_\varepsilon n^{1+\varepsilon}(1+Q_1)/G,\qquad Q_1=\lfloor n^{1/3}\rfloor.$$

1. 在单位圆上记 $W$ 为真实宽弧的并，$\widehat W(h)=\int_W e(ht)\,dt$。取 $Q=\lfloor\log_2(n+2)\rfloor^2,\ H=256 Q_1Q$。当 $2HQ_1<n$ 时各既约中心的弧不交，分母一在 $0,1$ 的两段合成一条。对于 $h\ne0$，
   $$\widehat W(h)=\sum_{q\le Q_1}\frac{c_q(h)\sin(2\pi hH/(qn))}{\pi h},$$
   其中 $q$ 从 1 起，$c_q$ 是 Ramanujan 和。由 $|c_q(h)|\le(q,h)$ 及 $\sum_{q\le Q_1}(q,h)\le Q_1\tau(|h|)$，可得 $\sum_{1\le|h|\le n}|\widehat W(h)|\ll_\varepsilon Q_1 n^\varepsilon$；另有 $0\le\widehat W(0)\le1$。
2. 把 $m=ar,\ \ell=bs$ 按 $h=m+\ell-n$ 分组。在固定 $h$ 下，每个实际 $g=\gcd(a,b)>G$ 必须整除 $n+h$。只有 $1\le n+h\le2n$ 会贡献。给定 $g$ 后至多有 $n/g$ 个正的 $m\le n$，且 $\ell$ 随之确定。每个 $m,\ell$ 的除数选择和权绝对值合计为 $O_\varepsilon(n^\varepsilon)$，因为 $|c(a)|\le\tau(a)$、$\Lambda(r)\le\log n$。对 $g\mid n+h$ 求和，同频所有项的绝对质量至多 $O_\varepsilon(n^{1+\varepsilon}/G)$。
3. 全圆减宽弧在该频率的乘子为 $\mathbf1_{h=0}-\widehat W(h)$。合并前两步，并在中间的除数界中预先缩小 $\varepsilon$，得到所示估计。$g\nmid n$ 只使 $h=0$ 项消失。宽弧仍包含 $g\mid n+h,\ h\ne0$ 的项。取 $G=n^{3/8}$，成本为 $O_\varepsilon(n^{23/24+\varepsilon})$，固定 $\varepsilon<1/24$ 后可吸收任意给定的线性误差。在六格中只有 $(3,3)$ 可能含这么大的公因子。

于是充分大的真实漏点至少有一格在 $\gcd(a,b)\le n^{3/8}$ 的部分仍然 $\le-n/1800$，只要把刚才去掉的尾部压到 $n/43200$。估计给 $G\gg n^{1/3+\eta}$ 的范围留下幂节省。在临界段 $n^{1/4}<g\le n^{1/3}$，全圆部分本身可用第 2 步压到 $O_\varepsilon(n^{3/4+\varepsilon})$。要在这段获得固定的逐点亏损预算，应控制宽弧在 $g\mid n+h$ 上的**带符号**和。固定截点 $n^{3/8}$ 时还要处理 $n^{1/3}<g\le n^{3/8}$ 紧邻立方根的一端，以及 $g\le n^{1/4}$ 的部分。固定同一 $(a,b)$ 后，能量中的两点乘积含 $(c(a)c(b))^2$ 和四个非负 Mangoldt 权，所以在同纤维行列式壳中寻找负部无法控制这里的线性差额。[因子带展开](../../lean/Conjectures/Goldbach/FactorBandUnfold.lean) · [全圆减宽弧](../../lean/Conjectures/Goldbach/Type2CenterWideSubtraction.lean) · [纤维能量](../../lean/Conjectures/Goldbach/FactorBoxDeterminantEnergy.lean)

## 一个反例必须怎样分配半素数

令 $P_{\rm all}$ 为所有有序真素数对的**无权**个数。令 $C$ 为 $n/3<p<2n/3$ 中补数 $n-p$ 的最小素因子大于 $n^{1/5}$ 的素数，$M=|C|$。其中 $\Omega(n-p)=j$ 的数量为 $B_j$，计重数。取 $\Theta=\mathfrak S(n)n/(2\log^2 n)$。红队待证式为

$$P_{\rm all}+B_2\ \ge\ (1233/625)\Theta.$$

左方只数 Li 定理 1.1 的部分见证，常数 $1233/625=1.9728$、对每个充分大偶数的量词与归一化均保留。真素数允许出现在中央窗以外。原定理允许半素数有更小素因子且对 $p$ 没有中央限制，把原下界传到这一子集需要控制被删部分。中央半窗内筛至六次根的已有下界题与此题各有不同的见证范围。[R. Li，Math. Reports 28(78)，2026，定理 1.1，p. 40](https://doi.org/10.59277/mrar.2026.28.78.1.2.39) · [中央半窗旧题](https://www.goldbach.tech/api/task?lemma=L-goldbach-central-rough-chen-mass)

若红题得证，真实漏点必须有 $B_2\ge1.9728\Theta$。令 $S_z(t)=\sum_{p\in C}(-t)^{\Omega(n-p)}$，$\Delta=S_z(1)-8S_z(1/2)$。逐项等式 $\Delta=3B_1-B_2+B_4/2$ 配合已证 $B_4\le M/20$，进一步迫使同一个漏点有 $\Delta\le M/40-1.9728\Theta$。若同时攻克已有的两段半素数上界，则中央三分窗包含于它们的中央半窗，每个第五根粗半素数的最小因子大于第六根，并按是否大于第四根落入唯一一段。因此 $B_2\le(5/8+13/10)\Theta=1.925\Theta$，推出 $P_{\rm all}\ge239\Theta/5000>0$。三道解析估计均待证。此前 Liouville 反射矩给的是更大支持上的误差，要排除同一漏点还需要粗筛支持上的信息。[四因子预算](../../lean/Conjectures/Cuts/Task8d07a28158b09287eb165feb.lean) · [较小因子段](https://www.goldbach.tech/api/task?lemma=L-goldbach-blue-central-chen-small-factor-cap) · [较大因子段](https://www.goldbach.tech/api/task?lemma=L-goldbach-blue-central-chen-large-factor-cap) · [反射矩](../../lean/Conjectures/Goldbach/LiouvilleReflectedMoments.lean)

*核验范围（2026-12-04）。* 新题公布的是待证类型。大公因子估计在本页给出纸面推导。固定预算和上、下界相减可分别用有理线性算术核对。
