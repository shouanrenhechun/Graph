# 方向 A · Lean 4 形式化 v0.42.0

对应[《方向 A：退化支配的精确常数、完整等号图与定量稳定性》](https://github.com/shouanrenhechun/Graph/blob/main/output/pdf/direction_A_equality_stability_proof.pdf)，30 页，2026-10-14 修订整理稿。

**当前记录的三项边界旁注已处理，并澄清一处原文取等措辞。** v0.42.0 证明“至多一顶点”性质遗传但不对添加孤点封闭、允许孤点的真实比例上确界为1、零权重令任意图的选择界平凡取等。主代理与GPT‑6.2 Astra（high）的复核还区分了森林的全点最优性与选择期望取等，具体见 [BOUNDARY_NOTES.md](BOUNDARY_NOTES.md)。已记录的未完成数学项目清单现已清空；原稿的来源及具体覆盖仍见 [PAPER_MAP.md](PAPER_MAP.md)。

## v0.42.0：孤点边界、零权重与取等澄清

`order_le_one_hereditary` 对任意顶点类型证明“选集大小≤1”对取子集封闭；`order_le_one_not_closedUnderIsolated` 在两个真实孤点上证明添加另一孤点会破坏该性质。这直接对应原工程使用的性质闭包接口。

`AdmissibleWithIsolates` 对非空有限图仅要求最大度上界，允许孤点；`ratioSetWithIsolates` 在所有有限顶点类型上取实际支配数与阶数之比。对任意包含k退化选集的性质P，已证明：

```math
c_{\Delta,k}^{P,\mathrm{isolates\ allowed}}=1
\qquad(\Delta,k\in\mathbb N).
```

上界仅用实际可行最小支配集大小不超过图阶；任意正阶无边图都强制选入全部顶点，达到1。`exists_arbitrarily_large_isolates_sharp_graph` 返回任意大阶数的实际取等图。此结论不需要性质的遗传性、孤点封闭性或禁止团条件；退化支配本身的版本也已验证。

`zero_weight_selection_equality` 对任意图、任意选集、任意k证明真实最大权重β与选择期望均为0。`pathThree_zero_weight_rigidity_counterexample` 在k=0、最小度≥1的三点路径上给出取等但不满足真孪生边条件的实际反例，明确体现正权假设的作用。

原文A2.3.3末尾关于森林的“全体顶点取等”需要区分：全点可行且达到β，不自动表示期望界取等。对P₃的单位权，Lean验证：

```math
\beta_1(P_3)=3,\qquad
\mathbb E_1(P_3)=\frac83<3;
\qquad\beta_2(P_3)=\mathbb E_2(P_3)=3.
```

k=1的例子是全点达到最大权重，但期望严格较小。k=2时才在真实截断选择概率下得到正权取等、非团分量的反例，说明一般刚性判据的最小度门槛不能直接删除。原纸面未截断式在该门槛外不可直接延用：对P₃,k=2它给出4，而不是实际期望3。上述区别已在公开说明中记录；原PDF及其来源哈希保留，未把原句的错误读法包装为已证明定理。

| 新增源码/说明 | 已验证内容 |
| --- | --- |
| [IsolatesPermittedSupremum.lean](DirectionA/IsolatesPermittedSupremum.lean) | 任意可行最小值≤阶数，无边图强制全选，真实允许孤点上确界1及任意大取等见证 |
| [BoundarySelectionExamples.lean](DirectionA/BoundarySelectionExamples.lean) | 遗传性/孤点封闭反例，任意图零权取等，P₃单位权β与期望的精确值、刚性假设边界 |
| [BOUNDARY_NOTES.md](BOUNDARY_NOTES.md) | 原文位置、原句读法与实际验证结论的逐项对应 |

本版新增20个公开定理及5个定义审计，累计审计1300个声明；196个证明模块全部由根库导入。此前已记录的数表、全局最优集乘积、mathlib匹配桥接和三项边界旁注均已有具体交付。下方保留历史版本，以本版说明和覆盖主表为准。

## v0.41.0：完整数表与真实最优集乘积

`actualKOptima G k` 过滤实际支配集、诱导k退化性和基数等于真实gammaK三个条件。`actualKOptimaDisjointSumEquiv` 与 `actualKOptimaComponentEquiv` 分别给出二元不交并和任意真实连通分量上的显式双射；逆映射由真实选集程序集给出。由此证明：

```math
|\mathrm{Opt}_k(G)|=\prod_{c\in\mathrm{Comp}(G)}|\mathrm{Opt}_k(G[c])|.
```

空图也包含在内：空乘积为1，唯一最优集是空集。若原图在Δ≥2k+4范围内取等，`equality_actualKOptima_corona_product` 从度界、无孤立点及实际零亏损推出各分量参数m_c、a_c与实际同构，再给出：

```math
|\mathrm{Opt}_k(G)|=\prod_{c\in\mathrm{Comp}(G)}\binom{m_c}{k+1}.
```

分量参数可以不同，也允许不同并列最优类型混合；不要求预设局部支配数、全局最优集或计数公式。同构计数由第三个显式双射 `actualKOptimaIsoEquiv` 保证。

A3.7原文全部数表现由 `stabilityTable_exact` 核验。新增9行的完整最优参数集、κ*、λ*和p*均精确求值；已有Δ=6行复用此前定理。Δ=12的两个最优参数及四种端点类型组合全部保留。

| Δ | 全部最优a | 精确K̂ | 可用整数 |
| --- | --- | --- | --- |
| 6 | {2} | 43200/7 | 6172 |
| 7 | {2} | 21420 | 21420 |
| 8 | {3} | 14280 | 14280 |
| 9 | {3} | 40320 | 40320 |
| 10 | {4} | 33600 | 33600 |
| 11 | {4} | 81585 | 81585 |
| 12 | {4,5} | 4032000/19 | 212211 |
| 15 | {6} | 294840 | 294840 |
| 20 | {8} | 45220032/31 | 1458711 |
| 30 | {12} | 7890760800/539 | 14639631 |

`stabilityTable_integer_rounding` 同时证明整数减1严格小于精确值、精确值不超过整数。`exists_corona_deletion_stabilityTable`、整数版及近等号版将每行接到真实图的删除集与所有剩余真实最优叶冠分量，而非仅核验孤立标量。Python精确有理数复算仅用于生成证书；所列数值由Lean内核逐项核验，不使用native_decide。

A4.5的四圈全部最优集也已补齐：`actualKOptima_square_zero` 给出k=0时恰为两个对角集；`actualKOptima_square_of_one_le` 给出k≥1时恰为全部二点集；对应基数分别为2和6。一般分量乘积可直接使用这两个局部因子。

`perfectPairingEquivPerfectMatching` 将原工程的实际匹配邻接对合，与mathlib的 `{M : G.Subgraph // M.IsPerfectMatching}` 建立双射并证明两个逆律。该桥接不需要有限性或可判等前提；旧证明中的匹配可直接转为mathlib类型。

| 新增源码 | 已验证内容 |
| --- | --- |
| [OptimalSetProducts.lean](DirectionA/OptimalSetProducts.lean) | 真实最优集定义、二元限制/程序集双射和计数乘积 |
| [OptimalComponentProducts.lean](DirectionA/OptimalComponentProducts.lean) | 任意实际分量的最优性充要条件、显式双射、一般乘积及等号图二项式乘积 |
| [PerfectMatchingAdapter.lean](DirectionA/PerfectMatchingAdapter.lean) | 匹配对合与mathlib完美匹配子图的双向转换、类型双射及存在性等价 |
| [StabilityTableCertificates.lean](DirectionA/StabilityTableCertificates.lean) | 全部剩余表行的最优参数集、真实有限域κ*/λ*/p*及精确K̂ |
| [StabilityTable.lean](DirectionA/StabilityTable.lean) | 十行统一索引、精确值及取整、真实图删点与近等号推论 |
| [SquareOptimalSets.lean](DirectionA/SquareOptimalSets.lean) | A4.5四圈的全部最优集分类，独立参数2个、高参数6个 |

本版新增106个公开定理及10个定义/双射审计，累计审计1275个声明；194个证明模块全部由根库导入。本版完成上述三个明确待办，历史版本中的旧待办以本版主表为准。

## v0.40.0：A6严格高于半数的精确删点阶

固定Δ≥2k+4，任取最优整数a，包括并列最优参数。令m=Δ−a+1，H=cor(K_m,a)，C=C_(Δ,k)。`aboveHalfFamily m a N t` 为实际图N H⊔tK₂；允许N或t为0。已验证无孤立点、最大度≤Δ，并有：

```math
G_{N,t}=N H\sqcup tK_2,\qquad n=N m(a+1)+2t,
\qquad\gamma_k(G_{N,t})=N[k+1+a(m-k-1)]+t.
```

亏损与到完整等号图族的最小删点距离精确满足：

```math
\mathfrak d(G_{N,t})=t(2C-1),\qquad
r_{\mathcal E_{\Delta,k}}(G_{N,t})=2t
=\frac{2}{2C-1}\mathfrak d(G_{N,t}).
```

`ExtremalAfterDeletion` 直接使用真实剩余图的无孤立点条件及实际亏损为0，允许空图。`extremalDeletionDistance` 是该完整图族的真实最小值，已证明可行性、达到性及在继承度界下的不交并精确可加性。`matchingPadding_extremal_deletion_all` 证明每条新增独立边都必须整条删除：任何非空无孤立匹配的支配数≤半数阶，而本参数的C严格大于1/2，无法取等。

`OptimalCoronaComponentModel` 仅包含最优参数、m+a=Δ+1及实际图同构。`equality_iff_optimal_corona_components` 对任意满足度界的原图给出完整双向等价：无孤立点且实际亏损为0，当且仅当每个真实连通分量均有该模型。反向接受外给分量同构，不要求预先给出分配证书；通过已验证的分量支配数与亏损加法完成。

因此 `aboveHalfFamily_minimum_model_deletion` 对整个最优叶冠分量族返回实际最优删除集和对所有其他可行删除集的2t下界。`aboveHalfFamily_exists_near_equality_padding` 对每个t和ε>0，通过增加N使图阶任意大且γ_k≥(C−ε)n。`aboveHalfFamily_near_equality_coefficient_lower` 允许任意缺陷份数下界，并排除所有c<2/(2C−1)。这是该族的精确比值和全局系数下界，不宣称该系数对全部图最优。

| 新增源码 | 已验证内容 |
| --- | --- |
| [ExtremalDeletionDistance.lean](DirectionA/ExtremalDeletionDistance.lean) | 实际亏损同构/不交并公式，完整等号删点目标、最小距离达到性与精确可加性；新增匹配必须全删 |
| [CoronaEqualityComponents.lean](DirectionA/CoronaEqualityComponents.lean) | 外给最优叶冠分量模型与实际整图等号的完整双向分类；最小距离的真实模型见证 |
| [AboveHalfSharpness.lean](DirectionA/AboveHalfSharpness.lean) | 任意最优a、任意N/t的实际构造、全参数支配数/亏损/精确距离，任意近极值填充及系数下界 |

本版新增32个公开定理及2个图/同构构造审计，累计审计1159个声明；188个证明模块全部由根库导入。A6原文两种线性阶构造与A2外给分量同构的整图取等接口已完成；其余数表、全局最优集乘积计数和其他辅助接口仍待推进。下方保留历史版本，以本版说明为准。

## v0.39.0：A6半数范围的精确删点阶

`halfPathFamily t N` 是t个实际三点路径与N条独立边的不交并。允许t或N为0；其阶数为3t+2N、无孤立点且最大度≤2。对所有退化参数k∈ℕ：

```math
G_{t,N}=tP_3\sqcup N K_2,\qquad
\gamma_k(G_{t,N})=t+N,\qquad
\mathfrak d_k(G_{t,N})=\frac t2.
```

`halfPathFamily_minimum_equality_deletion` 给出实际删点集X及其达到性，并对所有可行删除集给出下界。目标是无孤立点且真实k退化支配数等于剩余阶数一半的完整图族。`halfPathFamily_minimum_full_model_deletion` 再连接A4的三种真实分量模型：对于任意固定2≤Δ≤2k+3，目标为该参数下的完整等号图族，最小距离同样精确为t。

```math
r_{\mathcal E_{\Delta,k}}(G_{t,N})=t
=2\mathfrak d_k(G_{t,N})\qquad(2\le\Delta\le2k+3).
```

单个P₃删除一个端点即留下K₂；不删点无法满足半数等号。证明通过真实普通半数删点距离的不交并可加性推广至任意t。`degree_two_half_equality_after_deletion_iff` 利用已验证的非临界完整分类，证明在度≤2的图上，对每个删除集和每个k，普通半数目标与真实k退化半数等号目标等价。因此这里得到的是整个等号类的最小距离，并非只考察某个指定修复方案。

`halfPathFamily_exists_near_half_padding` 对每个给定t、k、ε>0及阶数下界B返回N，使图阶≥B且γ_k≥(1/2−ε)n。`halfPathFamily_near_half_coefficient_lower` 进一步允许任意缺陷份数下界T；对任意c<2均得到上述近半数图，且每个实际等号修复均需超过c倍亏损。该族验证A6的线性阶障碍；它不宣称常数2在全部图上最优，此前普通目标的最优系数6仍保持成立。

新增的 `gammaK_disjoint_sum` 证明任意两张有限图的真实退化支配数精确可加；`degenerate_disjoint_sum_iff` 同时证明任意选集的退化性等价于两侧限制的退化性。无外加可加性假设，也不枚举大型图。

| 新增源码 | 已验证内容 |
| --- | --- |
| [DegenerateDisjointSum.lean](DirectionA/DegenerateDisjointSum.lean) | 两侧选集度数、退化性双向限制、真实γ_k不交并精确可加 |
| [PathThreeRepair.lean](DirectionA/PathThreeRepair.lean) | 实际P₃的全参数支配数、端点修复与精确距离；匹配填充；度≤2的两种真实半数目标等价 |
| [HalfPathSharpness.lean](DirectionA/HalfPathSharpness.lean) | 任意t、N、k的阶数/度界/亏损；数值及完整模型目标的精确距离；任意近半数与任意缺陷份数的系数下界 |

本版新增27个公开定理及2个实际图构造审计，累计审计1125个声明；185个证明模块全部由根库导入。A6严格高于半数的最优叶冠加K₂族、其余数表和辅助接口仍待推进。下方保留历史版本，以本版说明为准。

## v0.38.0：共享极值常数与逐图严格差异

`squareDoubleCorona` 是给实际四圈图的每个顶点添加两片私有叶所得的图G=cor(C₄,2)。已验证其阶数12、无孤立点、最大度≤4，并给出显式二色着色，使每个实际选集的诱导图均为二部图。实际最小值满足：

```math
\gamma(G)=\gamma_{\mathrm{bip}}(G)=4
<5=\gamma_{\mathrm{forest}}(G),\qquad
c_4^{\mathrm{forest}}=c_4^{\mathrm{bip}}.
```

`squareDoubleCorona_shared_supremum_gap` 把上述实际上确界相等与实际图支配数严格不等放在同一个结论中。这是森林/二部论文§7.3及转移论文第6节的同一个例子，针对的图是12点双叶冠，而不是仅有4个顶点的底图。

全部k退化支配数也已确定：

```math
\gamma_k(G)=\begin{cases}
6,&k=0,\\
5,&k=1,\\
4,&k\ge2.
\end{cases}
```

证明先对任意实际底图H定义 `doubleLeafCorona H`。`doubleLeafSet T` 选择T中的核心，并选择每个未选核心的两片叶，其大小为card(T)+2(card(V)−card(T))。`doubleLeafSet_forced` 证明任意实际支配集都包含由其所选核心确定的这个必选子集；`doubleLeafSet_degenerate_iff` 证明该规范选集与底图H[T]的k退化性等价。

因此每个核心块至少贡献1点，普通/二部下界为4。森林支配集的所选核心不能包含整个四圈，故至多3个，必选费用至少5；选3个核心及余下核心的两片叶达到5。独立支配最多选2个核心，费用至少6；选对角核心达到6。k≥2时整个四圈核心已可选，达到4。下界来自实际支配集的结构限制；显式四点秩及二色证书使用Lean内核检查。

| 新增源码 | 已验证内容 |
| --- | --- |
| [DoubleLeafCorona.lean](DirectionA/DoubleLeafCorona.lean) | 任意底图双叶冠、规范选集基数和支配性、必选性、退化性等价、核心/叶度数及普通支配下界 |
| [SquareCoronaGap.lean](DirectionA/SquareCoronaGap.lean) | 实际12点图的阶数/度界/二色证书；普通4、二部4、森林5；完整退化参数序列；共享实际上确界与逐图严格差异 |

本版新增22个公开定理及1个实际双叶冠图构造审计，累计审计1096个声明；182个证明模块全部由根库导入。该逐图差异待办已完成；A6其他目标族、其余数表和辅助接口仍待继续。下方保留历史版本，以本版说明为准。

## v0.37.0：固定k的O(Δ⁻²)展开及森林/二部一致性

对固定的任意k∈ℕ，当Δ→∞时，每个最优整数参数都满足：

```math
a=\alpha_k\Delta+O_k(1),\qquad
\alpha_k=\frac1{1+\sqrt{k+1}}.
```

`fixed_optimal_linear_error` 在有限范围Δ≥2k+4直接给所有最优整数的绝对误差≤2k+2，包括并列最优。`fixed_optimal_linear_isBigO` 将其接成标准mathlib Big-O，支持任意趋∞的自然数度数序列及最终最优参数序列。连续根估计由qpoly精确残差及正差值因子给出，不需要k≥1的额外分支。

精确常数的展开为：

```math
C_{\Delta,k}=1-\frac{(1+\sqrt{k+1})^2}{\Delta}
+O_k(\Delta^{-2}).
```

`fixed_parameter_constant_expansion_isBigO` 直接证明减去所示主项后的误差函数为 `=O[atTop] (fun Δ => 1 / Δ^2)`。`fixed_parameter_extremal_expansion_isBigO` 对真实有限图比值上确界 `cDegenerate` 给出同一陈述。这里k固定，误差常数允许依赖k；本版不把这个误差界用于随Δ增长的k。

证明令x=1/Δ、e=a−αΔ、b=(1+√(k+1))²，精确驻点关系给b(1−2α)=k。`fixed_candidate_normalized_remainder` 验证余项恒等式 `(f−(1−b*x))*P=x²*(b+k+b*(1−e²)*x)`，取整偏差的一次项精确抵消。e最终有界，连续多项式在固定紧盒上有一致界，而P→α(1−α)>0，由此得到真实O_k(Δ⁻²)余项。

| 参数或图性质 | 已验证的1/Δ修正系数 |
| --- | --- |
| k=0 | 4 |
| k=1 | 3+2√2 |
| 诱导森林支配实际上确界 | 3+2√2 |
| 二部支配实际上确界 | 3+2√2 |

森林版本通过已验证的逐图1退化/森林一致性，证明 `cDegenerate Δ 1 = cForest Δ`，再传递展开。二部版本通过已验证的森林/二部共同极值常数等式传递。`fixed_forest_constant_expansion_isBigO` 与 `fixed_bipartite_constant_expansion_isBigO` 因而将最初森林/二部论文§7.2的展开接入本工程。

| 新增源码 | 已验证内容 |
| --- | --- |
| [FixedOptimalScale.lean](DirectionA/FixedOptimalScale.lean) | 固定k比例的代数关系与正性；连续根和全部最优整数的有限误差界及标准O_k(1) |
| [FixedParameterExpansion.lean](DirectionA/FixedParameterExpansion.lean) | 精确驻点抵消、归一化余项、常数及实际上确界的O_k(Δ⁻²)展开、k=1实例 |
| [FixedForestAsymptotics.lean](DirectionA/FixedForestAsymptotics.lean) | k=1实际上确界与森林常数一致；森林和二部常数的精细展开 |

本版新增16个定理，累计审计1073个声明；180个证明模块全部由根库导入。固定k精细展开的待办已完成；整篇仍有A6其他目标族、逐图差异例子、其余数表和辅助接口未完成。下方保留历史记录，以本版说明为准。

## v0.36.0：最优参数的平方根尺度与定量二阶展开

固定0<θ<1/2，令Δ_n→∞，并以标准 `Asymptotics.IsBigO` 假设 k_n−θΔ_n=O(1)。设s=√((1−2θ)/θ)，则每个最终最优的整数参数序列均满足：

```math
a_n=s\sqrt{\Delta_n}+O(1),\qquad
s=\sqrt{\frac{1-2\theta}{\theta}}.
```

`moving_optimal_sqrt_error` 更强地给出一个常数B，在同一最终区间内同时控制所有最优整数的绝对误差；`moving_optimal_sqrt_isBigO` 将其接成标准O(1)陈述。

证明使用已验证的实际驻点方程q(t)=0及差值因子分解。在x=s√Δ处，最高次项精确抵消，残差由k−θΔ的实际界支付；正的差值因子给连续根的显式有界误差。`optimal_parameter_root_error` 证明全部最优整数距连续根至多1，因此并列最优也被同一常数覆盖。允许范围Δ≥2k+4由序列假设最终推导，不额外作为渐近定理的输入。

常数的完整展开为：

```math
C_{\Delta_n,k_n}=1-\theta
-\frac{2\sqrt{\theta(1-2\theta)}}{\sqrt{\Delta_n}}
+O(\Delta_n^{-1}).
```

`moving_constant_expansion_isBigO` 的结论直接将左侧减去所示主项后的函数，证明为 `=O[atTop] (fun n => 1 / Δ_n)`。`moving_extremal_constant_expansion_isBigO` 对实际有限图支配比值的上确界 `cDegenerate` 给同一展开。

余项证明使用坐标x=1/√Δ、e=a−s√Δ、u=k−θΔ。`moving_candidate_normalized_remainder` 先验证精确有理恒等式，误差为x²乘连续多项式再除以归一化分母。e与u最终有界，x→0，多项式在固定三元紧盒上一致有界；归一化分母趋于s>0，因而得到真实O(Δ⁻¹)界。

误差常数允许依赖固定θ及k−θΔ的有界范围。本版定量展开不覆盖θ=0或θ=1/2，也不声称对靠近端点的θ有一致误差；这两个端点的相变极限仍由v0.35.0覆盖。

| 新增源码 | 已验证内容 |
| --- | --- |
| [MovingOptimalScale.lean](DirectionA/MovingOptimalScale.lean) | 全部最优整数的取整误差≤1；连续根显式误差界；最终大度范围；所有最优参数统一有界误差及标准O(1) |
| [MovingConstantExpansion.lean](DirectionA/MovingConstantExpansion.lean) | 精确归一化余项恒等式、连续多项式紧盒估计、常数和实际图上确界的完整二阶Big-O展开 |

本版新增8个定理，累计审计1057个声明；177个证明模块全部由根库导入。A5.2.1列表着色、A5.2.2相变及A5.2.3定量展开均已验证；整篇仍有固定k更精细展开、A6其他模型及附属项目未完成。下方保留历史记录，以本版说明为准。

## v0.35.0：完整比例相变与真实图上确界极限

`moving_constant_limit` 对任意自然数序列 Δ_n、k_n，若 Δ_n→∞ 且实比值 k_n/Δ_n→θ，则证明真实的 mathlib `Filter.Tendsto` 极限：

```math
C_{\Delta_n,k_n}\longrightarrow\max\left\{\frac12,1-\theta\right\}.
```

不要求Δ_n单调。自然数参数保证比例非负；定理无需另加θ≥0假设。`moving_extremal_constant_limit` 将同一极限传至 `DominationTransfer.cDegenerate`，即对全部实际有限图支配比值取的上确界，最终正度数范围内使用已验证的共同精确常数定理。

| 比例范围 | 已验证结论 |
| --- | --- |
| θ<1/2 | 极限为1−θ，包含θ=0的端点 |
| θ=1/2 | 极限为1/2 |
| θ>1/2 | `moving_constant_eventually_eq_half`：常数最终恒等于1/2 |
| 固定k、Δ→∞ | `fixed_parameter_constant_limit`：常数趋于1 |

证明先在有限参数上给统一上界和可用于任意固定整数a的下界：

```math
C_{\Delta,k}\le\max\left\{\frac12,1-\frac{k}{\Delta}\right\},\qquad
1-\frac{k}{\Delta}-\left(\frac{2}{a+1}+\frac{2a}{\Delta}\right)
\le C_{\Delta,k}.
```

上界要求Δ≥1；下界要求整数a≥1、a+k+1≤Δ及2a≤Δ。`moving_candidate_gap` 给精确有理差值，所有分母正性及整数允许范围均有证明。

当θ<1/2时，对每个严格小于1−θ的测试下界，先选择足够大的固定a使2/(a+1)小于余量，再由Δ→∞得到2a/Δ→0及最终允许范围；`moving_constant_eventually_gt` 给最终下界。上半区由半数下界和连续的max上包络夹逼。全过程使用实数极限和实际有限最大值，无数值模拟或额外极限假设。

| 新增源码 | 已验证内容 |
| --- | --- |
| [MovingParameterBounds.lean](DirectionA/MovingParameterBounds.lean) | 候选精确差值、非半数严格上界、全部参数统一上界及固定候选下界 |
| [MovingParameterLimit.lean](DirectionA/MovingParameterLimit.lean) | 下半区最终下界、全部比例相变、严格上半区最终平台、实际图上确界及固定k极限 |

本版新增10个定理，累计审计1049个声明；175个证明模块全部由根库导入。本版没有验证A5.2.3的O(1)最优参数误差、平方根二阶项或O(Δ⁻¹)余项；固定k的更精细展开也仍待完成。下方保留历史版本，以本版说明为准。

## v0.34.0：多缺陷放大与实际修复距离

`ordinaryHalfDeletionDistance G` 直接取实际删除集基数的最小值，目标为剩余无孤立点且普通支配数达到半阶。可行性、达到最小值的实际删除集及任意可行集下界均已证明；允许原图含孤立点。两侧删除的精确等价及真实余图同构给出：

```math
d_{\mathrm{half}}(G\sqcup H)=d_{\mathrm{half}}(G)+d_{\mathrm{half}}(H),\qquad
d_{\mathrm{half}}(G)\le6\delta_{\mathrm{ordinary}}(G)
\quad(G\text{ 无孤立点}).
```

`ordinaryHalfAfterDeletion_iff_models` 与 `ordinaryHalfDeletionDistance_model_spec` 证明：给定原图最大度≤Δ、Δ≥1，这个实际距离也是删除后所有真实分量属于单叶冠/C₄并满足继承度界的精确最小值。定义没有把最终模型同构或距离等式作为假设。

`multiDefectFamily t N` 由真实不交并递归构造 tC₇⊔N K₂，已验证最大度≤2、无孤立点，以及：

```math
|V|=7t+2N,\qquad\gamma=3t+N,\qquad
\delta_{\mathrm{ordinary}}=\frac t2,\qquad
d_{\mathrm{half}}=\min|X|=3t=6\delta_{\mathrm{ordinary}}.
```

两个最小值分别对应无孤立半数目标及真实单叶冠/C₄分量模型目标。删点下界由原始各份C₇的实际左右限制与基数求和归纳得到；上界来自已验证的普遍6倍删除定理，实际最优集及余图模型同时返回。

`exists_arbitrarily_near_half_multidefect_family` 对任意ε>0、阶数下界B和缺陷份数下界T，返回t≥max(1,T)及N，使n≥B、γ≥(1/2−ε)n，且实际最小删点数恰为3t。绝对亏损和距离因而可任意增长，相对亏损仍可任意小。`multiDefectFamily_model_coefficient_sharp` 对t≥1与c<6证明每个实际模型删除集都严格超过c倍实际亏损。

| 新增源码 | 已验证内容 |
| --- | --- |
| [OrdinaryDeletionAdditivity.lean](DirectionA/OrdinaryDeletionAdditivity.lean) | 实际左右删点目标等价；最小距离定义、达到性、下界、精确不交并可加性及模型目标等价 |
| [MultiDefectOrdinarySharpness.lean](DirectionA/MultiDefectOrdinarySharpness.lean) | tC₇⊔N K₂的实际阶数、支配数、亏损、最小删点数和距离；任意大、任意近半数且绝对缺陷无界的最优反例 |

本版新增23个定理，累计审计1039个声明；173个证明模块全部由根库导入。普通目标的多缺陷放大已完成，A6其他目标族的距离下界及A5等仍需继续。下方保留历史记录，以本版说明为准。

## v0.33.0：分量可加性与近半数最优反例族

`gammaK_eq_sum_components` 和 `gammaOrd_eq_sum_components` 对任意实际有限简单图证明：

```math
\gamma_k(G)=\sum_{C\in\mathrm{Comp}(G)}\gamma_k(G[C]),\qquad
\gamma(G)=\sum_{C\in\mathrm{Comp}(G)}\gamma(G[C]).
```

此前只有“分量最小值之和≤全图最小值”。本版逐实际分量选择最优支配集并拼接，验证支配性、退化性及基数求和；退化性的拼接依赖真实邻点不能跨分量，已证明分量限制前后的实际度数相等。无需无孤立点假设。

`sevenPaddingFamily N` 是实际 G_N=C₇⊔N K₂，最大度≤2、无孤立点。已验证：

```math
|V(G_N)|=7+2N,\qquad\gamma(G_N)=3+N,\qquad
\delta_{\mathrm{ordinary}}(G_N)=\frac12,\qquad
\min|X|=3=6\delta_{\mathrm{ordinary}}(G_N).
```

最小值针对实际单叶冠/C₄剩余分量模型；无孤立普通半数目标同样至少需要删3点。相对亏损 δ/n=1/(14+4N)，随填充分量增加可任意小。

`ordinaryHalfAfterDeletion_disjoint_sum_left` 验证：实际不交并删点后达到无孤立半数目标，则原始左块删去其真实限制后也达到该目标。证明构造剩余图的实际不交并同构，并用另一个无孤立块的普通半数上界；附加 K₂ 无法抵消 C₇ 的实际删点下界。整图费用至少为左块费用，而此前一般图上界给实际费用≤3，因此最小费用恰为3。

`exists_arbitrarily_near_half_sharp_family` 对每个 ε>0 和任意自然数阶数下界 B，给出实际参数 N，使 n≥B、γ(G_N)≥(1/2−ε)n，且仍有最小删点数3的真实分量模型证书。`near_half_ordinary_coefficient_sharp` 进一步对每个 c<6，证明这些条件下任何实际模型删除集 X 都满足 card(X)>c·δ(G_N)。这是直接量化的任意近半数与任意大图结论，未把极限或数值试验当作假设。

| 新增源码 | 已验证内容 |
| --- | --- |
| [ComponentAdditivity.lean](DirectionA/ComponentAdditivity.lean) | 实际分量选集拼接、基数、支配性、退化性；普通及全部 k 退化支配数可加性 |
| [OrdinaryDisjointSum.lean](DirectionA/OrdinaryDisjointSum.lean) | 实际不交并的支配数、无孤立与度界；删点交换同构；半数目标向原始块限制 |
| [NearHalfOrdinarySharpness.lean](DirectionA/NearHalfOrdinarySharpness.lean) | C₇⊔N K₂ 的实际参数与精确最小删点数；任意大、任意近半数图中的系数6下界 |

本版新增29个定理及1个实际剩余图同构审计，累计审计1016个声明；171个证明模块全部由根库导入。A6尚未全部完成：多份缺陷同时放大、其他目标图族的距离下界及一般线性阶反例仍需后续处理。下方保留历史版本，以本版说明为准。

## v0.32.0：C₇ 见证普通删点系数 6 精确最优

`sevenCycle` 是顶点集 Fin 7、按模 7 相邻的实际简单图，已验证无孤立点且每点度数为 2。普通支配数及亏损为：

```math
\gamma(C_7)=3,\qquad
\delta_{\mathrm{ordinary}}(C_7)=\frac72-3=\frac12,\qquad
\min|X|=3=6\delta_{\mathrm{ordinary}}(C_7).
```

这里的最小删除同时针对两个实际目标：剩余无孤立点且每个普通支配集至少含半数顶点；或每个剩余真实可达分量同构于单叶冠/C₄，并保留底图度界。

`sevenCycle_small_deletion_certificate` 用 Lean 内核有限检查每个至多删两点的集合：若剩余图无孤立点，则存在实际普通支配集严格小于半阶。删除 {0,1,2} 后的实际四点路径满足半数目标，另由已验证的一般结构删除上界得到最小大小恰为 3 的实际模型删除集。`halfModelAfterDeletion_ordinary_half` 将纯结构目标接到实际无孤立半数目标，不预设剩余支配数等式。

把这个具体见证与此前普遍系数 6 的上界合并，得到：

```math
\text{普通半数目标的统一删点系数 }c\text{ 有效}\iff c\ge6,\qquad
\text{普通分量模型目标的统一删点系数 }c\text{ 有效}\iff c\ge6.
```

对应 `ordinary_half_deletion_coefficient_iff` 与 `ordinary_model_deletion_coefficient_iff`；系数定义直接量化所有有限无孤立简单图、实际删除集和原图真实普通亏损，模型版本同时量化最大度界。小图有限计算仅用于这个具体反例，由 Lean 内核验证，不使用 `native_decide` 或外部计算结果作为假设。一般图上界仍来自此前的结构证明。

| 新增源码 | 已验证内容 |
| --- | --- |
| [SevenCycleCertificates.lean](DirectionA/SevenCycleCertificates.lean) | 实际 C₇、度2、无孤立点、普通支配数界、全部至多删两点见证及删三点可行证书 |
| [OrdinarySixSharpness.lean](DirectionA/OrdinarySixSharpness.lean) | 结构模型推出无孤立半数目标；C₇ 实际最小删除数3；两个统一删点系数均精确以6为下界且达到 |

本版新增 16 个定理及 1 个实际七圈图构造审计，累计审计 986 个声明；168 个证明模块全部由根库导入。本版没有完成不交并放大后的近等号反例族或 A6 的其他目标删点距离，它们仍为后续工作。下方保留历史记录，以本版说明为准。

## v0.31.0：一般性质的完整半数等号分类

对实际有限无孤立简单图 G、最大度≤Δ、1≤Δ≤2k+3，性质 P 满足：

```math
\mathcal D_k\subseteq\mathcal P
\subseteq\{K_{k+2}\text{-free selected subgraphs}\}.
```

`sandwich_half_equality_iff_connectedComponents` 证明性质的实际最小支配数取半数，当且仅当每个实际连通分量满足 `HalfRangeComponentModel`；`sandwich_half_equality_iff_gammaK` 同时连接退化支配的半数等号：

```math
\gamma_{\mathcal P}(G)=\frac{|V(G)|}{2}
\quad\Longleftrightarrow\quad
\gamma_k(G)=\frac{|V(G)|}{2}.
```

| 参数范围 | 等号图的实际分量模型 |
| --- | --- |
| Δ≤2k+2 | 单叶冠（底图最大度≤Δ−1）或 C₄ |
| k≥1、Δ=2k+3 | 上述普通模型或双叶冠 cor(K_(2k+2),2) |
| k=0、Δ=3 | 普通模型或四个六点图 T₀–T₃ |

模型分支均沿用现有度条件，右侧只包含结构与真实图同构。必要性由 γ_P≤γ_k≤n/2 及已有分类推出。充分性对全图任意 P 支配集 D，逐实际分量限制其支配性和禁止团条件：普通模型以普通支配下界支付半阶；临界双叶冠使用禁止 K_(k+2) 的核心大小约束；独立分支将禁止 K₂ 转成实际 0 退化性。实际分量阶数和 D 的限制基数分别求和还原 n 与 card(D)。整个过程不将“D 满足 P”限制到分量，因而不偷用 P 的遗传性或分量并封闭性。

`sandwich_half_zero_deficit_iff_connectedComponents` 给性质零亏损版本。`propertyFamily_half_equality_iff_connectedComponents` 直接连接 `DominationTransfer.PropertyFamily`、`ContainsDegenerate`、`ForbidsClique` 和实际 `gammaP`，可行性由下夹逼条件导出。

| 新增源码 | 已验证内容 |
| --- | --- |
| [PropertyModelLower.lean](DirectionA/PropertyModelLower.lean) | 禁止团条件沿同构与实际分量限制传递；禁止 K₂ 推出 0 退化；各模型任意可行支配集半阶下界及实际分量求和 |
| [PropertyHalfEquality.lean](DirectionA/PropertyHalfEquality.lean) | 性质半数上界；与 γ_k 等号的 iff；全部实际连通分量分类 iff；零亏损和 PropertyFamily 接口 |

本版新增 13 个定理，累计审计 969 个声明；166 个证明模块全部由根库导入。此前一般性质的实际删除与近等号推论继续有效，旧版本所列半数等号反向缺口已补齐。下方保留历史记录，以本版覆盖说明为准。

## v0.30.0：一般性质的实际删点稳定性

对实际有限图 G，令 P 为选集性质，假设每个 k 退化选集均满足 P。性质可行支配集的存在性由 `property_dominating_feasible` 证明；`gamma G P hf` 是其实际最小支配集基数。`property_gamma_le_gammaK` 验证：

```math
\gamma_{\mathcal P}(G)\le\gamma_k(G),\qquad
d_{\mathcal P}(G)=C_{\Delta,k}|V(G)|-\gamma_{\mathcal P}(G)
\ge C_{\Delta,k}|V(G)|-\gamma_k(G).
```

`exists_property_corona_deletion` 对 Δ≥2k+4 给实际 X，满足大小≤K̂·d_P，且每个剩余真实可达分量显式同构于最优叶冠图，K̂ 与此前精确常数相同。

半数范围统一为 `exists_property_half_range_deletion`，对 1≤Δ≤2k+3 给实际 X，满足：

```math
|X|\le H_{\Delta,k}\left(\frac{|V(G)|}{2}-\gamma_{\mathcal P}(G)\right),\qquad
H_{\Delta,k}=\begin{cases}
6(\Delta-1),&\Delta\le2k+2,\\
60,&k=0,\ \Delta=3,\\
Q_k,&k\ge1,\ \Delta=2k+3.
\end{cases}
```

剩余实际分量统一满足已有 `HalfRangeComponentModel`，自动区分非临界单叶冠/C₄、独立临界四个六点例外和 k≥1 临界双叶冠。Δ=1 时系数为零。非半数及全部半数分支均有实际费用≤对应系数·εn 的近等号推论。

结构删除推广只使用“包含全部 k 退化选集”，因此论文夹逼条件中的禁止 K_(k+2) 假设在这些定理中可以省略。禁止团条件仍关系到共同精确极值、等号结构的反向充分性；本版没有把任意环境相关性质在剩余图上的支配数取等作为结论。

| 新增源码 | 已验证内容 |
| --- | --- |
| [PropertyDeficitTransfer.lean](DirectionA/PropertyDeficitTransfer.lean) | 性质可行性、实际最小值比较、精确及半数亏损比较、εn 预算 |
| [PropertyStability.lean](DirectionA/PropertyStability.lean) | 非半数/非临界/正 k 临界/独立临界实际删除及近等号推论；全部半数范围统一定理及系数非负性 |

本版新增 16 个定理，累计审计 956 个声明；164 个证明模块全部由根库导入。下方保留历史版本记录，以本版说明及对应表为准。

## v0.29.0：独立临界稳定性及 60 系数

`exists_cubic_independent_model_deletion` 对无孤立点有限简单图、最大度≤3，内部构造实际删除集 X，并证明：

```math
|X|\le60\delta_0(G),\qquad
\delta_0(G)=\frac{|V(G)|}{2}-i(G),\qquad i(G)=\gamma_0(G).
```

每个实际剩余可达分量满足 `CubicIndependentModel`：显式同构于底图最大度≤2 的单叶冠、C₄ 或 T₀/T₁/T₂/T₃。这个目标谓词只含模型与图同构，不含预设独立支配数等式。`near_half_cubic_independent_model_deletion` 将 i(G)≥(1/2−ε)n 转为实际费用≤60εn，并返回相同真实分量结论。

本版使用内部边数最少的实际最小普通支配核心。最大度≤3 时，每个非孤立核心必须有原始核心度 1、两个分配点，因此所有正权好点都已经处于原始 K₂ 完全分量，无需交换打包来纯化非完全好块。坏核心只能是原始孤立的分配数 2 或 3 的点。`cubic_purification_split_budget` 证明实际第一阶段删除费用≤6L，`cubic_purification_remaining_deficit` 证明实际剩余图 R 无孤立点且 0≤δ₀(R)≤4δ₀(G)。

外部匹配必须区分 k≥1 的情形：本版只匹配同归属外部边和不同正权核心块之间的外部边，允许同一六点块的两侧之间保留交叉边。`CubicForbiddenPair` 精确定义允许匹配的两种类型，`cubicForbiddenGraph` 为真实子图。原始样本每块选择一个核心，同归属未覆盖概率为 1/2、跨块为 1/4，故得到原图公共预算 L+T+card(M)/4≤δ₀(G)。纯化加匹配整块删除合计费用≤48δ₀(G)。

关键改进是六点坏块无需再删除。`least_edge_owned_replacement_lower` 证明一般交换界：如果一个归属整块含核心边，且某独立支配替换集合不邻接块外核心，那么替换集合必须严格大于原块核心数。块外顶点继续由原归属核心支配，允许外部点之间存在跨块边。若某个干净六点块属于存在两点独立支配集的非标准模式，该交换将保留或减少核心大小并严格减少内部边数，违反核心选择。因此 `cubic_clean_six_exception_iso` 在没有全图取等假设时，就证明原始完整六点块已显式同构于四个标准模型之一。

| 删除环节 | 本版实际费用与结论 |
| --- | --- |
| 坏核心纯化 | ≤6L；与下一行共用原图预算 |
| 同归属／跨块外部匹配 | 与纯化合计≤48δ₀(G)；真实极大匹配、实际整块删除、禁止类型边清除 |
| 零权交叉边 | 复用实际两色交叉见证计数，费用≤12δ₀(R)，保留 δ₀(R)≤δ₀(G)+x/2 |
| 非标准六点坏块 | 费用 0；普通最小且内部边最少的核心已排除这些模式 |
| 零权内部修复 | 费用 0；通用最小核心替换已给零权诱导图的普通半数模型 |
| 总计 | 实际最终删除费用≤60δ₀(G)，改进 H.17 原稿 1542 |

最终合并保留实际净化数 x≤6L，而不将各环节分别支付完整亏损。由 δ₀(R)≤δ₀(G)+x/2 和原图公共预算，实际总费用满足 x+12q+12δ₀(R)≤42L+12q+12δ₀(G)≤60δ₀(G)。

最终删除集仍为实际纯化、匹配端点所属完整块及交叉块删除之并。零权部分完整保留，正权块整块保留或删除。`cubic_final_positive_closed` 只排除跨块外部边，保留单个六点块中合法的两侧交叉边；原始六点模型通过实际可达分量同构传至剩余图，未错误要求其外部点整体独立。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [CubicPurification.lean](DirectionA/CubicPurification.lean) | 次三次原始非孤立核心全好、无非干净好块、6L 实际净化费用及剩余亏损≤4δ₀ |
| [CubicForbiddenMatching.lean](DirectionA/CubicForbiddenMatching.lean) | 精确禁止边子图、实际频率≥1/4、公共预算、极大匹配及纯化/匹配总费用≤48δ₀ |
| [CubicSixWitness.lean](DirectionA/CubicSixWitness.lean) | 一般归属块独立替换下界、六点下界及无取等假设的四模型同构 |
| [CubicFinalStability.lean](DirectionA/CubicFinalStability.lean) | 保留合法块内交叉边的闭合性、实际分量同构、完整 H.17 的 60δ₀ 删除及近半数推论 |

本版新增 23 个定理及 1 个带证明字段的禁止边子图构造审计，累计审计 940 个声明；162 个证明模块全部由根库导入。此前 H.13 的 81048 系数保持已验证；一般性质推广、C₇ 最优性、A5–A6 及附属接口仍待继续。以下保留历史版本记录，以本版覆盖说明为准。

## v0.28.0：完整临界实际删除及改进常数

`exists_critical_model_deletion` 对无孤立点有限简单图、k≥1、最大度≤2k+3，内部构造实际删除集 X，并证明：

```math
|X|\le Q_k\delta_k(G),\qquad
\delta_k(G)=\frac{|V(G)|}{2}-\gamma_k(G).
```

每个剩余真实可达分量满足纯结构谓词 `CriticalComponentModel`：显式同构于单叶冠 cor(H,1)（底图最大度≤2k+2）、C₄ 或双叶冠 cor(K_(2k+2),2)。右侧不含支配数等式假设。`near_half_critical_model_deletion` 给同一模型的费用≤Qₖεn 近半数推论。

令 d=2k+1，m=2k+2，Δ=2k+3，h=2Σ_(j=0)^3(d−1)^j。沿用上一版 A=2d[Δ+1+3d(d−1)]、B=12hd²、P=max{A,B}，本版定义实际有限平均概率和最终系数：

```math
p=\frac{k}{2(2k+1)},\qquad
Q_k=\max\{A,B,6m/p\}+3m^2(1+P/2).
```

| 关键结果 | 本版实际验证内容 |
| --- | --- |
| 正权匹配的原图公共预算 | L+T+p·card(M)≤δₖ(G)，没有为这一部分再次放大剩余亏损 |
| 正权外部边整块删除 | 真实极大匹配及端点所属完整原始块删除，剩余正权外部点独立 |
| 零权交叉边费用 | 实际交叉块删除费用≤3m²δₖ(R)，R 为第一阶段真实剩余图 |
| 交叉费用中的颜色数 | 零权见证端点另有自身核心与正权外点两个邻点，因此在该端点集内至多度 Δ−2，可用 m=Δ−1 色 |
| 最终真实分量 | 零权部分完整保留并保持单叶冠/C₄ 模型；其余完整正权块显式同构双叶冠 |
| k=1、最大度≤5 | `exists_critical_model_deletion_five_one` 给实际 X，费用≤81048δ₁(G)，并给全部剩余真实分量同构 |

改进不是只核对一个数值。`CriticalCoreSamples` 为全部原始干净正权完全块建立有限乘积样本空间，每块均匀选择 k+1 个核心，并由实际核心最优选择实现。`CriticalMatchingBudget` 证明同归属、同块不同归属、跨块的真实未覆盖频率下界；`critical_matching_common_budget` 接入全图匹配节省，和原始 L/T 共同预算合并。

交叉边方面，`critical_cross_family_saving` 将独立零权端点强制保留在零权图的实际半数独立支配集中，再在每个指定正块避开其归属核心，并在真实纯化剩余图中补全可行支配集。每个指定正块省去一点；同一个零权端点允许同时服务多个正块，因此计数不需要额外的 Δ 重数因子。端点在相关集合中已有两个外邻点，着色只需 Δ−1 色。最终删除这些有交叉边的完整正块，零权部分保持完整。

`critical_final_component_models` 将五个实际结构条件接成最终同构：包含纯化删除、保留全部零权点、正块整进整出、清除正权外部边、清除零权交叉边。`exists_critical_model_deletion` 在内部构造并验证这些条件；没有将小删除集、无跨边或目标分量模型作为最终定理的预设条件。

| 新增源码 | 已验证内容 |
| --- | --- |
| [CriticalCoreSamples.lean](DirectionA/CriticalCoreSamples.lean) | 实际完整正块、有限均匀样本族和全核心最优选择实现 |
| [CriticalUncoveredEvents.lean](DirectionA/CriticalUncoveredEvents.lean) | 私有归属邻点、真实未覆盖事件等价及保留正权外部点 |
| [CriticalMatchingBudget.lean](DirectionA/CriticalMatchingBudget.lean) | 实际频率、p=k/[2(2k+1)] 及原图公共匹配预算 |
| [CriticalMatchingDeletion.lean](DirectionA/CriticalMatchingDeletion.lean) | 极大匹配、实际整块删除、费用和零权保留 |
| [CriticalZeroGeneralReplacement.lean](DirectionA/CriticalZeroGeneralReplacement.lean) | 无全图取等假设的零权独立强制族和好核心无交叉邻接 |
| [CriticalZeroCrossExclusion.lean](DirectionA/CriticalZeroCrossExclusion.lean) | 纯化余图分区、实际多交叉证书补全及节省预算 |
| [CriticalCrossDeletion.lean](DirectionA/CriticalCrossDeletion.lean) | 实际交叉块集合、端点着色、总费用、零权保留及跨边清除 |
| [CriticalFinalComponents.lean](DirectionA/CriticalFinalComponents.lean) | 实际余图闭合性、零权分量与双叶冠分量的完整显式同构 |
| [CriticalFinalStability.lean](DirectionA/CriticalFinalStability.lean) | 全部阶段实际合并、完整 H.13、近半数推论和 k=1 的 81048 实例 |

本版新增 65 个定理及 2 个带证明字段的分量同构构造审计，累计审计 916 个声明；158 个证明模块全部由根库导入。完整 k≥1 临界稳定性已完成；k=0 的独立临界稳定性、一般性质推广、C₇ 最优性及 A5–A6 仍待继续。以下保留历史版本记录，以本版覆盖说明为准。

## v0.27.0：临界正权核心纯化与实际剩余亏损

设 G 无孤立点，最大度≤Δ=2k+3，k≥1。记 d=2k+1，h=2Σ_(j=0)^3(d−1)^j，δₖ=n/2−γₖ(G)。`exists_critical_core_purification` 从实际普通最小且内部边数最少的核心分配构造删除集 X，证明 H.14 的费用：

```math
|X|\le P\delta_k(G),\qquad
P=\max\{2d[\Delta+1+3d(d-1)],\;12hd^2\}.
```

分配数为 1 的核心组成零权集；正权好核心定义为分配数 2、原始核心度 d 的点。其他正权核心为坏点。删除全部坏核心整块，以及不属于原始全好完全分量的好核心整块。`critical_bad_core_card_budget` 由真实局部损失 L 证明坏核心数≤2dL；坏核心度≤d−1，零权核心度为 0，二者在近坏计数中分别处理。

临界度 d=2k+1 不满足此前 A3 多项式工具的度数门槛 2k+2，本版单独补齐边界积分公式与实际图增益：

```math
\lambda_{\mathrm{crit}}=\frac{1}{4d^2},\qquad
t\le4d^2T.
```

这里 T 是原始分配的实际选择盈余，t 是 Lean 内部构造的极大不交缺陷块数。`critical_nontwin_graph_gain` 将积分下界连接到真实非孪生边的平均修复收益；`exists_critical_defect_packing` 同时给出极大族、覆盖和预算。半径三覆盖再将交换删除费用控制在 12hd²T，和坏点局部费用共同使用 L+T≤δₖ 的原始预算，得到 Pδₖ；没有重复支付两次完整亏损。

`critical_retained_core_types`、`critical_clean_core_component_iso` 和 `critical_clean_block_retained` 对原图证明：每个保留核心要么是原始孤立零权核心，要么属于原始完整 K_(2k+2) 核心分量，且该分量的全部分配点整块保留。`critical_clean_private_blocks` 验证每个此类核心的两分配点在原图中确为私有邻点、核心邻域已饱和；这些结论不要求原图取等。

**这里的完全分量是原始核心诱导图的分量，尚未断言整个剩余图已经是目标叶冠图。** 正权外部点之间、正权外部点与零权部分之间仍可能有附加边，需要后续实际删除步骤。

本版还证明一般图删点转移：任意诱导剩余图的可行支配集，只需在旧集合与删除集的并内补全，就能支配原图，因此 γₖ(G)≤γₖ(G−X)+card(X)。`owned_core_deletion_no_isolates` 验证整块删除仍保留每个剩余点的核心/伙伴；`critical_purification_remaining_deficit` 进而对实际 R=G−X 得到 H.15：

```math
0\le\delta_k(R)\le\delta_k(G)+\frac{|X|}{2}
\le\left(1+\frac{P}{2}\right)\delta_k(G).
```

零权部分也有一个可复用结论：`critical_zero_models_without_equality` 将 v0.25.0 的通用最小核心整块替换引理接入，直接证明其诱导图已属于普通半数等号模型，不要求临界取等；`critical_zero_vertices_preserved` 证明该部分完整保留。后续只删除正权块时，零权内部图无需再支付一次修复费用，但跨部分附加边仍需处理。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [CriticalBadCoreBudget.lean](DirectionA/CriticalBadCoreBudget.lean) | 实际好/坏核心、坏点度界、局部损失间隙、坏点数及近坏度数预算 |
| [CriticalSwitchGain.lean](DirectionA/CriticalSwitchGain.lean) | 更宽门槛的真实积分恒等式、临界积分值及非孪生边实际增益 1/(4d²) |
| [CriticalDefectPacking.lean](DirectionA/CriticalDefectPacking.lean) | 内部极大打包、全部候选覆盖、t≤4d²T 和交换整块删除费用 |
| [CriticalPurificationBudget.lean](DirectionA/CriticalPurificationBudget.lean) | 实际第一阶段删除集、同一 L/T 预算、H.14 的 Pδₖ 费用及 P(1)=3240 |
| [CriticalPurificationStructure.lean](DirectionA/CriticalPurificationStructure.lean) | 原始完整核心 K_(2k+2) 同构、私有分配点、整块保留、零权模型及实际存在定理 |
| [GraphDeletionTransfer.lean](DirectionA/GraphDeletionTransfer.lean) | 一般图 γₖ 删点转移、剩余阶数、整块保留无孤立点及实际 H.15 |

新增 35 个定理，累计审计 849 个声明；149 个证明模块全部由根库导入。本版完成临界第一阶段和剩余亏损控制；最终临界稳定性仍未完成。以下保留历史版本记录，以本版覆盖说明为准。

## v0.26.0：保留匹配的实际删除与线性费用

设有限简单图 G 有实际完美匹配 `PerfectPairing G`，最大度≤Δ，Δ≥1；δₖ 为实际 k-退化支配数对应的半数亏损，独立支配对应 k=0。本版对 k≥1 和 k=0 分别构造实际删除集 X，验证：

```math
|X|\le6(2\Delta-1)\delta_k(G),\qquad
\delta_k(G)=\frac{|V(G)|}{2}-\gamma_k(G).
```

| 情形 | 原稿系数 | 本版已验证系数及剩余图 |
| --- | --- | --- |
| H.7：k≥1 | 6(2Δ−1)³ | 6(2Δ−1)；仍有实际完美匹配，每个真实分量显式同构单叶冠/C₄，继承底图度界 |
| H.8：独立支配 k=0 | 6(2Δ−1)² | 6(2Δ−1)；仍有实际完美匹配，实际 γ₀ 恰为剩余阶数一半 |

`exists_pairing_degenerate_model_deletion` 和 `exists_pairing_independent_half_deletion` 返回删除集、实际匹配存在性以及各自的结构／精确数值结论。独立情形的结论为：

```math
2\gamma_0(G-X)=|V(G-X)|.
```

本版没有把独立情形的剩余图断言为单叶冠/C₄；独立等号允许更广的结构。两个近半数推论同时给出费用≤6(2Δ−1)εn 的实际删除集。

证明从全部有效节省三元组中内部构造极大分离族 F，取其匹配封闭支撑并 S，已验证 card(S)≤6·card(F)、card(F)≤δₖ。关键是保留全部见证：同一目标配对的一份见证被破坏后，另一份可能仍在剩余图中存在。

实际删除集为 S、S 的全部外邻点及这些外邻点的匹配伴点之并。它对原匹配封闭，因此 `pairing_after_deletion` 将原匹配限制为剩余图的真实相邻对合。每个 S 中顶点的匹配伴点已在 S 内，故外邻点数≤(Δ−1)card(S)，删除费用≤(2Δ−1)card(S)。这些都是原图中的有限集合基数界。

剩余图中的任意见证提升到原图后，其整个支撑都避开删除集，因此与所有已选支撑不交且没有跨边；这与极大族的覆盖关系矛盾。该论证不要求原图中非节省配对的结构在删点后保持原样，也不需要为原始可节省目标逐个计数。

k≥1 时排除普通见证，调用已验证的无普通节省分量分类。独立情形只排除独立见证：`independent_nonsaving_pair_cover` 证明独立支配集若漏掉整条匹配边，其支配邻点必组成独立节省见证；因此任意独立支配集至少占一半，再与强制预选的半数上界合并，得到实际 γ₀ 等式。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [PairingDeletion.lean](DirectionA/PairingDeletion.lean) | 删除整匹配对后的实际匹配限制，剩余见证提升及支撑避开删除集 |
| [PairedNeighborhood.lean](DirectionA/PairedNeighborhood.lean) | 匹配封闭邻域扩张、外度≤Δ−1 和扩张费用≤(2Δ−1)card(S) |
| [SavingSupportCover.lean](DirectionA/SavingSupportCover.lean) | 全部普通/独立候选，支撑并≤6t，覆盖阻断所有剩余见证及实际亏损计费 |
| [IndependentNonsaving.lean](DirectionA/IndependentNonsaving.lean) | 漏掉匹配对产生独立见证、匹配覆盖基数下界及实际独立半数等号 |
| [PairingStabilityDeletion.lean](DirectionA/PairingStabilityDeletion.lean) | H.7/H.8 的实际删点、保留匹配、真实分量／半数等式及近半数推论 |

新增 28 个定理及 1 个带证明字段的实际匹配限制构造审计，累计审计 814 个声明；143 个证明模块全部由根库导入。临界范围的核心纯化及最终删除费用、一般性质推广、C₇ 最优性例证及 A5–A6 仍待继续。以下保留历史版本记录，以本版覆盖说明为准。

## v0.25.0：实际删点与改进后的普通／非临界稳定性

设 G 为无孤立点有限简单图，n 为顶点数。`exists_ordinary_half_deletion` 不要求最大度或预设完美匹配，构造实际删除集 X，使剩余图无孤立点、每个普通支配集至少占一半，并证明：

```math
|X|\le6\delta_{\mathrm{ord}}(G),\qquad
\delta_{\mathrm{ord}}(G)=\frac{n}{2}-\gamma(G).
```

在最大度≤Δ、Δ≥1 的假设下，`exists_ordinary_model_deletion` 对同一构造给出 `HalfModelAfterDeletion G X Δ`：每个剩余真实可达分量显式同构于单叶冠 cor(H,1)（底图最大度≤Δ−1）或 C₄（要求 Δ≥2）。这个结构谓词只含实际分量、模型和同构，不包含支配数等式。

接入 v0.24.0 的实际亏损转移，`exists_half_range_noncritical_deletion` 完成整个非临界范围 1≤Δ≤2k+2 的删除结论：

```math
|X|\le6(\Delta-1)\delta_k(G),\qquad
\delta_k(G)=\frac{n}{2}-\gamma_k(G).
```

Δ=1 单独验证普通亏损为零，因此返回的删除集必为空。`near_half_range_noncritical_deletion` 进一步由 γₖ≥(1/2−ε)n 给出实际删除集大小≤6(Δ−1)εn。上述定理覆盖混合分量和空图。

| 结论 | 原稿删除系数 | 本版已验证系数 |
| --- | --- | --- |
| H.10 一般无孤立点图的普通支配稳定性 | 2+12(2Δ−1)² | 6，费用不依赖最大度 |
| H.11 非临界 k-退化支配稳定性 | (Δ−1)[2+12(2Δ−1)²] | 6(Δ−1) |

改进来自最小核心的整块替换，而无需最大匹配归约或先做证书覆盖计数。取实际最小普通支配核心 C 的分配，a_c 为其分配外部点数；令 Z 为 a_c=1 的核心，保留这些核心及其分配点，其余整块删除。

`minimum_core_block_replacement_lower` 对任意 T⊆C 证明：T 的整块诱导图中，任意普通支配集至少有 card(T) 个点。证明把该支配集与 C∖T 合并，以支配原图，并应用 C 的真实最小性；允许原图存在跨块边。取 T=Z 后，保留图恰有 2·card(Z) 个点，且无孤立点，故能直接调用此前的普通半数等号分类。

删除费用由分配恒等式 Σ(a_c−1)=n−2γ(G) 支付。每个被删核心满足 a_c≥2，因此被删块大小 a_c+1≤3(a_c−1)，总费用≤6δₒ。形式化中实际定义 `ordinaryCoreDeletion K` 为保留点集的补集，证明其基数界，并通过等价顶点类型接入删点诱导图；没有把“存在小删除集”或剩余结构作为假设。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [MinimumCoreBlockReplacement.lean](DirectionA/MinimumCoreBlockReplacement.lean) | 任意整块的普通支配替换下界及单点分配保留图的半数下界 |
| [OrdinaryDeficitDeletion.lean](DirectionA/OrdinaryDeficitDeletion.lean) | 实际删除集、6δₒ 费用、剩余无孤立点、真实分量模型及普通近半数推论 |
| [NoncriticalHalfDeletion.lean](DirectionA/NoncriticalHalfDeletion.lean) | 6(Δ−1)δₖ 非临界实际删点定理、Δ=1 边界及近半数推论 |

新增 16 个定理，累计审计 785 个声明；138 个证明模块全部由根库导入。普通与非临界稳定性已完成；完美匹配 H.7/H.8 的直接退化／独立亏损删除界、临界定量稳定性及一般性质推广仍待继续。C₇ 对统一系数 6 的最优性论证尚未形式化，本版不把它计作已验证成果。以下保留历史版本记录，以本版覆盖说明为准。

## v0.24.0：非临界亏损转移与多证书节省

令 n 为顶点数，γ(G) 为实际普通支配数，γₖ(G) 为实际 k-退化支配数，δₒ=n/2−γ(G)，δₖ=n/2−γₖ(G)。`noncritical_ordinary_deficit_transfer` 对无孤立点有限简单图、最大度≤Δ、2≤Δ≤2k+2 证明：

```math
\delta_o(G)\le (\Delta-1)\delta_k(G).
```

证明使用内部边数最少的实际最小普通支配核心、分配权重恒等式及局部损失预算。`near_half_ordinary_deficit_transfer` 进一步将 γₖ≥(1/2−ε)n 转为 δₒ≤(Δ−1)εn。这是论文 H.11 的亏损转移环节；尚未把普通支配的完整删除定理接入。

匹配阶段使用图中实际相邻的对合 `PerfectPairing`。每份 `SavingWitness` 指定一个待省去的匹配对及支配它的两个点，`savingSupport` 加上这两个点的匹配伴点，构成至多六点、对匹配封闭的支撑。两个指定点允许重合；可行性及支配关系由图上的实际邻接证明。

| 支配类型 | 证书族要求 | 已构造的实际支配集 D 与预算 |
| --- | --- | --- |
| 普通支配 | 支撑两两不交；支撑之间允许有边 | 2·card(D)+2·t≤n，t≤δₒ |
| k≥1 的 k-退化支配 | 支撑两两不交且彼此无边 | D 为 k-退化，2·card(D)+2·t≤n，t≤δₖ |
| 独立支配 k=0 | 上一行条件，加上每份证书的两个指定点不相邻 | D 独立，2·card(D)+2·t≤n，t≤δ₀ |

其中 t 为所选证书数。目标匹配对的并恰有 2t 个点，证明保证不同证书不会重复节省同一匹配对，也不会预选该对中的点。`degenerate_biUnion_separated` 证明彼此无边的局部可行集合之并仍可行，随后由强制预选与避开定理构造全图 D。

`exists_disjoint_saving_packing` 和 `exists_separated_saving_packing` 对任意有限候选族内部构造最大基数的可行子族。每个未选候选分别与某个已选支撑相交，或与其相交/有跨边。三个组合定理同时返回该覆盖关系、实际 D 和亏损预算；不把极大性或预算作为预设前提。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [OrdinaryDeficit.lean](DirectionA/OrdinaryDeficit.lean) | 实际普通支配数、亏损、最小核心基数与分配权重恒等式 |
| [NoncriticalDeficitTransfer.lean](DirectionA/NoncriticalDeficitTransfer.lean) | 非临界概率间隙、局部损失控制及实际 δₒ≤(Δ−1)δₖ |
| [SavingCertificates.lean](DirectionA/SavingCertificates.lean) | 实际节省见证、匹配封闭六点支撑及强制预选条件 |
| [SeparatedDegeneracy.lean](DirectionA/SeparatedDegeneracy.lean) | 无跨边局部可行集合的并仍为 k-退化 |
| [PackedSavingBudget.lean](DirectionA/PackedSavingBudget.lean) | 多证书实际支配集与 k≥1、独立支配预算 |
| [SavingPacking.lean](DirectionA/SavingPacking.lean) | 实际极大分离族、相交/跨边覆盖及组合预算 |
| [OrdinarySavingPacking.lean](DirectionA/OrdinarySavingPacking.lean) | 普通支配只需支撑不交的实际打包、覆盖和预算 |

新增 35 个定理，累计审计 769 个声明；135 个证明模块全部由根库导入。本版完成证书打包及覆盖关系，尚未完成有界度覆盖计数、无完美匹配图的归约、实际删点集合和最终删除费用，也未完成临界范围的定量稳定性。以下保留历史版本记录，以本版覆盖说明为准。

## v0.23.0：完整半数等号分类及四个六点例外

`half_range_equality_iff_connectedComponents` 对无孤立点有限简单图、最大度≤Δ、1≤Δ≤2k+3 证明统一充要结论：

```math
\gamma_k(G)=\frac{|V(G)|}{2}
\quad\Longleftrightarrow\quad
\text{每个真实连通分量属于相应范围的下列模型。}
```

| 参数范围 | 允许的分量 |
| --- | --- |
| Δ≤2k+2 | 任意底图最大度≤Δ−1 的单叶冠 cor(H,1)，或 C₄（要求 Δ≥2） |
| Δ=2k+3、k≥1 | 上述单叶冠与 C₄，再加 cor(K_(2k+2),2) |
| k=0、Δ=3 | 上述单叶冠与 C₄，再加 T₀、T₁、T₂、T₃ |

右侧 `HalfRangeComponentModel` 只由数值范围、有限图及真实图同构定义，不含支配数等式。必要性包含原图分量的顶点双射及邻接双向证明；充分性用实际模型 γₖ、同构不变性和分量下界汇总。混合分量和空图均由同一接口处理。

六点模型从核心边 uv 出发，各有两个私有点 x₁,x₂ 与 y₁,y₂，同归属私有点之间无边。仅增加两组之间的交叉边：

| 模型 | 附加交叉边 | 独立支配数 | 全部最优集数 |
| --- | --- | --- | --- |
| T₀ | 无 | 3 | 2 |
| T₁ | x₁y₁ | 3 | 4 |
| T₂ | x₁y₁、x₁y₂ | 3 | 3 |
| T₃ | 全部四条，即 K₃,₃ | 3 | 2 |

`six_matrix_dichotomy` 穷尽四条可选交叉边的全部 16 种模式：每种要么有大小≤2 的实际独立支配集，要么在交换核心两侧、重标号各侧私有点后显式同构于某个标准模型。有限证明使用可计算判定和 Lean 内核归约，没有使用 native_decide。

该有限结论通过一般图论替换论证接入：`least_core_closed_block_independent_lower` 证明，若一个封闭核心块含边，用不超过原核心点数的独立支配集替换它，会违反普通支配最小性或内部边数最小性。因此真实临界六点块不可能属于“两点独立支配”分支。`critical_six_cross_iso` 将真实块中的两核心及每组私有点显式枚举为六点坐标，`critical_six_exception_reachable` 随后给出标准模型到原图真实可达分量的同构。

`cubic_independent_equality_iff_connectedComponents` 单独封装最大度≤3 的独立支配分类。`six_exception_gamma` 验证四模型的实际 γ₀=3；`mem_sixOptimalSets_iff` 证明有限计数对象恰为全部实际最优独立支配集，`six_exception_optimum_counts` 得到 2、4、3、2。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [SixVertexModels.lean](DirectionA/SixVertexModels.lean) | 六点图、四个标准交叉矩阵、16 模式内核验证和实际 γ₀=3 |
| [LeastCoreBlockReplacement.lean](DirectionA/LeastCoreBlockReplacement.lean) | 封闭含边核心块的独立替换下界，排除实际六点块的小支配证书 |
| [SixBlockIsomorphism.lean](DirectionA/SixBlockIsomorphism.lean) | 真实核心及私有点枚举、实际交叉矩阵及完整邻接同构 |
| [SixExceptionClassification.lean](DirectionA/SixExceptionClassification.lean) | 有限重标号同构、四例外必要性与原图真实分量同构 |
| [CubicIndependentClassification.lean](DirectionA/CubicIndependentClassification.lean) | 最大度≤3 独立支配的纯结构模型、充分性及完整 iff |
| [HalfRangeClassification.lean](DirectionA/HalfRangeClassification.lean) | A4.1.1 全参数范围统一充要分类 |
| [SixExceptionOptima.lean](DirectionA/SixExceptionOptima.lean) | 全部最优独立支配集与精确计数 2、4、3、2 |

新增 21 个定理及 1 个带证明字段的图构造审计，累计 734 个声明；128 个证明模块全部由根库导入。本版完成的是 A4.1.1 全部等号图分类及上述最优集计数；A4 的完整定量稳定性仍待后续验证。以下保留历史版本记录，以本版覆盖表为准。

## v0.22.0：临界 k≥1 的完整充要分类

对无孤立点有限简单图 G，假设 k≥1、最大度≤2k+3。`critical_equality_iff_connectedComponents` 证明

```math
\gamma_k(G)=\frac{|V(G)|}{2}
\quad\Longleftrightarrow\quad
\text{每个连通分量同构于 }C_4,\quad
\mathrm{cor}(H,1),\quad\text{或 }\mathrm{cor}(K_{2k+2},2),
\qquad \Delta(H)\le2k+2.
```

这里的 `CriticalComponentModel` 只包含图同构和底图度界，不含支配数等式或结论作为假设。底图 H 允许任意有限简单图，混合类型分量和空图均由通用汇总处理。必要性从原图条件构造普通最小且内部边最少核心、选择、分块和真实分量同构；充分性使用模型实际支配数、同构不变性与分量下界，再合并既有半数上界。

`forest_five_equality_iff_components` 给出 k=1 的实例：最大度≤5 的无孤立点图，森林支配数达到半数，当且仅当每个分量是 C₄、底图最大度≤4 的单叶冠，或 cor(K₄,2)。

本版完成的外部边排除分为两条路线：

1. 在指定正权完全块内替换最优核心选择，保持其他块不变。不同块可各避开一个归属核心；k≥1 时同块也能同时避开两个归属核心。未被所选核心覆盖的外部边使独立补全严格节省一个顶点，与实际半数等号矛盾。
2. 对零权部分 W₀，构造包含任意指定点 y 的半数独立支配集。用它替换零权核心，证明原图普通支配大小和核心内部边数都保持最小。若正权私有点连到 y，新的核心会使它失去私有性，违反非孤立最小边核心至少有两个私有邻点。

因此 W₀ 对原图邻接封闭，正权完全块连同全部归属点也对原图邻接封闭。`closed_induced_component_iso` 显式把封闭诱导图中的分量映到原图真实可达分量。`critical_fullBlock_reachable_iff` 精确识别整个正权分量，其顶点数为 3(2k+2)。

`private_block_corona_iso` 是不依赖高于半数参数的通用结构接口；它使用实际核心枚举、每组私有点枚举和全部邻接双向证明，构造标准冠图的顶点双射。k≥1 时全部正权外部点独立，因此 `critical_positive_corona_reachable` 给出到原图真实可达分量的 cor(K_(2k+2),2) 同构。

下述分离结论也覆盖 k=0：不同正权块之间无外部边，正权私有点到 W₀ 无边，每个完整正权块是原图的一个真实六点分量。但同块不同归属的交叉边在 k=0 下仍可存在，后续需将其分类为四个例外。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [CriticalBlockChoices.lean](DirectionA/CriticalBlockChoices.lean) | 指定块替换、避开两个归属核心的最优选择及范围条件 |
| [CriticalExternalEdges.lean](DirectionA/CriticalExternalEdges.lean) | 未覆盖外部边严格节省、跨块边排除及 k≥1 全正权外部独立 |
| [CriticalZeroCoreReplacement.lean](DirectionA/CriticalZeroCoreReplacement.lean) | 零权强制独立最优集、替换保持普通最小及最少内部边 |
| [CriticalZeroSeparation.lean](DirectionA/CriticalZeroSeparation.lean) | 私有点到 W₀ 的边排除、W₀ 在原图中的封闭性 |
| [CriticalBlockSeparation.lean](DirectionA/CriticalBlockSeparation.lean) | 完整正权块封闭、真实可达集和精确阶数 |
| [ClosedInducedComponents.lean](DirectionA/ClosedInducedComponents.lean) | 封闭诱导图与原图分量显式同构、零权原图分量模型 |
| [CriticalCoronaComponents.lean](DirectionA/CriticalCoronaComponents.lean) | 通用私有块冠图同构及临界双叶冠原图分量同构 |
| [CriticalHalfClassification.lean](DirectionA/CriticalHalfClassification.lean) | 纯结构临界模型、模型精确支配数、一般图完整 iff 及森林度 5 实例 |

新增 29 个定理及 1 个含证明字段的同构构造审计，累计 712 个声明；121 个证明模块全部由根库导入。整篇仍为部分形式化：k=0、Δ=3 的六点例外和 A4 定量稳定性尚未完成。以下保留历史版本记录，以本版覆盖表为准。

## v0.21.0：临界正权块与零权部分

对无孤立点有限简单图 G，假设最大度≤2k+3 且 γₖ(G)=n/2。`critical_equality_core_decomposition` 直接从这些图条件构造分配 K 和所需最小核心，无须输入完全块或零权部分分类证书。

令 S 为归属点数为 2 的核心，Z 为归属点数为 1 的核心。已证明二者不交并为全部核心，Z 在核心图中均为孤立点，而

```math
d_{G[C]}(v)=2k+1\quad(v\in S),\qquad
G[S]\text{ 的每个真实分量同构于 }K_{2k+2}.
```

`critical_positive_reachable_iff` 精确识别正权核心图中的可达集，`critical_positive_component` 给出到标准有限完全图的顶点双射及邻接双向证明。这些是核心诱导图的分量；整个原图的分量还需要后续外部边排除。

本版通过 `selection_edge_rigidity_at` 处理边界的零权重：只要求当前边两端权重为正和满足最低度条件，全核心仍使用实际 β=μ。证明复用有限阈值交换，不要求全部核心点正权，也不套用需要 Δ≥2k+4 的 A3 参数定理。k=0 同样覆盖，此时正权完全块为 K₂。

每个正权核心的两个归属点都是它在原图中的外部私有邻点；该核心的全部原图邻点恰为核心邻点与自身归属点。`critical_positive_part_independent` 进一步排除同一归属的两点之间的边。其证明只使用最少内部边的核心：如果一个私有点可以覆盖全部其他私有点，就能换入它并严格减少核心内部边。

令 W₀=Z∪⋃_{z∈Z}P_z。已证明 W₀ 的顶点数为 2|Z|、诱导图无孤立点，且任意普通支配集至少有 |Z| 个点；否则用它替换 Z 会得到原图更小的普通支配集。由此构造 G[W₀] 的实际完美匹配，并证明

```math
\forall j\ge0:\quad \gamma_j(G[W_0])=\frac{|W_0|}{2},
\qquad G[W_0]\text{ 的分量为单叶冠或 }C_4.
```

`critical_positive_avoids_zero_vertices` 排除了正权核心到 W₀ 的边。正权外部点与 W₀ 的边、不同正权归属点之间的边仍需继续处理；目前没有将 G[W₀] 的分量提前视为原图的隔离分量。

同时新增通用 `ordinary_half_exists_pairing`、`ordinary_half_gammaK` 和 `ordinary_half_model_classification`：普通支配达到半数的无孤立点图，无需额外输入匹配就有实际完美匹配，并对全部退化参数达到半数和具有单叶冠/C₄ 分量结构。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [EndpointSelectionRigidity.lean](DirectionA/EndpointSelectionRigidity.lean) | 仅两端正权的逐边交换刚性，允许其余核心零权 |
| [CriticalCore.lean](DirectionA/CriticalCore.lean) | 临界零/正核心分割、真孪生边、正权块基数、私有性与度饱和 |
| [CriticalCoreComponents.lean](DirectionA/CriticalCoreComponents.lean) | 正权核心真实可达集、K_(2k+2) 显式同构及通用有限完全图同构 |
| [CriticalZeroPart.lean](DirectionA/CriticalZeroPart.lean) | W₀ 基数、无孤立点、普通最小性替换论证及正权核心避开 W₀ |
| [OrdinaryHalfEquality.lean](DirectionA/OrdinaryHalfEquality.lean) | 普通半数等号直接构造匹配、全部 γⱼ 半数及一般度下的分量结构 |
| [CriticalPrivatePairs.lean](DirectionA/CriticalPrivatePairs.lean) | 私有点替换障碍、二点归属独立及临界同归属边排除 |
| [CriticalZeroClassification.lean](DirectionA/CriticalZeroClassification.lean) | 零权部分匹配/全部参数等号/分量模型及从原图条件出发的汇总定理 |

新增 32 个定理，累计 682 个声明；113 个证明模块全部由根库导入。后续重点是剩余外部边排除、k≥1 双叶冠及 k=0 四个六点图，之后继续半数稳定性。以下保留历史版本记录，以本版覆盖表为准。

## v0.20.0：非临界范围的完整充要分类

对任意无孤立点的有限简单图 G，假设最大度≤Δ 且 1≤Δ≤2k+2。`half_noncritical_equality_iff_connectedComponents` 证明

```math
\gamma_k(G)=\frac{|V(G)|}{2}
\quad\Longleftrightarrow\quad
\text{每个连通分量是 }C_4\text{ 或 }\mathrm{cor}(H,1),
\qquad \Delta(H)\le\Delta-1.
```

C₄ 分支明确要求 Δ≥2。底图 H 允许任意有限简单图；由于模型同构于一个真实连通分量，其连通性由该同构限定。实现中统一把底图重标号为 Fin m 上的图，因此外部给出的有限底图也可通过 `leafCorona_iso` 及 `halfComponentModel_of_leaf_iso` 接入。空图和不同类型分量的混合无需额外排除。

`HalfComponentModel` 只包含方形/单叶冠图同构和度条件，不包含支配数等式或所需下界。必要性复用此前已构造的真实可达分量同构；充分性将全图最优集限制到各分量，利用模型精确支配数和下述实际下界汇总，再与既有半数上界合并：

```math
\sum_{C\in\mathrm{Comp}(G)}\gamma_k(G[C])\le\gamma_k(G).
```

`gammaK_iso` 证明图同构保持实际最小 k-退化支配数；支配性和退化性均沿顶点双射传递。`componentSelection` 是全图选集在真实分量上的限制，证明它仍支配该分量且仍 k-退化。按 `connectedComponentMk` 的纤维求和确保每个顶点恰计一次。本版只需要上述单向不等式，未另声称已经证明完整分量加法或全部最优集乘积计数。

度数限制也独立验证：

```math
d_{\mathrm{cor}(H,1)}((v,\mathrm{core}))=d_H(v)+1,
\qquad d_{\mathrm{cor}(H,1)}((v,\mathrm{leaf}))=1,
\qquad d_{C_4}(v)=2.
```

`leafCorona_maxDegree_iff` 的双向度界明确要求 Δ≥1，避免自然数减法在 Δ=0 时产生错误边界。`half_noncritical_equality_iff_components` 还提供按任意原图顶点的真实可达集表述的同一充要结论。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [DominationIso.lean](DirectionA/DominationIso.lean) | 支配集同构传递、实际 γₖ 同构不变性、度界同构及诱导图继承 |
| [ComponentDomination.lean](DirectionA/ComponentDomination.lean) | 真实分量限制、支配/退化保持、基数纤维求和及分量 γₖ 下界汇总 |
| [HalfModelDegrees.lean](DirectionA/HalfModelDegrees.lean) | 单叶冠两类点的精确度数、C₄ 度恰为 2、底图度界及底图同构提升 |
| [HalfComponentFamily.lean](DirectionA/HalfComponentFamily.lean) | 纯结构图族、任意有限底图重标号、模型精确支配数和全图下界 |
| [NoncriticalHalfClassification.lean](DirectionA/NoncriticalHalfClassification.lean) | A4 非临界等号充要分类，真实可达集与 ConnectedComponent 两种表述 |

本轮新增 26 个定理及 2 个带证明字段的同构构造审计，累计 650 个声明；106 个证明模块全部由根库导入。下一步处理 Δ=2k+3 的临界分类，再处理 A4 的证书打包和定量稳定性。以下保留历史版本记录，以本版覆盖表为准。

## v0.19.0：从匹配证书到真实分量同构

`half_noncritical_component_classification` 对任意无孤立点有限简单图、最大度≤Δ，在以下条件下证明实际分量结构：

```math
\Delta\le2k+2,\qquad \gamma_k(G)=\frac n2
\quad\Longrightarrow\quad
\forall u,\quad
G[\{z:u\text{ 可达 }z\}]\cong C_4
\quad\text{或}\quad
G[\{z:u\text{ 可达 }z\}]\cong\mathrm{cor}(H,1).
```

每个分量的单叶冠底图 H 由真实核心点集的诱导图构造。同构包含顶点双射和邻接双向证明，没有把图族条件或分类结果作为假设。C₄ 用 Bool×Bool 上的方形图定义，四个顶点及所有邻接都显式验证。

证明的局部工具是普通可节省匹配边：若 u、mate(u) 可以由外部的 x、y 分别支配，且 x、y 不构成同一条匹配边的两个端点（允许 x=y），就能省去一整条匹配边。对 k≥1，两个指定点自动诱导 k-退化图，因而

```math
\gamma_k(G)\le\frac n2-1.
```

普通支配数达到半数时也不可能有这种证书。排除全部证书后，每条匹配边必有叶端点，或处于没有外连边的完整 C₄ 分量。`pairingSquare_reachable_iff` 将后者的真实可达集准确识别为四个顶点；其他分量中为每对选取核心端点，显式构造单叶冠同构。

更一般地，`pairing_forced_avoiding` 处理匹配闭合的实际顶点集 R。若一个可行预选集合 S 避开 R，已经支配 R，且每条匹配边至多取一个端点，则构造实际 k-退化支配集 D，满足

```math
S\subseteq D,\qquad D\cap R=\varnothing,\qquad
2|D|+|R|\le n,\qquad
\frac{|R|}{2}\le\frac n2-\gamma_k(G).
```

这为后续多证书打包提供实际亏损预算。本版没有提前声称已经证明论文的多项式删除费用常数。

另已验证 `square_gamma`：对任意 k≥0，γₖ(C₄)=2；并验证最大度≤2 和无孤立点。任意底图单叶冠的等号及最优集结论沿用 `SingleLeaf`。

| 新增源码 | 本版已验证内容 |
| --- | --- |
| [PairingSaving.lean](DirectionA/PairingSaving.lean) | 避开完整匹配对的计数、强制扩张及实际亏损节省界 |
| [OrdinarySaving.lean](DirectionA/OrdinarySaving.lean) | 普通节省证书、k≥1 的严格节省及普通半数等号排除证书 |
| [PairingSquare.lean](DirectionA/PairingSquare.lean) | 无证书时的邻点唯一性、叶端点或隔离方形结构 |
| [PairingSquareComponent.lean](DirectionA/PairingSquareComponent.lean) | 四点方形的真实可达集及显式分量同构 |
| [LeafPairingCorona.lean](DirectionA/LeafPairingCorona.lean) | 含叶匹配对的核心定向、任意底图单叶冠显式同构 |
| [HalfMatchingComponents.lean](DirectionA/HalfMatchingComponents.lean) | 匹配限制到分量、无证书图分量分类、一般非临界图必要性 |
| [SquareDomination.lean](DirectionA/SquareDomination.lean) | C₄ 的普通支配下界、全部 k 的精确 γₖ=2 及度条件 |

新增 23 个定理和 3 个含证明字段的构造审计，累计 622 个声明；101 个证明模块由根库导入。非临界一般图的分类必要性已完成；从任意分量同构输入推出全图等号的统一接口、底图度界的独立包装、临界分类与 A4 完整稳定性仍待完成。以下保留此前版本记录，以本版覆盖表为准。

## v0.18.0：半数范围的最小核心与匹配基础

本轮转向 A4。核心先使普通支配集大小最小，再在所有最小支配集中使内部边数最少。这个选择与 A3 的最大权核心服务于不同证明，不能直接互换。内部边以有向邻接对计数，恰为无向边数的两倍，具有相同的最小化条件。

已在 Lean 中证明：

1. 无孤立点有限图的任意普通最小支配核心满足外部 Hall 条件，存在饱和核心的实际邻接单射，并可据此构造分配。
2. 对内部边数最少的最小核心，每个非孤立核心点至少有两个外部私有邻点。这些私有邻点在任何分配中都必须归属该核心点。
3. 半数范围 Δ≤2k+3 的实际亏损支付局部损失和选择差距。若 γₖ(G)=n/2，则每个核心点的参数只能为

```math
(a,d)=(1,0)\quad\text{或}\quad
(a,d)=(2,2k+1),\qquad\text{后一型要求 }\Delta=2k+3.
```

这里 a 是归属外部顶点数，d 是核心内部度。该结论从实际等号及预算推出，不将局部类型作为输入。

在非临界范围，进一步得到

```math
\Delta\le2k+2,\quad\gamma_k(G)=\frac n2
\quad\Longrightarrow\quad
\gamma(G)=\frac n2,\quad G\text{ 具有完美匹配}.
```

`half_noncritical_exists_pairing` 只要求无孤立点、最大度上界和上述等号。完美匹配用实际相邻、无不动点的对合 `PerfectPairing` 表示；由核心与外部集合间的显式等价构造，没有另外假设匹配存在。

此外，`pairing_forced_selection` 验证 A4.3.1：任意 k-退化的预选集合 S，若在每条匹配边上至多取一个端点，则存在实际 k-退化支配集 D 满足

```math
S\subseteq D,\qquad 2|D|\le n.
```

证明在所有可行扩张中取最大集；未被支配顶点可作为无邻点的新顶点加入，从而导出矛盾。特别地可以强制包含任意一个指定顶点。

| 新增源码 | 已验证内容 |
| --- | --- |
| [MinimumDominatingCore.lean](DirectionA/MinimumDominatingCore.lean) | 两级最小核心存在性、替换核心减少内部边、两个外部私有邻点 |
| [MinimumCoreMatching.lean](DirectionA/MinimumCoreMatching.lean) | 外部 Hall 不等式及实际饱和核心邻接单射 |
| [LeastEdgeAllocation.lean](DirectionA/LeastEdgeAllocation.lean) | 指定最小核心的分配、私有邻点强制归属及份额刚性 |
| [HalfCoreBudget.lean](DirectionA/HalfCoreBudget.lean) | 半数亏损预算、零损失类型、非临界普通支配数半数等号 |
| [MatchingForcedSelection.lean](DirectionA/MatchingForcedSelection.lean) | 完美匹配对合、匹配选择基数界和强制预选扩张 |
| [HalfPerfectMatching.lean](DirectionA/HalfPerfectMatching.lean) | 单点份额到实际完美匹配的构造、非临界一般图推论 |

本轮新增 34 个定理和 1 个带证明字段的匹配构造审计，累计 596 个声明；94 个证明模块全部由根库导入。以下保留此前版本记录，其待办事项应结合本版覆盖表阅读。尚未证明 C4、临界双叶冠和四个六点图构成完整分类，也尚未完成 A4 的完整稳定性。

## v0.17.0：精确模式最小值与完整优化稳定性

对实际有限简单图 G，假设无孤立点、最大度≤Δ、Δ≥2k+4。令 C 为此前已验证的精确支配常数，实际亏损为 𝔡=Cn−γₖ(G)。`exists_corona_deletion_exact` 给出实际集合 Z，使

```math
|Z|\le\widehat K_{\Delta,k}\mathfrak d,\qquad
\widehat K_{\Delta,k}\le32\Delta^6.
```

在剩余诱导图 H=G[V∖Z] 中，对每个保留顶点 x，证明其真实可达分量显式同构于最优叶冠图：

```math
\exists m,a:\quad a\in\mathcal A_{\Delta,k},\quad m+a=\Delta+1,\quad
\mathrm{cor}(K_m,a)\cong H[\{y:x\text{ 在 }H\text{ 中可达 }y\}].
```

这里的同构包含实际顶点双射和邻接的双向证明。主定理只输入上述图条件；最优参数、局部模式、交换预算、归属污染与外部匹配均在证明链内部构造或验证。

精确有限参数常数与论文 O.8 一致：

```math
\lambda_*=\min_{(a,b,c)\in\mathcal P_{\Delta,k}}g_{a,b,c}
\ge\lambda_0>0,\qquad
\widehat K_{\Delta,k}=\max\left\{\kappa_*,\frac{A h(D)}{\lambda_*},\frac{2M_*}{p_*}\right\}.
```

“精确”指这些有限公式及其对应图论上界已验证，不是声称该稳定性常数在所有证明中最优。所有并列最优参数均纳入模式集合，排除的只有真孪生模式。

`near_equality_corona_deletion_exact` 给出同一结构的近等号版本：

```math
\gamma_k(G)\ge(C-\varepsilon)n
\quad\Longrightarrow\quad |Z|\le\widehat K_{\Delta,k}\varepsilon n.
```

具体 Δ=6、k=1 时，已在 Lean 中证明全部合法模式的最小值及最终系数

```math
\lambda_{6,1}=\frac7{180},\quad \kappa_*=1155,\quad p_*=\frac3{10},
\qquad \widehat K_{6,1}=\frac{43200}{7}.
```

`exists_corona_deletion_six_one_exact` 直接断言：对每张最大度≤6 的无孤立点有限简单图，存在上述实际最优叶冠删除集，大小至多 (43200/7)𝔡。此前 λ₀ 路线的 28800 上界保留为较早结果。

| 新增源码 | 本轮已验证内容 |
| --- | --- |
| [CanonicalGainPattern.lean](DirectionA/CanonicalGainPattern.lean) | 用三个有限坐标块实现任意模式，覆盖两侧任一专属块非空的情形，证明所有非孪生模式收益≥λ₀ |
| [ExactGainMinimum.lean](DirectionA/ExactGainMinimum.lean) | 全部合法最优参数/共同邻点模式、非空见证、精确有限最小值、取到最小值及严格正性 |
| [ExactPatternGraph.lean](DirectionA/ExactPatternGraph.lean) | 实际局部块大小、邻点交/差基数与精确模式一致；每条实际好核心非孪生边收益至少为 λ* |
| [ExactGainConstants.lean](DirectionA/ExactGainConstants.lean) | 精确交换费用和 K̂；不超过 λ₀ 版本与 32Δ⁶；Δ=6、k=1 的 λ*、K̂ 精确值 |
| [ExactGainPacking.lean](DirectionA/ExactGainPacking.lean) | 不交块精确收益预算、实际极大打包及候选删除费用≤A h(D)T₀/λ* |
| [ExchangeDeletionAccounting.lean](DirectionA/ExchangeDeletionAccounting.lean) | 将一个实际候选删除费用界传递至同一批结构、污染和匹配删除集合的通用计费接口 |
| [ExactCoronaStability.lean](DirectionA/ExactCoronaStability.lean) | 一般图完整精确常数稳定性、近等号推论、实际分量同构及 43200/7 的图论实例 |

本轮新增 42 个审计定理，累计 561 个声明；88 个证明模块均由根库导入。所有声明经过编译和公理闭包审计。以下保留此前版本记录，其未完成事项反映当时状态；精确模式最小值及费用链的旧缺口已在本版补齐。

## v0.16.0：双阈值精确概率与实际图收益

| 新增源码 | 已验证内容 |
| --- | --- |
| [ThreeBlockSubsets.lean](DirectionA/ThreeBlockSubsets.lean) | 两两不交三块中的固定交集大小子集，与三个固定大小子集的乘积显式双射；计数为组合数乘积 |
| [JointPrefixFibers.lean](DirectionA/JointPrefixFibers.lean) | 将任意 A、B 拆为共同及两侧专属块；按共同点选中数分组，证明合法范围、纤维计数及总选中数 2k−i |
| [JointPrefixIntegral.lean](DirectionA/JointPrefixIntegral.lean) | 真实前缀积分等于一般 O.6 组合求和公式，包含空块、k=0 及不可满足阈值的情形；三个数值模式由一般式推出 |
| [ExactThresholdIntegral.lean](DirectionA/ExactThresholdIntegral.lean) | 非负权重下的绝对差精确恒等式、两个边际积分、无关坐标消去及加权双阈值精确积分 |
| [ExactGraphGain.lean](DirectionA/ExactGraphGain.lean) | 将实际邻点集送入局部块子类型，验证交/差基数，精确公式等于实际全图排列上的平均正修复收益 |

对任意有限 A、B，记

```math
c=|A\cap B|,\quad e_u=|A\setminus B|,\quad e_v=|B\setminus A|,
\quad T=c+e_u+e_v.
```

`jointPrefixIntegral_formula` 已证明：对真实前缀 Bernoulli 混合再取 [0,1] 区间积分，两个计数同时等于 k 的概率是

```math
J=\frac1{T+1}
\sum_{\substack{0\le i\le\min(c,k)\\ k-i\le e_u,\ k-i\le e_v}}
\frac{\binom ci\binom{e_u}{k-i}\binom{e_v}{k-i}}
     {\binom T{2k-i}}.
```

实际求和指标显式保留 i≤k 及两侧容量限制；`jointPrefixIndices_degree` 保证 2k−i≤T，因此分母组合数为正。每个纤维的子集大小均为 2k−i；没有用自然数减法截断替代这些条件。

若 a,b≥0、k≤|A|、k≤|B|，`threshold_integral_exact_over` 给出

```math
\int_0^1 \mathbb E_t\bigl|aI_A-bI_B\bigr|\,dt
=\frac{a}{|A|+1}+\frac{b}{|B|+1}-2\min(a,b)J.
```

额外的前缀坐标已证明不影响结果。对实际核心边 uv，取 A=N(u)∖{v}、B=N(v)∖{u}、r=|N[u]∪N[v]|，在非负权重和 k<d_u,d_v 条件下，`actual_repair_average_exact` 得到实际平均正修复收益

```math
g_{u,v}=\frac1r\left[
\frac{w_u}{d_u}+\frac{w_v}{d_v}-2\min(w_u,w_v)J\right].
```

它是对实际全图有限排列的 `repairGain` 求和并除以排列数；选择较好顺序产生的二分之一因子已包含，不再额外除以 2。实际图的邻接与核心成员资格、度数阈值和非负权重是明确输入条件，没有输入概率结论。

在 Δ=6、k=1 的三个局部模式 c=0、1、2 中，已由一般公式验证

```math
(J_0,J_1,J_2)=\left(\frac3{35},\frac1{10},\frac2{15}\right),
\qquad
(g_0,g_1,g_2)=\left(\frac{23}{560},\frac3{70},\frac7{180}\right).
```

**这些单模式公式还不是完整 λ* 稳定性定理。** 尚需定义全部允许最优参数及非孪生模式的非空有限集合，在每个模式上验证正下界，取实际最小值 λ*，再接入不交块预算与删除费用链。当前 Δ=6、k=1 参数下一般图已验证的具体常数仍为 K₀=28800；论文使用 λ*=7/180 得到的 43200/7 尚未作为一般图删除界验证。

本轮新增 36 个审计定理，累计 519 个声明；81 个证明模块均由根库导入。以下保留此前版本记录，其未完成事项反映各版本当时状态。

## v0.15.0：精确坏核心系数与参数稳定性

| 源码 | 本轮已验证内容 |
| --- | --- |
| [GoodCoreParameters.lean](DirectionA/GoodCoreParameters.lean) | `goodSizeCap` 改为最优参数集上 a+1 的实际最大值，验证等于 max(𝒜)+1，覆盖全部并列最优类型 |
| [OptimizedBadCost.lean](DirectionA/OptimizedBadCost.lean) | 构造全部正局部损失的允许整数对，定义实际有限最大值 κ*，证明 W_B≤κ*L、κ*≥0 及 κ*≤4Δ⁶ |
| [ParametricDeletion.lean](DirectionA/ParametricDeletion.lean) | 交换、非干净核心、结构删除、归属污染和匹配阶段保留参数交换费用 E₀，不提前放大到 32Δ⁶ |
| [OptimizedStability.lean](DirectionA/OptimizedStability.lean) | 同一个实际删除集满足 K₀ 亏损界，给出一般无孤立点图及近等号版本，并证明 K₀≤32Δ⁶ |
| [StabilityExampleSix.lean](DirectionA/StabilityExampleSix.lean) | 在 Lean 内核中精确验证 Δ=6、k=1 的最优参数、κ*=1155、p*=3/10、E₀=K₀=28800 |

令 A=max(𝒜)+1、D=Δ−min(𝒜)、w=min(𝒜)−1，保留此前已证明的统一交换增益下界

```math
\lambda_0=\frac{w(k+1)}{4D(D^2-1)},\qquad
h(D)=2\sum_{j=0}^{3}(D-1)^j,\qquad
E_0=\frac{A h(D)}{\lambda_0}.
```

`optimizedBadCoefficient` 恰为论文 O.5 的有限最大值：

```math
\kappa_*=\max_{1\le a,\ d+a\le\Delta,\ \ell(a,d)>0}
\frac{a+1+ADd+M_*(\Delta-d-a)}{\ell(a,d)}.
```

`polynomialStabilityConstant` 定义并验证

```math
K_0=\max\{\kappa_*,E_0,2M_*/p_*\}\le32\Delta^6.
```

对无孤立点、最大度≤Δ、Δ≥2k+4 的实际有限简单图，`exists_corona_deletion_parametric` 给出

```math
|Z|\le K_0\mathfrak d,
```

且 G[V∖Z] 每个真实可达分量均显式同构于最优 cor(K_m,a)。`near_equality_corona_deletion_parametric` 在 γₖ(G)≥(C−ε)n 时给出同一结构及 |Z|≤K₀εn。费用通过实际公共预算合并，没有额外的最优选择族、独立性、概率或分量结构假设。

具体 Δ=6、k=1 时，已形式验证

```math
C=\frac8{15},\quad \mathcal A=\{2\},\quad A=3,\quad M_*=15,
\quad \kappa_*=1155,\quad p_*=\frac3{10},\quad K_0=28800.
```

因此该参数下已得到 |Z|≤28800𝔡，比统一公式 32·6⁶=1492992 更小。**K₀ 使用 λ₀，尚不是论文使用精确 λ* 得到的完整优化常数 43200/7。** 该精确交换收益与共同邻点组合公式仍待实现。

本轮新增 31 个审计定理，累计 483 个声明；76 个证明模块均由根库导入。以下保留此前版本记录，其未完成事项反映各版本当时状态。

## v0.14.0：统一定量稳定性定理

新增 [LocalLossArithmetic.lean](DirectionA/LocalLossArithmetic.lean) 和 [UniformCoronaStability.lean](DirectionA/UniformCoronaStability.lean)。本轮新增 10 个审计定理，累计 452 个声明；72 个证明模块均由根库导入。

`exists_corona_deletion_sixth_power` 面向实际图 G，不要求外加核心分配或目标分量证书。记实际最小 k 退化支配数为 γₖ(G)、精确常数为 C，则

```math
\mathfrak d=C|V(G)|-\gamma_k(G),\qquad
\exists Z\subseteq V(G):\quad |Z|\le32\Delta^6\mathfrak d.
```

对每个保留顶点 x，已在剩余诱导图 H=G[V∖Z] 中证明

```math
\exists m,a:\quad a\in\mathcal A_{\Delta,k},\quad m+a=\Delta+1,
\quad \mathrm{cor}(K_m,a)\cong
H[\{y:x\text{ 在 }H\text{ 中可达 }y\}].
```

这里是有限顶点集上的实际图同构，包含顶点双射及邻接的双向验证。`near_equality_corona_deletion` 还给出论文的近等号表述：

```math
\gamma_k(G)\ge(C-\varepsilon)|V(G)|\quad\Longrightarrow\quad
|Z|\le32\Delta^6\varepsilon |V(G)|,
```

且同一个 Z 保持上述分量结论。

费用证明接续前版的原图 beta 最优乘积选择族、实际匹配公共预算及实际最优叶冠删除证书。取最小最优参数 a₀，构造正整数 q≤Δ²、N，证明 qC=N。由实际选择概率 min(k+1,d+1)/(d+1)，q(d+1)ℓ(a,d) 为整数；正局部损失满足 1≤2Δ³ℓ(a,d)。进而

```math
W_B\le4\Delta^6L,\qquad
\frac{2M_*}{p_*}\le8\Delta^2\le32\Delta^6.
```

令 R=𝔡−L−T₀≥0，将前版同一个删除集的费用界合并为

```math
|Z|\le W_B+32\Delta^6T_0+\frac{2M_*}{p_*}R
\le32\Delta^6(L+T_0+R)=32\Delta^6\mathfrak d.
```

该证明保留 k=0、a=1 及 d≤k 的边界，没有把数值枚举替代一般证明。

**统一常数与优化常数的覆盖不同。** 本版沿用 `goodSizeCap=a₀+2` 的宽松上界；在只有一个最优参数时，它比论文的 A=max(𝒜)+1 大 1。统一 32Δ⁶ 定理已验证，但论文精确 κ*、精确交换系数 λ* 及更小的参数常数仍未验证，不能把二者混同。

以下为此前版本记录，各段所述未完成事项反映当时状态；统一 32Δ⁶ 缺口已在 v0.14.0 补齐。

## v0.13.0：具体最优选择族、全局匹配预算与费用支付

| 新增源码 | 已验证内容 |
| --- | --- |
| [CoreSelectionReplacement.lean](DirectionA/CoreSelectionReplacement.lean) | 在原始孤立完全核心分量中任意替换 k+1 个核心，保持退化性、核心支配及实际 beta 最优权重 |
| [PrescribedCoreChoices.lean](DirectionA/PrescribedCoreChoices.lean) | 两两不交干净核心分量中的局部选择可同时实现为原图的同一个最优核心选择 |
| [ConcreteCoreSamples.lean](DirectionA/ConcreteCoreSamples.lean) | 按实际核心顶点集去重分量；构造所有分量固定大小子集的非空有限乘积样本空间及原图选择函数 |
| [SampledUncoveredEvents.lean](DirectionA/SampledUncoveredEvents.lean) | 保留外部点未覆盖，当且仅当其实际唯一归属核心未选中；连接实际边事件与样本坐标 |
| [FiniteProductFrequency.lean](DirectionA/FiniteProductFrequency.lean) | 由具体类型双射计数证明完整有限乘积中的坐标均匀性、不同坐标独立性及局部避开事件频率 |
| [SampledMatchingBudget.lean](DirectionA/SampledMatchingBudget.lean) | 同归属、同块不同归属、不同块三类全部覆盖；实际每条保留匹配边的未覆盖频率至少为 p* |
| [PaidMatchingDeletion.lean](DirectionA/PaidMatchingDeletion.lean) | 无额外随机性假设的实际匹配预算，以及匹配费用已由亏损支付的实际最优叶冠删除证书 |

取 Δ≥2k+4、最大度≤Δ，令 L 为全部核心局部损失之和、T₀ 为实际选择盈余、𝔡 为实际图亏损。对匹配前删除后保留外部图中的任意匹配 M，已验证

```math
L+T_0+p_*|M|\le\mathfrak d,\qquad p_*>\frac14.
```

`outside_matching_deficit_budget` 内部使用已构造的原图 beta 最优选择族及已证明的全局频率界，无需输入选择族或概率下界证书。

记

```math
W_B:=\sum_{b\in B}\bigl[a_b+1+A_0D_0d_b+M_*(\Delta-d_b-a_b)\bigr].
```

`exists_corona_deletion_with_paid_matching` 给出实际顶点集 Z，其剩余诱导图的每个真实可达分量均显式同构于最优叶冠图，并满足

```math
|Z|\le W_B+32\Delta^6T_0+
\frac{2M_*}{p_*}\bigl(\mathfrak d-L-T_0\bigr).
```

费用中已没有未受控制的匹配数 q。**仍需将坏核心加权费用 W_B 与局部损失 L 按论文的优化系数统一计费，才能得到最终仅含亏损的 32Δ⁶𝔡 界。** 论文精确共同邻点组合公式、A4 完整分类、A5 极限及 A6 锐性例仍未完成。本轮新增 34 个审计定理，累计 442 个声明；70 个证明模块均由根库导入。

以下版本记录保留各版本当时的完成边界；具体选择族和全局匹配期望的旧缺口已在 v0.13.0 补齐。

## v0.12.0：联合避开概率与有限平均接口

新增 [JointAvoidance.lean](DirectionA/JointAvoidance.lean) 和 [MatchingAverageBudget.lean](DirectionA/MatchingAverageBudget.lean)。同归属核心的局部避开概率至少为 p*；两个独立块的联合事件在实际有限乘积样本空间中计数，并证明其概率等于两项局部概率之积且至少为 p*。

对任意非空有限样本空间上的实际核心选择族 A(ω)，已证明：若每次选择均可行、支配核心且达到原图实际 beta，并且每条匹配边同时未覆盖的实际有限频率至少为 p，则

```math
L+T_0+p|M|\le\mathfrak d.
```

`averaged_matching_deficit_budget` 由每次选择后的实际未覆盖子匹配、确定性支配转移和有限双重求和证明。**原图上的具体 beta 最优选择族及其全局频率条件仍需构造，不能把该接口直接表述为已经完成实际 p*|M| 预算。** 累计 408 个审计声明，本轮新增 12 个；完整定量稳定性仍未完成。

## v0.11.0：实际叶冠分量与匹配概率基础

| 新增源码 | 内容 |
| --- | --- |
| [OutsideMaximalMatching.lean](DirectionA/OutsideMaximalMatching.lean) | 构造实际剩余外部图的极大匹配；每条外部边至少有一个匹配端点；端点数至多 2q |
| [MatchingBlockDeletion.lean](DirectionA/MatchingBlockDeletion.lean) | 删除端点所属原始完整块；费用至多 2M*q；证明剩余外部独立、剩余整块完整 |
| [LocalCoronaIso.lean](DirectionA/LocalCoronaIso.lean) | 从局部干净核心、唯一核心归属和外部独立性显式构造标准叶冠图双射并验证邻接，不要求原图全局取等 |
| [MatchingCoronaBlocks.lean](DirectionA/MatchingCoronaBlocks.lean) | 剩余整块的叶冠图同构及在剩余图中无邻接逃逸 |
| [MatchingCoronaComponents.lean](DirectionA/MatchingCoronaComponents.lean) | 以剩余诱导图真实 Reachable 定位每个实际连通分量，构造最优叶冠图显式同构，并封装带匹配费用的确定性删除证书 |
| [UniformCoreSubsets.lean](DirectionA/UniformCoreSubsets.lean) | 从有限均匀子集计数证明避开指定核心的概率及一、两点组合数比例 |
| [CoreAvoidanceBounds.lean](DirectionA/CoreAvoidanceBounds.lean) | 定义论文的实际有限最小值 p*，证明 p*>1/4，并连接同一干净块中两个不同归属核心的局部避开概率 |

在匹配前剩余外部图中构造极大匹配 M，令 q=|M|。删除每个端点所属的完整原始块，再与 Z_pre 合并为实际集合 Z。已证明

```math
|Z|\le\sum_{b\in B}[a_b+1+A_0D_0d_b+M_*s_b]
       +32\Delta^6T_0+2M_*q.
```

极大性使每条剩余外部边至少有一个匹配端点，因此整块删除后外部点相互独立。`matchingStage_remaining_fullBlock` 保证每个保留顶点属于一个完整原始干净块；随后逐点构造显式图同构。对每个保留顶点 x，已在剩余图 H=G[V∖Z] 中证明

```math
\exists m,a:\quad a\in\mathcal A_{\Delta,k},\quad m+a=\Delta+1,
\quad \mathrm{cor}(K_m,a)\cong
H[\{y:x\text{ 在 }H\text{ 中可达 }y\}].
```

`exists_corona_deletion_with_matching_cost` 同时给出实际匹配、上面的大小界及每个实际剩余连通分量的同构。它没有要求输入零亏损或输入目标图族证书。**费用中的 q 尚未由亏损控制，故这还不是最终线性稳定性界。**

概率方面，从 m 个核心中均匀选择 r 个，已由实际 `powersetCard` 事件计数证明

```math
\Pr(\text{避开一个指定核心})=\frac{m-r}{m},\qquad
\Pr(\text{避开两个不同指定核心})
=\frac{\binom{m-2}{r}}{\binom mr}
=\frac{(m-r)(m-r-1)}{m(m-1)}.
```

令 m=Δ−a+1、r=k+1，取最优参数集合上的实际有限最小值，已验证

```math
p_*:=\min_{a\in\mathcal A_{\Delta,k}}
\frac{(\Delta-a-k)(\Delta-a-k-1)}{(\Delta-a+1)(\Delta-a)}
>\frac14.
```

`clean_block_two_avoid_lower` 将此下界连接到同一原始干净核心块的两个不同归属核心。仍需处理同归属及跨块的完整联合选择，并在原图中构造每次都达到实际 beta 的选择族，才能由期望得到论文的 p*q 公共预算。

新增 **32 个定理**纳入审计，累计 **396 个声明**，其中本工程 393 个、此前工程复用 3 个。实际最终分量的确定性结构结论已完成；整篇形式化及完整 32Δ⁶ 定量稳定性仍未完成。

## v0.10.0：归属污染与匹配前的完整块结构

| 新增源码 | 内容 |
| --- | --- |
| [OwnershipSlack.lean](DirectionA/OwnershipSlack.lean) | 实际额外外部邻点；核心度与分配规模之外的剩余度数预算；外国归属邻点只能邻接坏核心；每个外部点的实际唯一归属 |
| [CleanBlockBounds.lean](DirectionA/CleanBlockBounds.lean) | 原始干净分量的闭邻域一致、分配规模一致；实际完整块大小的有限最优参数上界；干净整块相交则相同 |
| [PollutionDeletion.lean](DirectionA/PollutionDeletion.lean) | 每个额外外部邻点定位到其归属的完整干净块；构造污染删除集；用坏核心剩余度数计费 |
| [PreMatchingStructure.lean](DirectionA/PreMatchingStructure.lean) | 合并核心结构与污染删除费用；保留外部点在原图中只有其归属核心邻点；保留原始干净整块完整 |

设坏核心 b 的核心度为 d_b、分配点数为 a_b。`extraOutside` 是它在实际外部点集 Q 中、排除自己分配点后的邻点集合。已证明

```math
|\mathrm{extraOutside}(b)|\le s_b:=\Delta-d_b-a_b.
```

若 q 归属核心 c，却还邻接另一核心 b，则饱和性排除 b 为好核心。因此这种额外邻接只能来自坏核心。`partOwner` 由实际分配覆盖构造，并验证了唯一性。

定义论文中的有限整块大小上界

```math
M_*=\max_{a\in\mathcal A_{\Delta,k}}(\Delta-a+1)(a+1).
```

已经证明每个原始干净核心分量连同其全部分配点组成的整块大小至多 M*，并验证 M*≤Δ²。此时外部点之间仍可能有边，不将该整块直接宣称为已完成的叶冠图同构。

每个坏核心的每个额外外部邻点，至多定位到一个归属干净块；删除这些原始整块的并，得到实际污染删除集 Z_poll，满足

```math
|Z_{\mathrm{poll}}|\le M_*\sum_{b\in B}s_b.
```

合并上一版的核心结构删除集，得到匹配前的实际删除集 Z_pre。对 Δ≥2k+4、最大度至多 Δ，已证明 O.14 型完整前置阶段费用

```math
|Z_{\mathrm{pre}}|\le
\sum_{b\in B}[a_b+1+A_0D_0d_b+M_*s_b]+32\Delta^6T_0.
```

`preMatching_core_neighbors_singleton` 证明每个保留的外部点 q 在原图中的核心邻点集合恰为单点 {c}，其中 c 为它的归属核心；量化范围包括已经删除的核心。`preMatching_remaining_fullBlock` 证明 q 所属的原始干净整块整体避开 Z_pre。污染删除不是在块内挑选部分顶点。

v0.10.0 新增 33 个定理，当时累计 364 个审计声明，其中本工程 361 个、此前工程复用 3 个。v0.11.0 已补匹配端点整块删除、剩余外部独立及实际最优叶冠分量同构；完整随机匹配预算与优化计费仍未完成。

## v0.9.0：全部非干净好核心的覆盖与结构删除

| 新增源码 | 内容 |
| --- | --- |
| [CleanCoreClassification.lean](DirectionA/CleanCoreClassification.lean) | 干净性定义于原始核心诱导图的实际连通分量；星形真孪生条件推出整个原始分量为完全图；非干净点必有非真孪生邻点 |
| [NoncleanDefectCover.lean](DirectionA/NoncleanDefectCover.lean) | 坏点两步区域；远离该区域的非干净好点是局部块全部由好点组成的缺陷边端点；覆盖全部非干净好点 |
| [NearBadCounting.lean](DirectionA/NearBadCounting.lean) | 两步区域经好边界点的闭邻域覆盖；每个边界好点有坏邻点，少一个好邻点的计数；D 倍坏核心度数和的界 |
| [GoodCoreParameters.lean](DirectionA/GoodCoreParameters.lean) | 由实际最优参数集合及饱和性推出统一度数、权重与分配规模界，处理最优参数并列 |
| [NoncleanDeletionBudget.lean](DirectionA/NoncleanDeletionBudget.lean) | 将上一版候选删除定理代入实际好核心；覆盖全部非干净好核心及其分配点，并给出费用界 |
| [StructuralCoreStage.lean](DirectionA/StructuralCoreStage.lean) | 实际坏核心及非干净好核心的联合删除集；原始干净完全核心分量和各核心全部分配点完整保留；结构阶段总费用 |

令 C 为原始核心，B 为实际坏核心，S=C∖B。一个好核心称为干净，是指它在原始 G[C] 中的整个实际连通分量全部位于 S 且为完全图。令 𝓝 为其余好核心，R₂(B) 为坏核心两步范围，E 为局部块全部位于 S 的非真孪生边族。已证明

```math
\mathcal N\subseteq (S\cap R_2(B))\cup U_E,\qquad
|S\cap R_2(B)|\le D\sum_{b\in B}d_H(b).
```

这里 D 是好点在原始核心图中的度数上界。第二个界保留了论文的 D 系数：边界好点至少有一个坏邻点，所以它在好点图中的闭邻域至多有 D 个顶点。

取 a₀ 为此前已验证的最优参数 `optimalParameter`。由全部最优参数只可能为 a₀ 或 a₀+1，定义

```math
D_0=\Delta-a_0,\qquad w_0=a_0-1,\qquad A_0=a_0+2.
```

对 Δ≥2k+4，已证明 D₀≥2、w₀>0、A₀≤4w₀；每个实际好核心的度数在 [2k+2,D₀]，权重至少 w₀，分配块大小至多 A₀。A₀ 是同时涵盖最优参数并列的统一上界，不宣称在无并列时等于论文最紧的 A。

令 Z_nc 包含全部非干净好核心及其分配点，已从实际图条件推导

```math
|Z_{\mathrm{nc}}|\le A_0D_0\sum_{b\in B}d_H(b)+32\Delta^6T_0.
```

再删除所有坏核心及其分配点，得到实际集合 Z_core，并证明结构阶段总费用

```math
|Z_{\mathrm{core}}|\le
\sum_{b\in B}[a_b+1+A_0D_0d_H(b)]+32\Delta^6T_0.
```

`retained_original_component_preserved` 证明：一个核心保留时，它在原始 G[C] 中可达的所有核心仍然保留。`retained_structural_parts_preserved` 证明该核心的全部原始分配点也未删除。剩余核心因此来自原始完整的全好完全图分量，参数不会由本阶段的局部删除而改变。

v0.9.0 新增 43 个定理，当时累计 331 个审计声明，其中本工程 328 个、此前工程复用 3 个。后续已补归属污染、匹配删块与实际最优叶冠分量同构；随机匹配预算与完整优化计费仍未完成。

## v0.8.0：半径覆盖及交换阶段的实际删除费用

| 新增源码 | 内容 |
| --- | --- |
| [EdgeRadius.lean](DirectionA/EdgeRadius.lean) | 有向边状态的非立即回头分层；每步分支至多 D−1；任意半径的有限顶点计数 |
| [EdgeRadiusWalks.lean](DirectionA/EdgeRadiusWalks.lean) | 分层半径集合与实际核心诱导图中从任一端点出发的有界长度游走等价 |
| [PackingRadiusCover.lean](DirectionA/PackingRadiusCover.lean) | 局部块相交使候选边两端都落在已选边的半径 3 内；候选端点数界；局部块完全位于好点集时的限制一致性 |
| [RadiusDeletionBudget.lean](DirectionA/RadiusDeletionBudget.lean) | 具体删除集包含候选核心及其全部分配点；把顶点数、打包收益预算和既有六次方估计组合为实际删除费用 |

对核心图中一条实际边 uv，设最大核心度至多 D。已证明从任一端点出发、长度至多 r 的实际游走可达顶点集合满足

```math
|B_r(\{u,v\})|\le 2\sum_{j=0}^{r}(D-1)^j.
```

计数使用有限有向边状态，每次延伸排除立即回头的那个顶点。`mem_edgeRadius_iff_walk` 验证该集合与 mathlib 实际诱导图的 `Walk` 完全一致。取 r=3，计数恰好接到此前解析定义

```math
h(D)=2[1+(D-1)+(D-1)^2+(D-1)^3].
```

设 E 为候选缺陷边族，𝓕 为此前极大不交局部块族，U_E 为 E 的所有端点。每个候选块与某个已选块相交，因而其两个端点都在该已选边的半径 3 内，已证明

```math
|U_E|\le h(D)|\mathcal F|.
```

若候选局部块全部位于好核心集 S，计数可以使用 G[S] 的最大度 D，同时保留原始全核心图的打包证书；限制前后局部块相等已单独证明。

定义实际顶点删除集

```math
X_E=U_E\cup\bigcup_{x\in U_E}P_x.
```

当候选边满足此前多项式收益条件、每个端点的分配块大小 |P_x|+1≤A、D≥2、D≤Δ、w₋>0 且 A≤4w₋ 时，已证明

```math
|X_E|\le\frac{A h(D)}{\lambda_0(D,k,w_-)}T_0
\le32\Delta^6T_0.
```

`candidate_owned_deletion_sixth_power` 从实际图的局部度数、权重、邻域包含与分配规模假设推导结论，内部构造极大打包、相交证书和收益预算；不要求将打包或所需费用界预先作为假设。它对应交换阶段的候选端点删除费用。

v0.8.0 新增 26 个定理，当时累计 288 个审计声明，其中本工程 285 个、此前工程复用 3 个。后续已补完整结构删除与实际叶冠分量同构；剩余随机匹配预算及完整计费见本版覆盖清单。

## v0.7.0：多块修复与极大打包预算

| 新增源码 | 内容 |
| --- | --- |
| [IndependentRepairs.lean](DirectionA/IndependentRepairs.lean) | 取较优状态的修复；有限个互不改变对方正收益的修复共同实现原始收益总和；单个 involution 的正收益平均恰为绝对变化平均的一半 |
| [DisjointLocalRepairs.lean](DirectionA/DisjointLocalRepairs.lean) | 保留真实图交换差的正负方向；证明其只依赖局部相对顺序；不交块交换保持另一个块的相对顺序和正收益 |
| [MultiBlockBudget.lean](DirectionA/MultiBlockBudget.lean) | 构造实际修复后排列；所有块的实际平均收益之和由同一个选择间隙支付；局部损失与全部块收益共同计入实际图亏损 |
| [DefectPacking.lean](DirectionA/DefectPacking.lean) | 从有限候选族选出极大不交块族；每个候选块均与某个已选块相交；该实际图族同时满足多项式收益预算 |

令 σᵢ 为此前的局部相邻交换，W(π) 为实际排列选集的总权重。对局部块两两不交的有限族 𝓕，已证明存在一个实际排列 τ，使

```math
W(\tau)=W(\pi)+\sum_{i\in\mathcal F}
\max\{0,W(\sigma_i\pi)-W(\pi)\}.
```

证明逐次选择较优顺序，并验证每次修复保持其他块原有的正收益。有限均匀平均使用各单块交换的双射及求和不变性，得到

```math
\sum_{i\in\mathcal F}g_i\le T_0,\qquad
L+\sum_{i\in\mathcal F}g_i\le\mathfrak d.
```

其中 gᵢ 就是 O.10 中已连接实际图排列的积分收益。对端点度数在 [2k+2,D]、权重至少 w₋≥0 的非真孪生核心边族，结合上一版逐边下界，得到 O.13 的统一系数版本

```math
|\mathcal F|\lambda_0(D,k,w_-)\le T_0,\qquad
L+|\mathcal F|\lambda_0(D,k,w_-)\le\mathfrak d.
```

`exists_defect_packing_budget` 从任意满足这些实际图条件的有限候选边族 E 中，证明存在 𝓕⊆E，已选块两两不交，每个候选块与至少一个已选块相交，而且上式的选择间隙预算成立。极大性通过在 E 的有限子族中最大化实际基数证明；未将打包存在性或收益相加放进假设。

v0.7.0 新增 21 个定理，当时累计 262 个审计声明，其中本工程 259 个、此前工程复用 3 个。后续版本已补半径计数、完整核心结构删除与归属污染；随机匹配、精确共同邻点公式及完整稳定性仍需实现。

## v0.6.0：实际图交换收益的多项式下界

| 新增源码 | 内容 |
| --- | --- |
| [PrefixBernoulli.lean](DirectionA/PrefixBernoulli.lean) | 单坐标选入/不选入递推；忽略无关坐标；子集阈值事件的二项分布；非负混合的单调性 |
| [SwitchCoordinate.lean](DirectionA/SwitchCoordinate.lean) | 专属邻点改变时的真实阈值差；两个互斥事件的绝对值下界；对全部其余前缀集合求和，覆盖 k=0 |
| [SwitchIntegralBound.lean](DirectionA/SwitchIntegralBound.lean) | 上述有限求和下界的连续性、可积性及真实区间积分比较 |
| [GraphPolynomialGain.lean](DirectionA/GraphPolynomialGain.lean) | 实际邻点子类型的计数一致性；O.11 单侧专属邻点下界；O.12 多项式系数；与全图平均一致及端点换序对称性 |
| [PolynomialDefectMargin.lean](DirectionA/PolynomialDefectMargin.lean) | 非真孪生边必有一侧专属邻点；逐边实际收益、选择间隙和亏损公共预算的多项式下界 |

对 A⊆T、0≤j≤|A|，已由有限集合求和证明，而非假设独立性，

```math
\sum_{S\subseteq T}t^{|S|}(1-t)^{|T|-|S|}
\mathbf1_{\{|S\cap A|=j\}}
=\binom{|A|}{j}t^j(1-t)^{|A|-j}.
```

若 x∈A 且 x∉B，对除 x 外的全部选择分组。当 |S∩(A∖{x})|=k 或其值加一等于 k 时，改变 x 的取值使阈值差改变恰好端点权重的绝对值。两点绝对值不等式、混合单调性和积分比较已串联；k=0 时第二事件自动为空。

令 g_uv 为此前 O.10 的实际平均修复收益，r 为实际局部块大小。若专属邻点在 u 一侧，d=d_H(u)≥2k+2，已证明 O.11：

```math
g_{uv}\ge\frac{w_u}{r}I(d,k),\qquad
I(d,k)=\frac{(k+1)(d-k-1)+k(d-k)}{(d-1)d(d+1)}.
```

对闭邻域不同的核心边，若两个端点的核心度均在 [2k+2,D]，权重均至少 w₋≥0，则专属邻点可以在任一侧。实际收益的对称性和 r≤2D 给出 O.12 的逐边版本：

```math
g_{uv}\ge\lambda_0(D,k,w_-)
=\frac{w_-(k+1)}{4D(D^2-1)},\qquad
L+\lambda_0(D,k,w_-)\le\mathfrak d.
```

`non_twin_graph_polynomial_gain` 的左侧是明确的解析系数，右侧为已连接实际排列的图收益；`allocation_polynomial_budget` 使用实际支配数定义的图亏损。这里的 D、w₋ 是端点度数上界和权重下界，可代入任何满足条件的更紧参数。

特别地，在 Δ≥2k+4、最大度至多 Δ 的实际图中，对非真孪生的好核心边，取 D=Δ、w₋=1，得到

```math
\mathfrak d\ge\frac{k+1}{4\Delta(\Delta^2-1)}.
```

因此亏损严格小于这一阈值时，任意相邻好核心的闭邻域相同。这补强了 v0.4.0 的 1/[2(2Δ)!] 粗界。

v0.6.0 新增 40 个定理，当时累计 241 个审计声明，其中本工程 238 个、此前工程复用 3 个。后续已连接多块收益、结构删除、归属污染及实际叶冠分量。全局随机匹配预算、完整计费和精确共同邻点公式仍未完成，不能将已验证阶段表述为完整定量稳定性定理。

## v0.5.0：从实际排列到图收益积分

| 新增源码 | 内容 |
| --- | --- |
| [PrefixOrders.lean](DirectionA/PrefixOrders.lean) | 构造指定前缀排列，分离前缀和余部的内部顺序，证明事件恰有 s!(r−s−2)! 个排列 |
| [PrefixProbability.lean](DirectionA/PrefixProbability.lean) | 从排列数推导单向、双向前缀概率及 beta 积分表达式；所有前缀集合的积分权重之和为 1 |
| [PrefixMixture.lean](DirectionA/PrefixMixture.lean) | 实际相邻事件被两种方向、所有指定前缀事件不重不漏地分割 |
| [PrefixExpectation.lean](DirectionA/PrefixExpectation.lean) | 任意前缀统计的排列平均等于 Bernoulli 前缀混合的真实区间积分；局部相邻概率和条件前缀概率 |
| [GraphPrefixIntegral.lean](DirectionA/GraphPrefixIntegral.lean) | 验证局部子类型与全图扩展的邻点计数、相邻性和实际阈值收益一致；接入实际选择间隙及图亏损 |

设局部块有 r 个顶点，端点 u≠v，T 为其余 r−2 个顶点，S⊆T，s=|S|。前缀恰为 S，紧随其后为 u、v 的事件有 s!(r−s−2)! 个排列。两种端点方向互斥，由真实均匀排列计数证明

```math
\Pr(u,v\text{ 相邻})=\frac2r,\qquad
\Pr(S\text{ 恰为前缀}\mid u,v\text{ 相邻})
=\frac1{(r-1)\binom{r-2}{s}}
=\int_0^1 t^s(1-t)^{r-2-s}\,dt.
```

对任意实值前缀统计 f，定义有限混合

```math
F_f(t)=\sum_{S\subseteq T}t^{|S|}(1-t)^{|T|-|S|}f(S).
```

已证明其可积，并验证实际排列平均恒等式

```math
\frac1{r!}\sum_{\rho}
\mathbf1_{\{u,v\text{ 相邻}\}}f(S_\rho)
=\frac2r\int_0^1F_f(t)\,dt.
```

取 f(S)=|D(S)|，其中 D 使用实际两个邻点集合的阈值及真实权重。已逐项证明这与此前 `activeEdgeJump` 的图排列定义相同，绝对值内的符号方向不影响结果。令 J(ρ) 为该实际收益统计，得到 A3.O.10 的平均修复收益

```math
\frac1{2r!}\sum_\rho J(\rho)
=\frac1r\int_0^1F_{|D|}(t)\,dt
\le T_0,\qquad
L+\frac1r\int_0^1F_{|D|}(t)\,dt\le\mathfrak d.
```

v0.5.0 补齐排列概率与真实图收益积分的连接，当时尚缺专属邻点求和；这一求和及实际图收益的多项式下界已由 v0.6.0 补齐。共同邻点组合公式仍未展开验证。v0.5.0 新增 47 个定理，当时累计 201 个审计声明，其中 198 个来自本工程、3 个复用此前工程。

## v0.4.0：局部交换及均匀相对顺序

| 本轮源码 | 内容 |
| --- | --- |
| [LocalSwap.lean](DirectionA/LocalSwap.lean) | 仅在局部相邻时交换两个端点；触发条件保持、两次交换还原、真正的全排列双射及求和不变性 |
| [LocalSwapGain.lean](DirectionA/LocalSwapGain.lean) | 其他顶点的前驱数不变、两个端点的精确选择差、正反两种顺序及绝对收益恒等式 |
| [RelativeOrders.lean](DirectionA/RelativeOrders.lean) | 从全排列构造局部相对顺序；对子块内部重标号；各局部顺序的纤维计数相等及均匀求和律 |
| [LocalUniformGain.lean](DirectionA/LocalUniformGain.lean) | 实际交换统计只依赖局部顺序；消去全图排列数，连接实际选择间隙与实际图亏损 |
| [LocalDefectMargin.lean](DirectionA/LocalDefectMargin.lean) | 构造非真孪生边的正收益前缀见证；局部阶乘计数；仅依赖最大度的粗亏损下界 |

对核心边 uv，令 B 为两端点及其全部核心邻点的并，r=|B|。u、v 只须在 B 的相对顺序中相邻，不要求在全图排列中相邻。实际变换定义为：局部相邻时交换 u、v 的位置，否则保持原排列。

已验证该变换是 involution，因此是双射，保持均匀有限计数。并且只有两个端点的入选状态可能改变。令 D(π) 为对应的加权阈值差，已证明

```math
|W(\pi)-W(\sigma\pi)|
=\mathbf1_{\{u,v\text{ 局部相邻}\}}|D(\pi)|.
```

进一步，对任意只依赖 B 中相对顺序的统计，已证明全图平均与局部平均相等。特别地，设 J(ρ) 为局部顺序 ρ 对应的上述非负绝对收益，则

```math
\frac1{2r!}\sum_{\rho\in\mathrm{Orders}(B)}J(\rho)\le T_0,
\qquad
L+\frac1{2r!}\sum_{\rho\in\mathrm{Orders}(B)}J(\rho)\le\mathfrak d.
```

其中局部顺序的扩展由 `extendRelativeOrder` 具体构造；收益与扩展时块外顶点如何排列无关，已经证明。全图顶点数的阶乘已消去。对核心边还验证了 r≤d_H(u)+d_H(v)≤2Δ。

对正权重、核心度至少 k+1 的非真孪生边，已构造某个实际局部顺序使 J 至少为两端较小权重。因此

```math
\min(w_u,w_v)\le2r!\,T_0.
```

若两端都是 A3 的好核心，其权重均至少为 1，进一步得到真实图论结论

```math
N_H[u]\ne N_H[v]\quad\Longrightarrow\quad
1\le2(2\Delta)!\,\mathfrak d.
```

故亏损小于 1/[2(2Δ)!] 时，任意相邻好核心的闭邻域必相同。这是 v0.4.0 的阶乘粗界；v0.6.0 已进一步证明上面的多项式阈值。v0.7.0 已补多块修复与打包预算，最终删点构造仍需实现。

## v0.3.0：A3 定量证明的已验证部分

| 本轮源码 | 内容 |
| --- | --- |
| [QuantitativeExchange.lean](DirectionA/QuantitativeExchange.lean) | 无取等假设的精确交换差；任意排列双射的平均绝对收益界；直接连接实际图亏损 |
| [PrefixIntegrals.lean](DirectionA/PrefixIntegrals.lean) | 从微积分基本定理证明真实区间积分、阶乘公式及 Bernstein 质量积分 |
| [SwitchGain.lean](DirectionA/SwitchGain.lean) | 两点条件绝对值下界、指标恒等式、A3.O.11 的两事件积分公式及 k=0 边界 |
| [PolynomialGain.lean](DirectionA/PolynomialGain.lean) | 积分模型的统一正收益系数、最优参数的 A/w 比值上界、交换费用的 32Δ⁶ 算术估计 |
| [MatchingSavings.lean](DirectionA/MatchingSavings.lean) | 构造最大权重且支配核心的选择；独立集对匹配的节省；含全部未覆盖匹配边的支配转移及亏损预算 |

设 N 为实际顶点集全排列的数目，W(π) 为排列 π 选择的真实总权重。对任意全排列类型上的双射 σ，已证明

```math
\frac1{2N}\sum_{\pi}|W(\pi)-W(\sigma\pi)|\le T_0,
\qquad
L+\frac1{2N}\sum_{\pi}|W(\pi)-W(\sigma\pi)|\le\mathfrak d.
```

这里 T₀ 是实际 beta 与实际排列均值之差，不是一个外加的非负变量。v0.4.0 已补具体局部交换双射及局部均匀相对顺序律。原先单个指定前缀的粗界含全图排列数 N；新版局部粗界已消去 N，但仍不能据此宣称得到了多项式稳定性。

积分使用 mathlib 的真实 `intervalIntegral`，没有另定义一个返回目标数值的“积分”。已证明

```math
\int_0^1 t^n(1-t)^m\,dt=\frac{n!m!}{(n+m+1)!}.
```

对 0≤j≤n，令 Bₙⱼ(t)=binom(n,j)tʲ(1−t)ⁿ⁻ʲ，则

```math
\int_0^1 B_{nj}(t)\,dt=\frac1{n+1},\qquad
\int_0^1 t(1-t)B_{nj}(t)\,dt=
\frac{(j+1)(n-j+1)}{(n+1)(n+2)(n+3)}.
```

令 I(d,k) 为两个相应事件的加权积分之和，k=0 时省去 k−1 事件。对 d≥2k+2，已验证

```math
I(d,k)=\frac{(k+1)(d-k-1)+k(d-k)}{(d-1)d(d+1)}.
```

对 d≤D、1≤r≤2D、0≤w₋≤w，可推出

```math
\frac{wI(d,k)}r\ge
\lambda_0(D,k,w_-):=\frac{w_-(k+1)}{4D(D^2-1)}.
```

对 D≥2、D≤Δ、w₋>0、0≤A≤4w₋，令 h(D)=2Σⱼ₌₀³(D−1)ʲ，已验证

```math
\frac{A h(D)}{\lambda_0(D,k,w_-)}\le32\Delta^6.
```

最优参数对应的 A≤4w₋ 也由已有的全部最优参数定理推导。v0.3.0 验证上述积分与代数部分；v0.6.0 已补实际图排列收益至少为 λ₀ 的证明。**仍未完成 32Δ⁶ 删点定理。** 论文优化常数中的另外两项和最终结构删点证书仍需实现。

图论方面，对一个实际最大权重核心选择 A 以及全部未被 A 覆盖的外部匹配 M，已证明

```math
\gamma_k(G)\le |Q|-\beta-|M|,\qquad
\mathfrak d\ge L+T_0+|M|.
```

最大权重且支配核心的 A 的存在性也已构造。这里 M 的每条边必须在同一次选择后实际未被覆盖；尚未通过随机选择把总匹配数 q 转化为论文的 p*q 期望项。

## v0.2.0：等号结构证明

对 Δ ≥ 2k+4、无孤立顶点、最大度至多 Δ 的实际图，新增证明链为：

```text
实际 beta 取等 → 任意注入顺序取等 → 前缀相邻交换方程
→ 正权重真孪生刚性 → 核心分量为完全图且分配数一致
→ 避开两个指定归属核心的最大权重选择
→ 任何外部边都会节省一个支配点 → 外部独立
→ 内在叶冠分解的充要刻画 → 实际连通分量的显式叶冠图同构
```

`positive_selection_equality_iff` 完成 A2.3.3 的双向条件。`equality_iff_optimal_corona_core` 给出

```math
\gamma_k(G)=C_{\Delta,k}|V(G)|
\quad\Longleftrightarrow\quad
\exists K,\;\mathrm{OptimalCoronaCore}(G,K,\Delta,k).
```

右侧是实际图的核心与归属分割条件：核心每个分量为完全图、每个核心的分配数最优且度饱和、外部点相互独立。该谓词没有包含支配数等式、下界或待证证明字段。度饱和推出每个外部点只有其归属核心作为邻点。

`every_vertex_in_corona_component` 对任意原图顶点定位其实际连通分量，并构造

```math
\mathrm{cor}(K_m,a)\;\cong\;G[\{y:x\text{ 与 }y\text{ 可达}\}],
\qquad a\in\mathcal A_{\Delta,k},\quad m+a=\Delta+1.
```

这里使用 mathlib 的真实 `SimpleGraph.Reachable` 和图同构 `≃g`。充分性用内在分解条件证明，适用于任意有限多个块，不假设一般性质的支配数对分量并可加。尚未另外封装“输入任意外给的分量同构数据，自动提取核心分配”的接口。

`sandwich_equality_iff_corona_core` 证明夹逼性质共享同一内在等号分解，不额外假设遗传性或分量并封闭性。

| 本轮源码 | 内容 |
| --- | --- |
| [RankExchange.lean](DirectionA/RankExchange.lean) | 顺序归一化、任意前缀构造、精确交换方程 |
| [PositiveRigidity.lean](DirectionA/PositiveRigidity.lean) | k=0 与 k>0 的正权重集合刚性、边端点真孪生 |
| [CoreBlocks.lean](DirectionA/CoreBlocks.lean) | 核心块分割、完全性、实际核心可达分量 |
| [BlockSelection.lean](DirectionA/BlockSelection.lean) | 避开指定核心的最大权重选择 |
| [OutsideEdges.lean](DirectionA/OutsideEdges.lean) | 严格补全收益、排除所有外部边 |
| [EqualityClassification.lean](DirectionA/EqualityClassification.lean) | 正权重取等双向条件、一般图和夹逼性质的分解充要刻画 |
| [CoronaComponents.lean](DirectionA/CoronaComponents.lean) | 原图实际连通分量与标准叶冠图的显式同构 |

## 本版新增的已证明结论

全部结论使用此前工程的真实图、退化性、最小支配数和极值常数定义。记

```math
\mathfrak d=C_{\Delta,k}|V(G)|-\gamma_k(G),\qquad
\ell(a,d)=C_{\Delta,k}(a+1)-a+
\min\left\{1,\frac{k+1}{d+1}\right\}(a-1).
```

这里 `gammaK` 是 `DominationTransfer.gamma` 的简写；不是一个满足所需性质的抽象变量。

| 结论 | 源码及主要定理 |
| --- | --- |
| 全部最优整数；正根为整数时恰好出现相邻并列 | [AllParameters.lean](DirectionA/AllParameters.lean)：`all_optimal_parameters` |
| 最优参数满足 a ≥ 2、a + 2k + 2 ≤ Δ | [Parameters.lean](DirectionA/Parameters.lean)：`optimal_parameter_bounds` |
| 局部损失为零，当且仅当参数最优且核心度饱和 | 同上：`localLoss_eq_zero_iff` |
| 实际亏损 ≥ 局部损失总和 + 实际选择间隙 | [Budget.lean](DirectionA/Budget.lean)：`allocation_budget` |
| 图取等时，全部局部损失及选择间隙为零 | 同上：`equality_budget_rigidity` |
| 图取等时，每个外部点只有其归属核心这一个核心邻点 | 同上：`equality_unique_core_neighbor` |
| 选择下界取等时，每一个排列的选择权重相同 | [SelectionRigidity.lean](DirectionA/SelectionRigidity.lean)：`every_order_tight` |
| 叶冠图全部最优集：任取 k+1 个核心，加入其余核心的全部叶子 | [CoronaOptima.lean](DirectionA/CoronaOptima.lean)：`corona_all_optima`；也适用于夹逼性质 |
| 最优参数叶冠图确实满足零亏损；实际最优集数为二项式系数 | [EqualityModels.lean](DirectionA/EqualityModels.lean)：`optimal_corona_equality`、`number_of_actual_corona_optima` |
| 任意底图 H 的单叶冠支配数为 \|V(H)\|，并刻画全部最优集 | [SingleLeaf.lean](DirectionA/SingleLeaf.lean)：`leafCorona_gamma`、`leafCorona_all_optima` |
| 有限局部正损失间隙严格大于零；坏核心及其分配点有线性删除界 | [StabilityBudget.lean](DirectionA/StabilityBudget.lean)：`lossGap_pos`、`bad_core_deletion_bound` |
| 列表着色的贪心构造及全参数精确极值常数 | [ListColoring.lean](DirectionA/ListColoring.lean)：`degenerate_listColorable`、`list_coloring_exact_constant` |

在 Δ ≥ 2k + 4 时，定义有限集合

```math
\mathcal A=\{a\in\{1,\ldots,\Delta-k-1\}:f_{\Delta,k}(a)=C_{\Delta,k}\}.
```

令 t 为此前工程中的正根，a₀=⌈t⌉。本版证明

```math
a\in\mathcal A\iff a=a_0\ \text{或}\ (a=a_0+1\ \text{且}\ a_0=t).
```

对 cor(Kₘ,a)，m ≥ k+1、a ≥ 2，全部最优支配集及其数量均已验证：

```math
D=T\cup\bigcup_{v\notin T}P_v,\qquad |T|=k+1,
\qquad \#\{\text{最优集}\}=\binom m{k+1}.
```

对任意底图 H 的单叶冠，最优集恰好从每个核心与叶子对中选一个，且所选核心在 H 中诱导 k 退化图。底图允许孤立顶点。

## 稳定性覆盖的准确边界

`lossGap` 是所有允许整数对 (a,d) 的正局部损失的实际有限最小值，记为 η。已证明 η>0。对任意合法核心分配，令 B 为“分配数不最优或核心度不饱和”的坏核心集，X 为 B 连同它们全部归属点，则

```math
\eta |B|\le\mathfrak d,\qquad
|X|\le\frac{\Delta+1}{\eta}\mathfrak d.
```

**初版这个仅由坏核心构造的 X 不保证剩余图属于完整等号图族。** 后续的匹配阶段删除集已证明剩余实际分量为最优叶冠图；v0.13.0 又由实际匹配公共预算支付 2M*q，得到上面的含 W_B、L、T₀ 的明确费用界。v0.14.0 已进一步验证完整的统一 `|Z| ≤ 32Δ⁶𝔡` 图论定理及实际最优叶冠分量；v0.15.0 已验证精确 κ* 和使用 λ₀ 的 K₀；论文基于精确 λ* 的更小完整优化常数仍待完成。

`common_budget_max` 只验证 A3.O.15 的公共预算算术；它不构造图论证书。不得将该算术引理表述为已经完成稳定性定理。

## 与此前工程的连续性

依赖相邻 [DominationTransfer](../DominationTransfer/README.md)，后者依赖 [ForestBipartite](../ForestBipartite/README.md)。没有另建一套图、支配数或精确常数来绕开一致性问题；k=1 的森林与此前定义的点态一致性继续由前一个工程保证。两个依赖工程的公开源码保持原样。

依赖工程已有 A1 的转移原理、加权选择、精确常数、夹逼定理、闭式最优参数、半数阈值及孤立点修正。本工程不将这些复用结论重复计为新增论文证明。

## 复现与审计

工具链固定为 Lean **4.35.0-rc3**，mathlib 固定到 `c55e6e786f49471c72fbddbec5415808896aec1e`。保留三个相邻目录：

```text
formalization/
  ForestBipartite/
  DominationTransfer/
  DirectionA/
```

在 `DirectionA` 下运行：

```powershell
lake exe cache get
lake build
lake env lean Audit.lean
```

Windows 工作区可运行 `./build.ps1`，它优先使用工作区已有的同版 Lean；其他环境使用安装好的固定工具链。源码包不含本机编译器和 `.lake` 缓存，首次复现需下载依赖及缓存。

本版于 **2026-11-30** 实际编译与公理审计。关键声明及本轮全部公开定理清单在 [Audit.lean](Audit.lean)，结果保存在 `verification/`。已完成证明不使用占位证明、自定义公理或 `native_decide`，公理依赖不超出 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`。这说明列出的 Lean 声明通过内核验证；不表示尚未覆盖的 PDF 命题也已验证。

源 PDF Git blob：`420343d923b6b765339112acc82d6dfaf7a8490a`。SHA-256：`6d930b4f6e61500d8b65a06383bc9a3716b33bf519fa0a80a9ab4f4022eb2310`。
