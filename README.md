# 图论研究 · Graph Theory Research

**结构支配的精确常数、等号图与稳定性，以及加权选择和异质阈值模型的团缺额补偿。**

本仓库从“满足结构限制的支配集最少要选多少顶点”出发，建立最大度下的精确极值公式，再研究等号结构、最小度与禁团条件，以及加权选择相对于随机排列基准还能改进多少。

Exact extremal constants, equality cases, and stability for structural domination, with sharp compensation for weighted induced degenerate selection.

**基础两篇论文与方向 A 的主要数学结论已通过 Lean 4 形式化验证。** [森林/二部支配](formalization/ForestBipartite/README.md)、[一般退化转移与性质夹逼](formalization/DominationTransfer/README.md)、[方向 A 等号图与稳定性](formalization/DirectionA/README.md)三个工程均有实际构建与公理审计记录。方向 A 当前为 **v0.42.0**，包含 **196 个证明模块、198 个 Lean 文件、1300 项声明审计**，并覆盖完整稳定性数表、全局最优集计数、列表着色和渐近推广。可直接下载[含全部三个工程的验证包](output/lean/direction_A_formalization_v0.42.0.zip)；[原文旁注澄清](formalization/DirectionA/BOUNDARY_NOTES.md)随包公开。

## 主要成果

全文研究有限简单图。记 n 为顶点数，γₖ(G) 为使所选顶点诱导 k 退化图的最小支配集大小。特别地，γ₁ 是森林支配数。极值常数表示相应图类中 γₖ(G)/n 的上确界。

### 1. 森林支配与二部支配的精确常数

对非空、无孤立顶点且最大度至多 Δ 的图，两种约束共享精确极值常数。对整数 Δ ≥ 4，

```math
c_{\Delta}^{\mathrm{acyclic}}
=c_{\Delta}^{\mathrm{bip}}
=
\max_{1\le a\le\Delta-2}
\frac{2+a(\Delta-a-1)}
     {(\Delta-a+1)(a+1)}.
```

其中 a 取整数，一个最优参数为

```math
a_{\Delta}
=
\left\lceil
\frac{\sqrt{8\Delta(\Delta-2)+1}-2\Delta+1}{2}
\right\rceil.
```

当 Δ = 1、2、3 时，两个常数均为 **1/2**。完全图叶冠达到上界，例如 Δ = 6 时，精确比例为 **8/15**。

[基础论文 PDF](output/pdf/forest_bipartite_domination_theorem.pdf) · [Lean 主定理源码](formalization/ForestBipartite/ForestBipartite/Main.lean) · [形式化说明与构建方法](formalization/ForestBipartite/README.md)

### 2. 一般退化支配的精确公式

对整数 Δ ≥ 1、k ≥ 0，在非空、无孤立顶点且最大度至多 Δ 的图类上，

```math
c_{\Delta,k}
=
\max\left(
\frac12,\;
\max_{1\le a\le\Delta-k-1}
\frac{k+1+a(\Delta-a-k)}
     {(\Delta-a+1)(a+1)}
\right).
```

内层取整数 a，范围为空时只保留 1/2。半数阈值恰为

```math
c_{\Delta,k}=\frac12
\quad\Longleftrightarrow\quad
\Delta\le2k+3.
```

任何包含所有 k 退化图、且其成员都不含 Kₖ₊₂ 的图性质，也共享这个极值常数。

[转移原理与性质夹逼 PDF](output/pdf/domination_transfer_hierarchy.pdf) · [Lean 主定理与性质夹逼](formalization/DominationTransfer/DominationTransfer/Extremal.lean) · [形式化说明](formalization/DominationTransfer/README.md)

### 3. 方向 A · 完整等号图与定量稳定性

**主要数学结论已完成 Lean 4 形式化验证，源码 v0.42.0 已公开。** 方向 A 延续前两篇的同一图类、精确常数与匹配归属转移，进一步刻画两种参数范围的全部等号图，并控制接近等号的图到极值结构的删点距离。

令 ℰΔ,ₖ 为完整等号图族，定义真实极值亏损与最小删点距离：

```math
\xi_{\Delta,k}(G)=C_{\Delta,k}n-\gamma_k(G),\qquad
r_{\Delta,k}(G)=\min\left\{|X|:G-X\in\mathcal E_{\Delta,k}\right\}.
```

在 Δ≥2k+4 时，已形式化证明完整等号图恰为最优完全图叶冠的不交并，以及显式稳定性界

```math
r_{\Delta,k}(G)\le\widehat K_{\Delta,k}\,\xi_{\Delta,k}(G),
\qquad\widehat K_{\Delta,k}\le32\Delta^6.
```

例如 Δ=6、k=1 时，精确参数稳定性系数为 **43200/7**；原文十行数表的精确值、整数取整及实际图删点推论均已验证。半数范围 Δ≤2k+3 的完整分类及临界、非临界稳定性也已形式化，包含独立支配的六点例外。

全局最优支配集由真实连通分量上的局部最优集独立组合。严格高于半数的等号图，其全部最优集数量满足

```math
|\mathrm{Opt}_k(G)|=\prod_{c\in\mathrm{Comp}(G)}\binom{m_c}{k+1},
```

其中 m_c 为该分量叶冠的核心大小。不同分量可采用不同并列最优参数，空图也包含在公式内。列表着色精确常数、全部比例相变、固定内部比例的二阶展开、固定 k 的精细渐近以及 A6 的两种精确删点构造均有对应证明。

原文森林旁注另有[澄清说明](formalization/DirectionA/BOUNDARY_NOTES.md)：全体顶点达到最大可选权重，不自动意味着随机排列选择期望界取等；P₃、k=1、单位权重时二者分别为3和8/3。该说明与原PDF一同保留，引用时请同时核对。

[方向 A PDF](output/pdf/direction_A_equality_stability_proof.pdf) · [Lean 源码与构建说明](formalization/DirectionA/README.md) · [论文逐项覆盖表](formalization/DirectionA/PAPER_MAP.md) · [完整验证 ZIP](output/lean/direction_A_formalization_v0.42.0.zip)

### 4. 方向 B · 最小度至少二时的半数界

对非空图，若 k ≥ 1、最小度至少 2 且最大度至多 2k + 4，则

```math
\gamma_k(G)\le\frac n2,
\qquad
c_{\Delta,k}^{(\delta\ge2)}=\frac12
\quad(2\le\Delta\le2k+4).
```

等号图得到完整分类：

```math
\gamma_k(G)=\frac n2
\quad\Longleftrightarrow\quad
G\text{ 是若干个四圈的不交并}.
```

因此最小度条件将一般图类的半数范围**延长一级**。稿件同时给出删点稳定性和五分之二的部分结果，一般五分之二命题仍开放。

[方向 B PDF](output/pdf/direction_B_min_degree_two_proof.pdf)

### 5. 方向 C · 树宽、退化度与禁团限制

对非空、无孤立顶点、最大度至多 7 且不含 K₆ 的图，

```math
\gamma_1(G)\le\frac{11}{20}n.
```

常数 **11/20 最佳**。等号图恰为给 K₅ 的每个顶点各添加三片专属叶子所得图的不交并，并有显式线性稳定性。

最大度至多 8 且树宽至多 4 时，精确常数为

```math
c_{8,4,1}^{\mathrm{tw}}=\frac{14}{25}.
```

最大度至多 8 的四退化图类与禁 K₆ 图类则满足

```math
\frac{14}{25}
\le c_{8,4,1}
\le c_{8,K_6\text{-free},1}
\le\frac{2281}{4000}.
```

这两个图类取比例上确界时仍要求原图非空、无孤立顶点。后两个精确常数是否均为 **14/25** 仍开放。

[方向 C PDF](output/pdf/direction_C_research_paper.pdf)

### 6. QWSE · 统一团缺额界与加权选择的尖锐补偿

#### 异质阈值下的统一补偿

最新统一稿《团缺额补偿的统一界与尖锐性》将研究扩展到**加权部分激励（PI）与离散目标集选择（TSS）**。对任意有限简单图、非负权重及整数阈值 0 ≤ θᵥ ≤ dᵥ，记两个优化问题的最小成本分别为 PI、TSS。它们的随机排列基准与节省量为

```math
B_{\mathrm{PI}}=\sum_v\frac{w_v\theta_v(\theta_v+1)}{2(d_v+1)},
\qquad
B_{\mathrm{TSS}}=\sum_v\frac{w_v\theta_v}{d_v+1},
\qquad
\eta_M=B_M-M.
```

对正度顶点定义阈值比例、团缺额及补偿泛函：

```math
p_v=\frac{\theta_v}{d_v},
\qquad
W_v=w_v\min(p_v,1-p_v)^2,
\qquad
h_v=d_v+1-\omega(G[N[v]]),
\qquad
S_j=\sum_{d_v>0}\frac{W_vh_v}{d_v^j}.
```

孤立点的补偿按零计。统一稿证明

```math
\eta_{\mathrm{PI}}\ge\frac{S_2}{512},
\qquad
\eta_{\mathrm{TSS}}\ge\frac{S_2}{1152}.
```

TSS 的度数分母指数 **2 最优，即使限制为正则图也不能降低**。PI 在 a 退化图上的下界改进为 **2⁻³⁴S₁/(a+1)**；无三角图及每个块为团或无三角图的图上，可达到 **cS₁**，其中 c > 0 是绝对常数。一般图另有最大度分母界，逐点一次分母是否普遍成立仍开放。

[首选阅读 · 统一研究稿 · 11 页](output/pdf/QWSE_unified_research_manuscript.pdf)

#### 固定配额的大参数精确式

设 r = k + 1、最小度至少为 r，顶点权重非负。记最大权诱导 k 退化子图权重为 βₖ(G,w)，定义随机排列基准、选择余量及局部团缺额：

```math
L_k(G,w)=\sum_v\frac{r w_v}{d_v+1},
\qquad
\eta_k(G,w)=\beta_k(G,w)-L_k(G,w),
```

```math
h_v=d_v+1-\omega(G[N[v]]),
\qquad
Y(G,w)=\sum_v\frac{w_vh_v}{d_v^2}.
```

QWSE 研究使下式对相应图权对成立的最佳系数 cₖ*：

```math
\eta_k(G,w)\ge c_k^*Y(G,w).
```

前期固定配额综合稿给出**充分大的整数 r** 下的精确值，统一稿第 8 节汇总该结果并标明证明来源：

```math
c_{r-1}^{*}
=
\begin{cases}
\displaystyle
\frac{2r}{(r+1)(r+2)},
& r\text{ 为偶数},\\[8pt]
\displaystyle
\frac{2r^2}
{(r+1)(r+3)
\left(r+1-\left\lceil(r+3)/3\right\rceil\right)},
& r\text{ 为奇数}.
\end{cases}
```

因此，沿偶数 r 和奇数 r 分别有

```math
c_{r-1}^{*}\sim\frac2r,
\qquad
c_{r-1}^{*}\sim\frac3r.
```

稿件还给出稳定性、逐点配额扰动，以及核删点、阈值激活、禁子图和高围长图中的推广。精确式开始成立的最小 r 仍待确定。

[固定配额综合稿 · 11 页](output/pdf/QWSE_sharp_compensation_research_draft.pdf) · [完整研究汇编 · 95 页](output/pdf/QWSE_complete_research_compendium_W1_V23.pdf)

统一稿还通过目标集与异质诱导退化选择的对应关系，给出异质配额的逐点补偿。该泛函包含阈值因子 Wᵥ，与固定配额精确式所优化的 Y 不同，两个归一化应分别使用。

### 7. 零强制配置计数的显式反例

构造一个有 **396 个顶点、395 条边、最大度 27** 的树 T，并用直接计数证明

```math
\tau(T)>8^{198}=8^{|V(T)|/2}.
```

这否定了手稿所述“所有有限简单图均满足 τ(G) ≤ 8 的 n/2 次方”的配置计数猜想。仓库附有树的边表、整数证书和核验程序。

[反例 PDF](output/pdf/zero-forcing-396-vertex-counterexample.pdf) · [直接计数证明](repro/zero-forcing/counterexample_proof.md) · [边表与证书](repro/zero-forcing/counterexample_certificate.json)

## 一条连续的研究主线

**精确极值 → 等号与稳定性 → 受限图类 → 加权选择的尖锐补偿**

基础两稿通过“匹配支配核心、外部顶点唯一归属、加权选择、独立补全”求出一般图类的精确常数。完全图叶冠提供达到上界的构造。

- **方向 A** 保持相同的图类与常数，追问哪些图取等，以及接近取等的图离极值结构有多远。
- **方向 B** 加入最小度至少 2 的条件，排除原有的带叶锐例，求出新的半数范围、等号图和稳定性。
- **方向 C** 限制原图的退化度、树宽或团结构，研究精确常数还能降低多少。
- **QWSE** 深入共同方法中的加权选择步骤，用超出随机排列基准的收益，定量刻画局部缺边、团缺额和权重不均匀性；最新统一稿进一步将该方法连接到异质阈值的部分激励、目标集选择与诱导退化选择。

例如，最大度至多 6 时，基础图类的森林支配精确比例为 **8/15**；再要求最小度至少 2，比例降为 **1/2**。最大度至多 7 时，一般图类的精确比例为 **5/9**；再要求禁 K₆，比例降为 **11/20**。

将 QWSE 补偿界代回结构支配转移时，最小度假设要在**核心图**上核对。

## QWSE 阅读指南

| 想了解什么 | 推荐材料 |
| --- | --- |
| 首次阅读：统一模型、主要界与尖锐性 | [《团缺额补偿的统一界与尖锐性》· 11 页](output/pdf/QWSE_unified_research_manuscript.pdf)；§§2–7 展开异质阈值主线证明，§8 汇总固定配额成果与来源 |
| 固定配额的奇偶精确式、稳定性与配额扰动 | [《加权诱导退化选择的尖锐补偿》· 11 页](output/pdf/QWSE_sharp_compensation_research_draft.pdf)；统一稿所引用的前期综合稿 |
| 从 W1 到 V23 的研究脉络、勘误和版本状态 | [完整研究汇编 · 95 页](output/pdf/QWSE_complete_research_compendium_W1_V23.pdf) |
| 统一局部补偿、概率工具与基本证明链 | [QWSE 合稿 · 9 页](output/pdf/QWSE_merged.pdf) · [Markdown 源稿](output/pdf/QWSE_merged.md?plain=1) |

完整汇编保留历史版本的假设与勘误。其中 V8–V16 的部分常数优化属于条件性预算，阅读和引用时应同时查看所附状态说明。

统一稿沿用部分前期有限证书与分量排除证明，相关出处见其 §§8–9；它与固定配额综合稿互为补充。关于学术优先性的系统查新尚待完成。

## 运行计算复核

以下命令复核 [`v0.1.0` 首版](https://github.com/shouanrenhechun/Graph/releases/tag/v0.1.0)所附的基础定理实例、部分等号结构和零强制反例。Python 脚本使用 Python 3.10 或更新版本及标准库，等号结构复核另需 Node.js。

```sh
git clone --branch v0.1.0 https://github.com/shouanrenhechun/Graph.git
cd Graph
python repro/domination/prove_general_cn.py
python repro/domination/prove_acyclic_extension.py
python repro/domination/verify_domination_chain.py
node repro/domination/equality/verify_domination_equality.js
python repro/zero-forcing/counterexample_verify.py
```

| 复核 | 范围与输出 |
| --- | --- |
| 二部支配、森林支配 | 两项分别检查了 28,263 张二至六点的无孤立标号图，另有随机实例与 15 个叶冠等号构造。 [二部支配记录](repro/domination/general_cn_results.json) · [森林支配记录](repro/domination/acyclic_results.json) |
| 一般转移与公式 | 穷举 $k=0,1,2,3$ 的 113,052 个图与参数组合，并对 3,200 组最大度与退化度参数做精确算术检查。输出 [JSON 记录](repro/domination/output/pdf/domination_chain_checks.json)。 |
| 等号结构 | 用有限图检查加权选择的等号条件、增加外围边的严格性及最优参数公式。 [计算记录](repro/domination/equality/domination_equality_checks.json) |
| 零强制计数 | 重新生成 [396 点证书](repro/zero-forcing/counterexample_certificate.json)，检查精确整数不等式及三个根的计算结果。 |

这些脚本的覆盖范围见各自的[结构支配说明](repro/domination/README.md)与[零强制说明](repro/zero-forcing/README.md)。A、B、C 各稿中的一般性定理和有限计算分别以稿内说明为准。

## Lean 形式化与核验

目前三个工程均有实际构建与公理审计记录。Lake 本地依赖链为 `DirectionA → DominationTransfer → ForestBipartite`，构建时请保持这三个目录相邻；完整 ZIP 已包含三个工程的全部公开源码和依赖锁定文件。

### 森林支配与二部支配

本仓库的 [ForestBipartite 工程](formalization/ForestBipartite/README.md)完成基础论文主定理 1.1 的完整证明链，**覆盖全部最大度参数，包含森林支配和二部支配两种真实上确界**。它使用 mathlib 的实际诱导无环图与二着色定义；核心存在性、全排列计数、加权森林选择、外部补全、叶冠锐例和整数优化均已证明。

| 已形式化的结论 | 源码入口 |
| --- | --- |
| 有限最大值公式、根式取整通项、连通图与最大度恰为 Δ 的版本（后两项 Δ ≥ 4） | [Main.lean](formalization/ForestBipartite/ForestBipartite/Main.lean) |
| 一般图的森林支配上界及逐核心预算 | [Budget.lean](formalization/ForestBipartite/ForestBipartite/Budget.lean) |
| k ≥ 2、a ≥ 1 的完全图叶冠的两种精确支配数、上确界闭合 | [Extremal.lean](formalization/ForestBipartite/ForestBipartite/Extremal.lean) |
| Δ = 1、2、3 的半数值，以及最大度六的共同极值 8/15 | [LowDegrees.lean](formalization/ForestBipartite/ForestBipartite/LowDegrees.lean) |
| 论文逐节对应与尚未覆盖的附带命题 | [PAPER_MAP.md](formalization/ForestBipartite/PAPER_MAP.md) |

### 一般退化转移与性质夹逼

[DominationTransfer 工程](formalization/DominationTransfer/README.md)完成第二篇论文的主定理及主要推论，覆盖 **Δ ≥ 1、k ≥ 0 的全部参数**。一般转移定理显式使用孤立点封闭条件；性质夹逼定理只要求包含全部 k 退化图且成员禁 Kₖ₊₂，不误加遗传性或孤立点封闭性。

| 已形式化的结论 | 源码入口 |
| --- | --- |
| 真实 beta 最大值、一般性质转移、任意 k 的加权选择 | [Transfer.lean](formalization/DominationTransfer/DominationTransfer/Transfer.lean) · [Selection.lean](formalization/DominationTransfer/DominationTransfer/Selection.lean) |
| 全参数精确常数、性质夹逼及共同叶冠锐例 | [Extremal.lean](formalization/DominationTransfer/DominationTransfer/Extremal.lean) |
| (k+1) 可着色与 mathlib 真实禁团图类、连通及恰最大度版本 | [Main.lean](formalization/DominationTransfer/DominationTransfer/Main.lean) |
| 半数阈值、k=0 分支、一般根式取整通项 | [Bounds.lean](formalization/DominationTransfer/DominationTransfer/Bounds.lean) · [Optimization.lean](formalization/DominationTransfer/DominationTransfer/Optimization.lean) |
| 孤立点修正，以及 k=1 与森林支配数逐图相等 | [Isolates.lean](formalization/DominationTransfer/DominationTransfer/Isolates.lean) · [Consistency.lean](formalization/DominationTransfer/DominationTransfer/Consistency.lean) |
| 稀疏图选择输入的条件性预算接口、论文全部 20 项表值 | [Sparse.lean](formalization/DominationTransfer/DominationTransfer/Sparse.lean) · [Values.lean](formalization/DominationTransfer/DominationTransfer/Values.lean) |
| 论文逐节对应及覆盖边界 | [PAPER_MAP.md](formalization/DominationTransfer/PAPER_MAP.md) |

### 方向 A：等号、稳定性与推广

[DirectionA v0.42.0](formalization/DirectionA/README.md)包含196个证明模块、198个Lean文件，根库导入全部模块；[1300项声明的公理审计](formalization/DirectionA/verification/axioms.txt)包含复用的基础结果。当前已记录的数学待办已处理，原文措辞澄清单列于 [BOUNDARY_NOTES.md](formalization/DirectionA/BOUNDARY_NOTES.md)。

| 已形式化的结论 | 源码入口 |
| --- | --- |
| 完整最优叶冠分量分类、外给分量同构到整图取等的双向接口 | [CoronaEqualityComponents.lean](formalization/DirectionA/DirectionA/CoronaEqualityComponents.lean) |
| 精确参数及统一32Δ⁶稳定性、全部十行数表与取整 | [ExactCoronaStability.lean](formalization/DirectionA/DirectionA/ExactCoronaStability.lean) · [StabilityTable.lean](formalization/DirectionA/DirectionA/StabilityTable.lean) |
| 全部半数等号图、非临界及两种临界稳定性 | [HalfRangeClassification.lean](formalization/DirectionA/DirectionA/HalfRangeClassification.lean) · [NoncriticalHalfDeletion.lean](formalization/DirectionA/DirectionA/NoncriticalHalfDeletion.lean) · [CriticalFinalStability.lean](formalization/DirectionA/DirectionA/CriticalFinalStability.lean) · [CubicFinalStability.lean](formalization/DirectionA/DirectionA/CubicFinalStability.lean) |
| 任意真实分量上的最优集双射与二项式乘积，四圈2/6局部计数 | [OptimalComponentProducts.lean](formalization/DirectionA/DirectionA/OptimalComponentProducts.lean) · [SquareOptimalSets.lean](formalization/DirectionA/DirectionA/SquareOptimalSets.lean) |
| 列表着色、比例相变与二阶展开、固定k精细渐近 | [ListColoring.lean](formalization/DirectionA/DirectionA/ListColoring.lean) · [MovingParameterLimit.lean](formalization/DirectionA/DirectionA/MovingParameterLimit.lean) · [MovingConstantExpansion.lean](formalization/DirectionA/DirectionA/MovingConstantExpansion.lean) · [FixedParameterExpansion.lean](formalization/DirectionA/DirectionA/FixedParameterExpansion.lean) |
| A6两种完整等号类上的精确删点距离及任意近极值见证 | [HalfPathSharpness.lean](formalization/DirectionA/DirectionA/HalfPathSharpness.lean) · [AboveHalfSharpness.lean](formalization/DirectionA/DirectionA/AboveHalfSharpness.lean) |
| mathlib完美匹配类型双射、孤点上确界1、零权刚性边界 | [PerfectMatchingAdapter.lean](formalization/DirectionA/DirectionA/PerfectMatchingAdapter.lean) · [IsolatesPermittedSupremum.lean](formalization/DirectionA/DirectionA/IsolatesPermittedSupremum.lean) · [BoundarySelectionExamples.lean](formalization/DirectionA/DirectionA/BoundarySelectionExamples.lean) |

[方向 A 构建记录](formalization/DirectionA/verification/build.txt) · [验证清单与源码哈希](formalization/DirectionA/verification/manifest.json) · [ZIP 的 SHA-256](output/lean/direction_A_formalization_v0.42.0.zip.sha256)

### 构建记录与范围

**基础两个工程于2026-11-29、方向A v0.42.0于2026-12-01实际编译并审计通过。** Lean 与 mathlib 固定为 `v4.35.0-rc3`，具体提交及依赖由工程文件锁定。最终定理仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorry`、自定义公理或 `native_decide`。

- 森林工程：[构建记录](formalization/ForestBipartite/verification/build.txt) · [公理审计](formalization/ForestBipartite/verification/axioms.txt)。
- 一般转移工程：[构建记录](formalization/DominationTransfer/verification/build.txt) · [22 项关键声明的公理审计](formalization/DominationTransfer/verification/axioms.txt)。
- 方向A工程：[构建记录](formalization/DirectionA/verification/build.txt) · [1300项声明公理审计](formalization/DirectionA/verification/axioms.txt) · [论文覆盖表](formalization/DirectionA/PAPER_MAP.md)。

首次配置请按[森林工程说明](formalization/ForestBipartite/README.md)与[转移工程说明](formalization/DominationTransfer/README.md)安装固定版本并获取依赖缓存，随后运行：

```sh
cd formalization/ForestBipartite
lake build
lake env lean Audit.lean
cd ../DominationTransfer
lake build
lake env lean Audit.lean
cd ../DirectionA
lake build
lake env lean Audit.lean
```

一般转移工程已包含孤立顶点修正。固定k的精细渐近、cor(C₄,2)逐图差异例子以及方向A的主要结论现由DirectionA工程验证，并与基础两稿衔接。转移论文§9中具体退化划分、平面图四色输入的实例化及基础论文附录A，不因方向A工程的发布自动视为已形式化；`Sparse.lean` 中的加权选择输入仍明确列为假设。方向B、方向C和QWSE的其他一般定理不在本次方向A核验声明内。

配套仓库 [Myproofone v0.1.0](https://github.com/shouanrenhechun/Myproofone/releases/tag/v0.1.0) 保留早期最大度至多六的二部支配工程及[一般转移的部分 Lean 笔记](https://github.com/shouanrenhechun/Myproofone/blob/v0.1.0/notes/DominationTransfer.lean)。历史笔记的状态以其说明为准；当前全参数一般转移主定理的完整核验见本仓库的 DominationTransfer 工程。

## 其他研究方向

[研究索引](research/README.md)汇集方向 A、B、C 的公开稿件，并追踪零强制、Vizing、控制理论，以及树自动机与谱理论等方向。

## 当前开放问题与研究状态

- 方向 B 的一般五分之二命题仍开放。
- 方向 C 中，最大度至多 8 的四退化图类与禁 K₆ 图类，目前共同下界为 **14/25**、共同上界为 **2281/4000**。两个精确常数是否均为 14/25 仍开放。
- QWSE 固定配额精确式开始成立的最小参数，以及一般图类上的尖锐统一补偿，仍有待进一步确定。
- 异质阈值 PI 在一般图上的逐点一次分母界仍开放；TSS 的二次分母指数已在统一稿中给出尖锐例子。

本仓库材料为持续修订的研究稿。各结论的假设、解析证明、条件性推导和有限计算范围，以对应稿件及勘误为准。

## 引用与版本

引用某个结论时，请写明手稿标题、相关定理或章节及所用版本。方向 A、B、C 和 QWSE 研究稿可按 PDF 首页日期和 GitHub 文件的固定链接引用。引用完整汇编时，还应注明篇号与全书页码。引用首版的计算代码或数据时，请注明 [`v0.1.0` 发布版本](https://github.com/shouanrenhechun/Graph/releases/tag/v0.1.0)与脚本或证书名称。机器可读引用信息见 [CITATION.cff](CITATION.cff)。
