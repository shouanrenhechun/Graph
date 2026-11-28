# 论文与 Lean 工程对应

基准：2026-10-09 公开稿，7 页，SHA-256 见 README。

| 论文位置 | Lean 对应 | 状态与证明方式 |
| --- | --- | --- |
| §1：退化、结构支配、极值常数 | `Degeneracy.lean`、`Extremal.lean` | 实际诱导低度定义；真实最小基数与所有有限图上的实数上确界 |
| §1：退化顺序等价 | `degenerate_iff_order` | 双向证明，删除低度顶点构造顺序；任意子集取最大秩顶点反推 |
| §2：核心与唯一分配 | 相邻 `ForestBipartite/Core.lean` | 复用已验证证明；最小普通支配集中最大化内部边数，得到外部私有邻点，替代论文的最大匹配证明路线 |
| 定理 3.1、(7)--(10) | `Transfer.lean / transfer_beta` | 真实有限最大值 beta；包含极大扩充、独立补全与唯一计数；不要求遗传性 |
| 引理 4.1、(11) | `Selection.lean / weighted_degenerate` | 任意 k，包括零；精确有限排列计数，无概率黑箱或未证明加权接口 |
| (12)、(13) | `Bounds.lean / local_budget`、`degenerate_upper_bound` | 覆盖全部局部参数及边界，构造实际退化支配集 |
| 命题 5.1、(14)、(15) | `Corona.lean`、`Extremal.lean / corona_gamma` | 真实叶冠图的阶数、最大度、连通性、强制叶子计数与达到下界的选集 |
| 主定理 1.1、(3) | `main_exact_constant`、`exists_sharp_graph` | 全部 Δ ≥ 1、k ≥ 0；半数区间用 cor(KΔ,1)，不只用最大度不足的 K2 |
| 连通及精确最大度版本 | `Main.lean / connected_constants`、`exact_degree_constants` | 全部 Δ ≥ 1、k ≥ 0，适用于任意夹逼性质 |
| 定理 6.1、(16) | `property_squeeze` | 仅两个夹逼包含关系，不误加孤立点封闭或遗传条件 |
| 推论 6.2、(17) | `shared_mathlib_constants` | 自行证明贪心着色；禁团连接到真实诱导图的 mathlib `CliqueFree` |
| 推论 7.1、(19) | `candidate_half_difference`、`half_threshold`、`exact_half_threshold` | 半数阈值的全参数当且仅当证明 |
| (20)--(24) | `Optimization.lean` | 相邻差、k=0 特殊分支、一般正根、取整范围与有限整数最优化 |
| 与森林论文一致 | `Consistency.lean`、`Main.lean / forest_consistency` | k=1 的退化与实际森林逐图等价；最小支配数一致；共同极值公式一致 |
| (27) | `isolated_additivity_closed`、`degenerate_isolated_additivity` | 对遗传且孤立点封闭的性质证明准确加法；`gammaWithin` 是删去孤立点后诱导区域上的实际最小化 |
| (28) | `isolated_upper_bound`、`isolated_property_upper` | 构造删点后的退化支配集并加入孤立点；夹逼性质仅用退化包含关系得到上界 |
| §8 数值表 | `Values.lean` | 全部 20 项，结论针对真正的极值常数；不作为一般定理的前提 |
| 推论 9.1、(29)、(30) | `Sparse.lean` | 核心选择到支配预算的条件性接口、半数推论、最大度版本；选择输入显式列为假设 |

未覆盖：§6 的 cor(C4,2) 差异例子，(25)、(26) 的固定 k 渐近展开，§9 的具体退化划分与平面图四色实例。它们没有作为公理加入，也不是主定理的依赖。

模型说明：论文只对具有可行结构支配集的性质使用有限支配数。工程以可行性的证明参数定义 `gamma`；在夹逼类中可行性已由退化支配构造证明，不以有限值替代不可行问题的正无穷。

`PropertyFamily` 的两个包含关系在所有有限图及其选集上量化。因此传统同构封闭图性质可直接实例化，证明不依赖某个固定图阶数或有限枚举范围。
