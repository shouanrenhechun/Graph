# 论文与 Lean 源码对应

基准：2026-10-09 的 7 页公开 PDF，文件指纹见 README。

| 论文位置 | Lean 文件 / 定理 | 已验证的内容 |
| --- | --- | --- |
| §1 定义 | `Basic.lean`、`Extremal.lean` | 支配、诱导森林、诱导二部图、无孤立点、最大度、真实最小基数及真实实数上确界 |
| 引理 2.1 | `Core.lean / exists_private_core` | 最小普通支配集的外部私有邻点；等价地提供可匹配到外部的核心，证明路线不同于论文的最大匹配构造 |
| 引理 2.2、式 (5) | `exists_allocation`、`Allocation.vertex_count`、`Allocation.local_degree_bound` | 非空的唯一归属块、分割、顶点计数与局部度数预算 |
| 引理 3.1 | `RankProbability.lean`、`WeightedForest.lean / weighted_forest` | 全排列下的均匀秩计数、期望等式及至少一个排列达到期望 |
| 选择集合为森林 | `Basic.lean / oneEarlier_forest` | 用循环旋转与最大秩顶点排除实际诱导子图的任意圈 |
| 引理 3.2 所需扩充 | `Completion.lean / extend_oneEarlier` | 将带秩证书的选集扩充为核心上的支配森林，保持包含关系与权重结算；未另行陈述任意森林的通用扩充定理 |
| §4、命题 4.1 | `complete_core`、`Budget.lean / forest_upper_bound` | 外部残余极大独立集补全、唯一计数、逐核心预算、一般森林支配上界 |
| §5、命题 5.1 | `Corona.lean`、`Extremal.lean / corona_gamma` | 任意 k ≥ 2、a ≥ 1 的完全图叶冠图，最大度、阶数、连通性及两种精确支配数 |
| 定理 1.1、式 (2) | `Main.lean / theorem_1_1_max` | 与有限候选最大值相等的两个实际上确界 |
| §6、式 (17) | `Optimization.lean / adjacent_difference` | 相邻候选之差的精确有理恒等式 |
| 式 (3)、(4) | `root_properties`、`optimalParameter_maximizes`、`theorem_1_1_closed_form` | 正根范围、上取整范围、离散最优化及闭式精确常数 |
| §6.1 部分表值 | `LowDegrees.lean` | Δ = 4、6、12 的候选最大值；`gamma_six` 连接到两个真正的极值常数 |
| §7.1 小参数 | `small_exact_constant` | Δ = 1、2、3 的共同常数为 1/2 |
| 定理 1.1 附加图类 | `connected_constants`、`exact_degree_constants` | Δ ≥ 4 的连通图版本及最大度恰为 Δ 的版本 |

未覆盖：孤立顶点修正等式与不等式、渐近展开、`cor(C4,2)` 的逐图差异、附录 A、其余表值的单独命名结论。它们既没有作为公理加入，也不是主定理的依赖。

`Audit.lean` 审计的是最终定理的完整传递依赖。所有主结果均只有论文的图类与参数假设，证明中没有引入未证明的加权选择接口、核心接口或旧 Repair-Block 的容量 Hall 接口。
