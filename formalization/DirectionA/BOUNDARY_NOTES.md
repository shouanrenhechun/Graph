# 原文边界说明与取等措辞澄清

本说明对应固定来源稿《方向 A：退化支配的精确常数、完整等号图与定量稳定性》。原 PDF 保持原样；来源哈希见 `verification/manifest.json`。以下行号指工作区的对应 Markdown 转写。

## A1.1：遗传性不蕴含添加孤点封闭性

原文第17行的性质是“至多一个顶点”。`order_le_one_hereditary` 对任意顶点类型证明：若一个选集至多有一点，则其任意子集也至多有一点。

`order_le_one_not_closedUnderIsolated` 在两个实际孤点组成的图上给出反例：先选择其中一点，再添加另一个孤点，所得两点集不满足该性质。这验证的是原工程实际使用的 `HereditaryOn` 与 `ClosedUnderIsolated` 接口。

## A1.8：允许孤点后的真实上确界

原文第259行的比例极值改变，已用新的 `AdmissibleWithIsolates`、`ratioSetWithIsolates` 和 `cPropertyWithIsolates` 表述；原先排除孤点的 `cProperty` 定义保留。

`cPropertyWithIsolates_eq_one` 证明：对任何包含 k 退化选集的可行性质、任何最大度上界 Δ≥0，允许孤点且要求非空图时，真实支配数与阶数之比的上确界恰为1。只需要性质包含退化图，不需要遗传性、孤点封闭性或禁止团的另一侧条件。

上界来自真实可行最小支配集的大小不超过图阶；下界由任意正阶无边图达到，因为所有顶点都被强制选入。`exists_arbitrarily_large_isolates_sharp_graph` 进一步给出任意大阶数的实际取等图。

## A2.3.3：全点最优不等于选择期望界取等

原文第468行写道：“一个森林在 k=1 时也可由全体顶点取等，却未必为完全图。”在该段的加权选择取等语境中，这句话需要区分两种结论：

1. 森林的全体顶点是1退化选集；在正权下，它达到最大可选权重 β。
2. 最大权重 β 是否等于随机排列选择期望，仍取决于实际选择概率；结论1本身不能推出结论2。

实际三点路径 P₃ 的度数为1、2、1。在 k=1、单位权重下，Lean 分别验证：

```math
\beta_1(P_3;\mathbf 1)=3,\qquad
\sum_{v\in V(P_3)}\min\left\{1,\frac{2}{d(v)+1}\right\}
=1+\frac23+1=\frac83<3.
```

因此 P₃ 在 k=1 时是“全体顶点达到最大权重”的例子，不能作为“选择期望下界取等且分量不是团”的见证。这也不把“存在某个森林”的措辞扩大解释为“所有森林”；度数至多1的森林确实取等，但其分量本来就是团。

若要在删除最小度门槛后给出真正的正权取等、非团分量反例，可将同一 P₃ 的参数改为 k=2：此时所有真实截断选择概率均为1，期望与 β 都为3，而 P₃ 不满足 `TwinEdges`。该例由 `pathThree_two_positive_rigidity_counterexample` 验证。

这一例子针对实际排列期望。原文式(A2.16)的未截断表达式只在其最小度假设下使用；若将3/(d+1)直接延用到P₃,k=2，得到的是3/2+1+3/2=4，不能把它叫作该例的选择期望，也不能把本例称为原纸面未截断等式的反例。

零权重部分则没有这一歧义：`zero_weight_selection_equality` 对任意实际有限图、任意选集与任意 k 证明，最大权重和选择期望均为0。`pathThree_zero_weight_rigidity_counterexample` 在 k=0 时还满足最小度至少1，却不满足 `TwinEdges`，明确说明正权假设不可省略。

具体声明见 [BoundarySelectionExamples.lean](DirectionA/BoundarySelectionExamples.lean) 与 [IsolatesPermittedSupremum.lean](DirectionA/IsolatesPermittedSupremum.lean)。所有陈述通过根库构建与公理审计后，才计入对应版本的验证清单。
