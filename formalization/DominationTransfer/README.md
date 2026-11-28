# 结构支配转移、退化层级与性质夹逼 · Lean 4

本工程对[《结构支配的转移原理、退化层级与性质夹逼定理》](https://github.com/shouanrenhechun/Graph/blob/main/output/pdf/domination_transfer_hierarchy.pdf)的主要定理建立了可编译的 Lean 证明，覆盖任意 Δ ≥ 1、k ≥ 0。它复用相邻 [`ForestBipartite`](../ForestBipartite/README.md) 工程中已验证的核心分配、有限秩计数与叶冠图定义。

**2026-11-29 已实际编译、审计通过。** 不是未编译的论文转写，也不是将核心引理列为公理的证明框架。主结果无占位证明、无自定义公理、无 `native_decide`，只依赖 `propext`、`Classical.choice`、`Quot.sound` 三项 Lean 标准公理。

## 主结论

对所有 Δ ≥ 1、k ≥ 0：

```math
c_{\Delta,k}=C_{\Delta,k}
=\max\left(
\frac12,\;
\max_{1\le a\le\Delta-k-1}
\frac{k+1+a(\Delta-a-k)}{(\Delta-a+1)(a+1)}
\right).
```

内层 a 取整数，范围为空时仅保留 1/2。若性质满足“包含全部 k 退化图、成员均不含 Kₖ₊₂”，其结构支配极值也等于这个常数。**性质夹逼定理不额外要求遗传性或孤立点封闭性。** 主定理的连通图版本与最大度恰为 Δ 的版本同时成立，包括半数范围。

半数阈值为

```math
C_{\Delta,k}=\frac12
\quad\Longleftrightarrow\quad
\Delta\le2k+3.
```

非平凡范围 Δ ≥ 2k + 4 的最优参数：

```math
a_{\Delta,0}=\left\lceil\frac{\Delta-1}{2}\right\rceil,
\qquad
a_{\Delta,k}=\left\lceil
\frac{\sqrt{4(k+1)\Delta(\Delta-2k)+k^2}-2\Delta+k}{2k}
\right\rceil\quad(k\ge1).
```

工程证明该参数在允许区间内并达到候选最大值。半数范围单独取 1/2，不使用含 2k 分母的根式。

## 源码与关键定理

| 内容 | 源码 / 定理 |
| --- | --- |
| 实际退化定义与顶点顺序定义等价 | [`Degeneracy.lean`](DominationTransfer/Degeneracy.lean)：`degenerate_iff_order` |
| 一般性质的唯一分配、加权最优选择与独立补全 | [`Transfer.lean`](DominationTransfer/Transfer.lean)：`transfer_beta`，对应定理 3.1 |
| 任意 k 的有限全排列加权选择 | [`Selection.lean`](DominationTransfer/Selection.lean)：`weighted_degenerate` |
| 逐核心预算、全参数上界与半数阈值 | [`Bounds.lean`](DominationTransfer/Bounds.lean) |
| 叶冠下界、共同等号与真实上确界闭合 | [`Extremal.lean`](DominationTransfer/Extremal.lean)：`main_exact_constant`、`property_squeeze` |
| 贪心着色与 (k+1) 可着色推论 | [`Coloring.lean`](DominationTransfer/Coloring.lean) |
| k=0 分支、二次根式、取整与离散最优化 | [`Optimization.lean`](DominationTransfer/Optimization.lean)：`all_parameter_closed_form` |
| mathlib 的真实 `CliqueFree`，连通与恰最大度版本 | [`Main.lean`](DominationTransfer/Main.lean)：`shared_mathlib_constants`、`connected_constants`、`exact_degree_constants` |
| 孤立点加法等式与修正上界 | [`Isolates.lean`](DominationTransfer/Isolates.lean) |
| 与上一份森林工程逐图、逐参数一致 | [`Consistency.lean`](DominationTransfer/Consistency.lean)：`degenerate_one_iff_forest`、`gamma_forest_consistency` |
| 稀疏图选择输入到支配界的条件性转移 | [`Sparse.lean`](DominationTransfer/Sparse.lean)：对应 (29)、(30) |
| 论文数值表全部 20 项 | [`Values.lean`](DominationTransfer/Values.lean)，结论直接针对实际上确界 |

## 定义的忠实性与假设

`DegenerateOn G k D` 按“每个非空诱导顶点子集有度数至多 k 的顶点”定义。其与顺序证书的双向等价已证明；k=0 等价于独立集，k=1 等价于 mathlib 的真实诱导森林。

`gamma` 是已证明存在可行支配集的问题的真实最小基数，不为不可行性质任意指定一个有限值。`gammaP` 的可行性由“包含 k 退化图”的假设推导。`cDegenerate`、`cProperty` 是对非空、无孤立顶点、最大度受限的所有有限简单图所取的真实实数上确界。

一般性质以 `PropertyFamily K D` 表示原图 K 中选集 D 的性质；传统的同构封闭图性质可以直接取其诱导子图性质。夹逼证明甚至允许这样的环境相关谓词，只要两个包含关系对所有 K、D 成立。

一般转移定理明确使用 `ClosedUnderIsolated`，而夹逼定理仅使用两个包含关系。孤立点加法等式同时要求遗传性与孤立点封闭性；仅有夹逼条件时，工程通过退化构造证明修正上界，不偷用加法等式。

## 构建与审计

Lean 固定为 `leanprover/lean4:v4.35.0-rc3`，mathlib 固定提交为 `c55e6e786f49471c72fbddbec5415808896aec1e`。

解压下载包时，请保留两个工程的相邻关系：

```text
ForestBipartite/
DominationTransfer/
```

安装 elan 后，进入 `DominationTransfer` 目录运行：

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Data.Fintype.Perm Mathlib.Data.Finset.Sort Mathlib.Tactic Mathlib.Data.Real.CompleteField Mathlib.Data.Real.Sqrt
lake build
lake env lean Audit.lean
```

Windows 当前工作区可直接运行 `./build.ps1`。首次获取依赖需要网络；本地 `.lake`、编译器和下载缓存不在源码包内。

审计入口为 [`Audit.lean`](Audit.lean)，原始结果见 [`verification/axioms.txt`](verification/axioms.txt)。论文逐节对应和范围边界见 [`PAPER_MAP.md`](PAPER_MAP.md)。

## 覆盖范围

已完成主定理 1.1、转移定理 3.1、加权选择引理 4.1、叶冠精确下界、性质夹逼定理 6.1、着色推论 6.2、精确半数阈值、整数通项、孤立点修正及稀疏转移的一般预算接口。

尚未包含：固定 k 的 Big-O 渐近展开 (25)、(26)，`cor(C4,2)` 的逐图差异例子，以及 §9 中具体 q 退化划分与平面图四色输入的实例化。`Sparse.lean` 的加权选择假设仍明确列为输入，不应把接口误报为这些具体输入的证明。

基准 PDF 的 Git blob 为 `8f3951eb61cd322e49064a4aa31d41baeb93c034`，SHA-256 为 `48a4be4cefb4212bd86e46d4472b97c601846a4a404c9b87efd2c68129478f9d`；已核对与用户给出的 GitHub 文件完全一致。
