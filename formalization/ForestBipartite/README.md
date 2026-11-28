# 森林支配与二部支配的精确极值常数 · Lean 4

本工程完成论文**主定理 1.1 的完整证明链**，覆盖所有最大度参数的共同精确常数、大参数的根式取整通项，以及 Δ ≥ 4 时连通图和最大度恰为 Δ 的版本。它直接证明有限简单图上的命题，不把核心存在性、加权森林引理或等号图结论作为假设。

论文：[《诱导森林支配与二部支配的最大度极值常数及其精确通项》](https://github.com/shouanrenhechun/Graph/blob/main/output/pdf/forest_bipartite_domination_theorem.pdf)，2026-10-09，7 页。

## 已证明的主结论

对 Δ ≥ 4：

```math
c_\Delta^{\mathrm{acyclic}}=c_\Delta^{\mathrm{bip}}
=\max_{1\le a\le\Delta-2}
\frac{2+a(\Delta-a-1)}{(\Delta-a+1)(a+1)}.
```

最优整数参数和共同精确值：

```math
a_\Delta=
\left\lceil\frac{\sqrt{8\Delta(\Delta-2)+1}-2\Delta+1}{2}\right\rceil,
\qquad
c_\Delta^{\mathrm{acyclic}}=c_\Delta^{\mathrm{bip}}
=\frac{2+a_\Delta(\Delta-a_\Delta-1)}
{(\Delta-a_\Delta+1)(a_\Delta+1)}.
```

Δ = 1、2、3 时，两种常数均为 1/2。工程另外给出了 Δ = 6 时的 8/15，以及候选最大值在 Δ = 12 时为 2/3 的直接核验证明。

主要入口位于 [`ForestBipartite/Main.lean`](ForestBipartite/Main.lean)：

| Lean 定理 | 内容 |
| --- | --- |
| `theorem_1_1_max` | 两种实际上确界等于论文中的有限最大值 |
| `theorem_1_1_closed_form` | 根式取整参数属于允许区间，并同时给出两种精确常数 |
| `small_exact_constant` | 1 ≤ Δ ≤ 3 时均为 1/2 |
| `connected_constants` | Δ ≥ 4 时限制为连通图，上确界不变 |
| `exact_degree_constants` | Δ ≥ 4 时要求最大度恰为 Δ，上确界不变 |
| `gamma_six` | 两种最大度六的极值常数均为 8/15 |

## 定义与证明范围

- `ForestOn G D` **就是** mathlib 中真实诱导图 `(G.induce (D : Set V)).IsAcyclic`。
- `BipartiteOn G D` 是同一诱导图的 `Colorable 2`。
- `gammaForest`、`gammaBip` 由实际可行支配集的最小基数定义；可行集的存在性已经证明。
- `cForest`、`cBip` 是对全部非空、无孤立顶点、最大度受限的有限简单图所取的实数上确界。
- 随机排列论证使用有限全体排列的精确计数。上界不依赖有限图枚举。
- 核心存在性采用与论文等价的证明：在最小普通支配集中最大化内部边数，得到每个核心顶点的外部私有邻点，再作唯一分配。
- 根式正根为正，所以源码中的自然数上取整 `Nat.ceil` 与论文中的整数上取整一致。

**范围说明：** 本工程覆盖主定理及其上面列出的版本。§7.1 的孤立顶点修正、§7.2 的渐近展开、§7.3 的逐图严格不等例子，以及附录 A 的规范最优集辅助结构，尚未包含在本工程中。不要把本工程描述为七页论文所有附带命题均已形式化。详细对应见 [`PAPER_MAP.md`](PAPER_MAP.md)。

## 版本与构建

- Lean：`leanprover/lean4:v4.35.0-rc3`
- mathlib：`v4.35.0-rc3`，固定提交 `c55e6e786f49471c72fbddbec5415808896aec1e`
- 全部依赖版本见 `lake-manifest.json`。

安装 elan 后，在工程根目录运行：

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Data.Fintype.Perm Mathlib.Data.Finset.Sort Mathlib.Tactic Mathlib.Data.Real.CompleteField Mathlib.Data.Real.Sqrt
lake build
lake env lean Audit.lean
```

Windows 当前工作区也可以运行：

```powershell
.\build.ps1
```

该脚本优先使用工作区中已安装的固定版本编译器；在其他机器上使用正常安装的 `lake`。

## 已完成的验证

2026-11-29 已实际运行 `lake build` 和 `lake env lean Audit.lean`。不是仅作语法转写，也不是未编译草稿。

最终定理的依赖公理均为 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`；无占位证明、无自定义公理、无 `native_decide`。原始审计输出见 [`verification/axioms.txt`](verification/axioms.txt)。

所核对 PDF 的 Git blob 为 `e1713b15367c719b33404e0eecdb83acda7d11bd`，SHA-256 为 `36f78aba1d83ad23b26626227311d88730fdd4a5d3517a869fddb94af4c9cb87`，已核对与上述 GitHub 文件一致。

源码、固定版本信息与验证记录可以独立打包。`.lake`、下载缓存和编译器不应放进研究源码仓库。
