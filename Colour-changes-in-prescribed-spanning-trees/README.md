# 指定生成树中的颜色变化

[论文 PDF](ColourChanges.pdf) · [LaTeX 源码](ColourChanges.tex) · [文献与首创性核查](PriorityReview.md) · [扩展文献检索](extended/ExtendedReview.html) · [Lean 核验记录](verification.txt)

2026 年 12 月 13 日。本稿研究 [Allen 等第 25 题](https://arxiv.org/pdf/2607.03243#page=18)，版式参考 [openai/math 的预印本](https://github.com/openai/math/tree/main/preprints)。作者为 Jonas Chen, ChatGPT。这是一篇 AI 生成、未经同行评审的研究稿。没有对外提交，也未确认全球首创性。

## 结果与阅读路径

在任意红蓝边染色的完全图上，放置一棵给定的同阶树。一个顶点若同时与两种颜色的树边相接，就记一次变化。对所有顶点排列先求最小值，再对树形和染色求最大值，记为 $F(n)$。仅考虑最大度数至多 $D$ 的树时记为 $F_D(n)$。

- **一般树。** 第 2 节给出 $(n-9)/12$ 下界。第 3、4 节给出 $F(n)=n/12+O(1)$ 的候选证明。明确的加法常数 $48(C_{23}+2)=253920096$ 很宽，其中 $C_K=10000K^2$。该值仅用于证明误差与 $n$ 无关。小规模可直接取与 $\max(n-2,0)$ 两个上界中的较小者。
- **固定最大度数。** 对 $D\ge3$，第 3 节与第 5 节给出 $F_D(n)=\Theta_D(\log n)$。第 5.3 节单独说明如何从既有等周定理推出定性的下界，第 5.4 节则证明一个给定割大小的显式估计。相关先行工作、检索限制和 [69 条查询](SearchQueries.csv) 的 [去重题录](SearchResults.csv) 见 [核查报告](PriorityReview.md)。
- **验证范围。** 第 6 节区分已形式化的结论、依赖输入条件的计数和独立的有限实验。一般树上界的图嵌入部分仍由正文证明。

## 一般树的证明为何能给出常数误差

1. 第 3 节先给出整体归纳。剩余树阶为 $t$，选一个最深的顶点，使其后代子树大于 $t/4$。若有孩子子树至少含 24 个顶点，就将其单色嵌入，切边的两个端点由这批顶点的 $1/12$ 份额支付。
2. 否则取该顶点的全部后代，得到含 $m>t/4$ 个顶点的块，所有分支至多 23 阶。引理 3.2 把这一块放入 $m+s$ 个宿主顶点，花费至多 $(m-s)_+/12+C_{23}$。当 $m,s$ 都大时，节省的 $\min(m,s)/12$ 足够支付局部误差和接边费用。另一部分可以递归使用任意一组剩余顶点。
3. 第 4 节证明局部引理。先选中心、找匹配，再平均分配剩余标签。优先用不增加变色点的集合，尽量把未用的 $s$ 个顶点留在会产生代价的两个集合中。

**复核重点。** 建议从引理 4.1 的候选点筛选、引理 4.2 的随机单射期望和第 4.3 节步骤 4 的剩余顶点计数开始。它们决定能否把实际图嵌入转成 Lean 核验的数值前提。当前未将这些图论步骤全部形式化。

## Lean 代码与对应命题

Lean 以单点起步，每次连接两棵树的根并保留左根。按分支递归组装可表示任意非空有限树。`Spans` 要求标签为从 0 至 $n-1$ 的排列，`score` 在每个顶点只计一次。`DegreeOK` 额外计入非根的父边。未引入其他图论库，也未形式化本表示与其他库之间的等价性。

| 文件 | 核验内容 | 行数 |
| --- | --- | ---: |
| [TreeBounds](lean/TreeBounds.lean) | `linear_order` 给出一般树的线性下界与初等上界 | 233 |
| [Greedy](lean/Greedy.lean) | 最小度数、单色嵌入、切分与接边 | 279 |
| [Digits](lean/Digits.lean) | 有符号二次幂近似及奇偶阶二叉树计数 | 484 |
| [Bridge](lean/Bridge.lean) | `binary_witness` 构造二叉树和割并覆盖所有排列 | 277 |
| [LogBounds](lean/LogBounds.lean) | `bounded_degree` 验证固定度数的对数增长阶 | 179 |
| [Expansion](lean/Expansion.lean) | `choose_adaptive` 在候选点损失条件下验证删点论证，另含允许亏损的 Hall 定理 | 349 |
| [BranchCost](lean/BranchCost.lean) | `Pool` 列出容量和停止条件，`residual_cost` 和 `single_centre` 检查式 (4.7) 及局部计数 | 111 |
| [Assembly](lean/Assembly.lean) | `Steps` 记录归纳中的数量与代价，`total_bound` 证明所有合格记录都满足全局常数上界 | 48 |
| **总计** | **8 个 Lean 文件** | **1960** |

行数包含空行与注释。

- `TreeBounds.lean` 定义通用的子节点计数与上界条件。`Bridge.lean` 和 `Greedy.lean` 共用这两个定义，二叉树就是子节点上限取 2 的情形。
- `Expansion.lean` 直接从已用的见证集计算剩余候选点。中心选择和 Hall 论证共用一个邻域并集计数引理。
- `BranchCost.lean` 先推出见证集个数小于 6，再按整数情形验证矛盾。`Assembly.lean` 用 `omega` 从原假设直接核对归纳步。

记 $L=\lfloor\log_2 n\rfloor$。对于 $D\ge3,n\ge1$，`LogBounds.bounded_degree` 给出 $F_D(n)\le8+16D(L+1)$，且任意满足通用保证的 $k$ 都满足 $n\le(18k+22)4^k$ 与 $L<3k+5$。形式化采用二进制分段，正文的实对数上界常数更紧。

`Assembly.total_bound` 的前提是一个有效的 `Steps` 记录。**它没有证明每个输入都能产生该记录。** 因而不能把整套代码通过编译等同于一般树的常数误差上界已完成端到端的形式化。在 Lean 4.19.0 下检查的 41 项声明中，15 项的公理报告列出 `Classical.choice`。

## 复现检查

解压后在压缩包根目录运行。8 个 Lean 源文件均位于 [lean 文件夹](lean/)，核验脚本会自动定位该目录。需要 Python 3.10 或更高版本与 Lean 4.19.0，均只用标准库，无须 mathlib。`lean/lean-toolchain` 指定了 Lean 版本。若使用 elan，首次运行可能需要下载该工具链。工具链安装好后可离线核验。

~~~sh
python verify.py
~~~

如果 Lean 未加入 PATH，可直接指向编译器。以下是 Windows 路径示例。

~~~powershell
python verify.py --lean "C:\lean-4.19.0-windows\bin\lean.exe"
~~~

脚本在空的临时目录中依次生成 8 个模块的编译文件，检查 41 条 `#print axioms` 输出，并运行独立的有限计算。随附的 [verification.txt](verification.txt) 记录了本次运行的版本、源码 SHA-256、每条公理报告和表格。允许的标准公理为 `propext`、`Classical.choice` 和 `Quot.sound`。脚本还检查源码中是否出现 `sorry`、`admit`、`axiom`、`unsafe` 或 `native_decide`。

如只需复算第 6.2 节的表格，运行下列命令。

~~~sh
python check_cuts.py
~~~

该程序对两类指定树，在 $1\le n\le15$ 时将所有割大小的动态规划结果与逐一枚举对比，在 $1\le n\le128$ 时检查指定割的两个下界，并输出若干阶数直至 1023 的结果。表中的最大值只遍历该树的割染色，不能视作遍历全部树与全部染色所得的 $F(n)$。

## 重建 PDF

在本目录运行下列命令即可从单个 TeX 文件生成论文。插图使用 LaTeX 原生命令绘制。

~~~sh
tectonic --untrusted ColourChanges.tex
~~~

本次使用 Tectonic 0.17.0。首次编译可能需要下载 TeX 资源。
