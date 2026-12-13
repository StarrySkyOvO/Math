# 指定生成树颜色变化问题的文献与首创性核查

2026 年 12 月 13 日 · [Colour changes in prescribed spanning trees](ColourChanges.pdf) · [查询明细](SearchQueries.csv) · [按 DOI 去重的题录](SearchResults.csv)

## 结论

**最值得进一步审查的贡献是一般树的主项和常数误差。** 在下述检索范围内，没有找到直接给出 $F(n)=n/12+O(1)$、相同一般树渐近主项，或证明等价极值定理的已发表论文或预印本。不能由此确认全球首创。新论证仍需独立数学审查，尤其是允许空余顶点的局部引理 3.2。

**有界度的对数级下界已有很近的先行工作。** 2009 年的树等周计数定理配合本稿的两组标号，可以推出这一增长阶。论文第 5.3 节写出了推导，因而不建议把定性下界单独作为首创声明。明确指定割大小、覆盖任意阶数和给出有限常数，仍然是值得单独核对的改进。

| 核对对象 | 结论与处理 |
| --- | --- |
| 变色点和 $\kappa_2$ 的定义、极值问题 | 直接来自 Allen 等的第 25 题。把问题来源放在引言定义处。 |
| 半径至多二的树给出 $F(n)\ge(n-9)/12$ | 在所查文献中未见同一参数下相同构造与界。构造简单，独立发现的可能性不能排除。 |
| 主项系数 $1/12$ 和一般树上界 | 未发现同一陈述。本文用留有 $s$ 个空位的嵌入引理给出常数误差的候选证明。未确定精确值或最优加法常数。 |
| 固定 $D\ge3$ 时的对数下界 | 用既有树等周计数定理加上本文的标号转换即可推出，详见下文。 |
| 对数上界 | 核心工具是最小度数、贪心树嵌入与切边计数。既有单色分块文献非常接近，但允许的块不一定能拼回指定树。 |
| 给定 $S=\lfloor M/3\rfloor$ 时的 $n\le(18k+22)4^k$ | 未找到同一有限不等式。二进制有符号表示、子树权重和边界估计均有先例。建议只强调配对计数、适用范围与显式常数。 |
| Lean 实现 | 独立的计算机核验工作。它能核验所表达的命题，不能据此判定命题是否首次发表。 |

## 比较时必须保持的量词

树 $T$ 先给定，完全图 $K_n$ 任意红蓝染边，寻找 $T$ 到全部 $n$ 个顶点的双射。一个顶点仅在接触两种颜色的树边时计一次。先对所有双射求最小值，再对染色与树形求最大值。改变树的选择权、宿主阶数、顶点是否全部覆盖，或把代价改成少数色边数，都会得到不同的问题。题名相似仅用于发现候选文献。

## 直接来源及已发表的近邻工作

| 来源 | 核对内容 | 与本稿的关系 |
| --- | --- | --- |
| [Allen 等，2026，预印本第 3、18 页](https://arxiv.org/pdf/2607.03243#page=18) | 定义 6、7 与 Problem 25，正文主结果讨论路径与圈。 | 明确提出最大化树的双色参数。此次检索只确认该文公开预印本，未确认期刊版本。 |
| [Gerencsér 与 Gyárfás，1967](https://users.renyi.hu/~gyarfas/Cikkek/01_GerencserGyarfas_OnRamseyTypeProblems.pdf) | 二色完全图有至多一次颜色变化的哈密顿路。 | 特定树形的先例，不给出任意树的最坏值。 |
| [Haxell 与 Kohayakawa，JCT B，1996](https://doi.org/10.1006/jctb.1996.0065) | 用单色树划分充分大的边染色完全图。 | 树的形状可选，且可以有多棵。 |
| [Chen、Schelp 与 Šoltés，Journal of Graph Theory，1997](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199701%2924%3A1%3C59%3A%3AAID-JGT7%3E3.0.CO%3B2-I) | 在充分大的图或补图中寻找带附加顶点条件的单色树拷贝。 | 宿主可以比树大。其结论不能直接用于同阶的极值问题。 |
| [Grinshpun 与 Sárközy，Discrete Mathematics，2016](https://doi.org/10.1016/j.disc.2015.07.005) 和 [Corsten 与 Mendonça，Combinatorica，2024 卷期](https://doi.org/10.1007/s00493-023-00072-1) | 在给定有界度图序列中选择若干单色图，覆盖全部顶点。[后者作者稿](https://arxiv.org/abs/2103.16535) 给出多色版本。 | 缺少预先给定的分块形状、接边方式和接边后代价约束。 |
| [Gishboliner、Krivelevich 与 Michaeli，JCT B，2022](https://doi.org/10.1016/j.jctb.2022.01.003) | 生成树的边颜色数量偏差与分离问题。 | 统计边数与统计同时接触两色的顶点不同。 |
| [Bharadwaj 与 Chandran，Discrete Mathematics，2009](https://doi.org/10.1016/j.disc.2008.01.021) | [作者稿引理 1、定理 1](https://arxiv.org/pdf/math/0701587#page=7) 给出子树权重恒等式和小边界集合的大小计数。 | 与第 5 节直接相关。本文在使用恒等式和计数定理处分别引用。 |
| [Hrubeš 与 Yehudayoff，ICALP 2016 会议论文](https://doi.org/10.4230/LIPIcs.ICALP.2016.89) | [定理 5、引理 7、断言 8 和引理 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.89/LIPIcs.ICALP.2016.89.pdf#page=5) 联系完全二叉树的边界、二进制连续段及有符号二进制表示。 | 解释了为什么交替二进制位会给出大边界。本文还需处理两个孩子同时改变只算一次，以及不等大的子树。 |
| [最小切换代价有向树，Theoretical Computer Science，2014](https://doi.org/10.1016/j.tcs.2014.03.023) | 沿有根路径计算边颜色切换的成本。 | 代价可以随转接次数增长，树也可随宿主优化。 |
| [Bonato 等，2024 年公开作者稿](https://arxiv.org/abs/2406.12989) | 完全树的外顶点边界峰值及其与路径宽度的关系。 | 一般的外顶点边界与开邻域同时遇到割两侧的顶点数不同。这里只按已读版本引用。 |

### 如何从 2009 年的结果得到定性的下界

把平衡二叉树 $B$ 的每条边细分一次，偶数阶再给根加一片叶。原顶点标号为 $x$，每个原顶点上方的细分顶点标号为 $y$，奇数阶根使用虚拟标号。若变色顶点至多 $k$，则 $x$ 的普通边界至多 $k$，$y$ 的普通边界至多 $2k$。两组中标号为 1 的顶点数之和与割大小相差至多 1，且只可能等于割大小或多 1。

设 $\eta$ 是 $B$ 中不同的根子树阶数，每层至多两个，故 $\eta=O(\log n)$。用 Bharadwaj 与 Chandran 的定理分别计数两组大小，再计入空集与虚拟根，至多有

$$
2\left(1+2\binom{2\eta+2k}{2k}\right)^2
$$

种割大小可以只付出至多 $k$ 次变化。第 5.3 节取 $k=\lfloor(\log n)/1000\rfloor$，给出例外大小数至多 $18n^{1/20}$ 的渐近推导。这里把原定理转用于两组标号是本稿的推论。原论文没有陈述这个变色点问题。该推导也不确定究竟哪个割大小困难，第 5.4 节为指定大小另给证明。

## 检索范围与可复核记录

1. 通过 [Crossref 公开题录接口](https://api.crossref.org/works?query.title=Colour%20changes%20in%20prescribed%20spanning%20trees&filter=type:journal-article&rows=20) 按 ISSN 查询 31 种期刊。每种运行两组题名关键词，每组最多 20 条，另做 7 组不限刊名的题名检索，每组最多 50 条。总计 69 次查询、1,504 行返回记录、按小写 DOI 去重后 1,385 条。记录在 [查询明细](SearchQueries.csv) 和 [结果表](SearchResults.csv) 中。每条查询含公开 URL，再次运行时排名与数量会随索引变动。
2. 题录按题名自动粗分。第 1 组包含颜色变化、混合顶点等表达，22 条。第 2 组包含树等周、偏差、单色分块等，38 条。第 3 组含树与 Ramsey 或染色等组合词，108 条。第 4 组为其他题名，1,217 条。前 3 组共 168 条做题名筛查。部分词在其他学科中很常见。组号只代表筛选条件，不是相关性评分。少数旧 DOI 含两个版本，按 DOI 去重后仍可能指向同一论文。
3. 另查公开的 arXiv、出版社站点、作者版本和学术搜索结果。检索词包括原文题名、2607.03243、Problem 25、colour/color changes、prescribed spanning trees、mixed vertices、monochromatic partitions、spanning-tree discrepancy、changeover cost、binary tree isoperimetric profile、signed binary length 和 n/12。对最接近的等周论文核对了定理正文，对部分出版物只核对到摘要或作者稿。
4. 31 种期刊涵盖 Annals of Mathematics、JAMS、Inventiones Mathematicae、Acta Mathematica、JEMS、Duke、Mathematische Annalen、Advances in Mathematics、Forum of Mathematics Pi、IMRN、Israel Journal of Mathematics、AMS 的 Proceedings 与 Transactions、LMS 的 Bulletin 与 Journal，以及 Combinatorica、JCT A/B、Journal of Graph Theory、CPC、Random Structures & Algorithms、Discrete Mathematics、European Journal of Combinatorics、Electronic Journal of Combinatorics、SIAM Journal on Discrete Mathematics。综合期刊覆盖 Nature、Nature Communications、Scientific Reports、Science、Science Advances 与 PNAS。各刊以查询表内的 ISSN 为准。
5. 检索按返回排名截取，未逐篇阅读 1,385 篇全文。题录中有 3 条年份标作 2027 的记录，仅保留作原始命中，未用作已发表的先行证据。若有出版物在线发表和卷期年份不同，采用可核对的卷期年份。部分全文或引文库受访问限制，未完成 MathSciNet、zbMATH、Scopus 或 Web of Science 的全库引文追踪。题名措辞、非英语成果、刚上线尚未收录的论文或独立手稿仍可能造成遗漏。

**建议表述**　截至本次检索，在上述范围内尚未发现同一一般树定理的公开先行结果。核心贡献应以明确的数学命题表述，避免声称已确认世界首次或已获学界认可。
