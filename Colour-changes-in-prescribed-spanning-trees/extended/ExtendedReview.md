# 指定生成树颜色变化问题的扩展检索

**检索日期　2026 年 12 月 13 日**　｜　对应《Colour changes in prescribed spanning trees》　｜　独立补充报告

## 结论与优先级

在本次可读取的公开文献中，**未检出直接给出一般树极值 $F(n)=n/12+O(1)$ 或同一主项的先行结果**。现有证据不足以认定首创。中国知网的 KNS 主库检索触发安全验证，Scopus 未返回文献检索列表，部分中文学位论文只能核对到题名。这个结论严格限于下述来源，也不构成对论文证明正确性的审定。

建议重点核查论文的两项贡献。一是半径至多二的显式树给出 $F(n)\ge(n-9)/12$，二是第 3、4 节的局部嵌入与全局常数误差推导。涉及有界度对数下界时应同时交代已知等周计数定理和本文的标号转换。第 5.4 节指定割大小与明确常数的估计可以单独比较。

### 比较的数学标准

在任意红蓝边染色 $c$ 的完全图 $K_n$ 上，预先给定同阶树 $T$，在全部顶点双射 $\phi$ 中，最小化同时接触红、蓝两种树边的顶点数，再对 $c,T$ 取最大值。一个顶点只计一次。原问题见 [Allen 等第 18 页 Problem 25](https://arxiv.org/pdf/2607.03243#page=18)。

- **树形不能自由选择。** 任意双色完全图总有某种单色生成树。若红图不连通，所有跨红分量的边都为蓝，蓝图连通。这个事实不保证找到预先指定的树形。
- **边数不能替代变色点数。** 在 5 个顶点的路上，沿路用红红蓝蓝或红蓝红蓝着色，都有两红两蓝，变色点却分别有 1 个和 3 个。两种染色都可延拓到 $K_5$。这说明边数信息本身不足以确定目标值。
- **宿主条件必须一致。** 对红蓝互补的两个图，每个顶点的两色度数之和为 $n-1$。若嵌入定理要求每个颜色图的最小度都严格超过 $n/2$，则无法直接应用到本题。

## 本次实际覆盖

| 平台或入口 | 实际得到的结果 | 解释与限制 |
|---|---|---|
| Elsevier / ScienceDirect | 对 ScienceDirect 做了 10 组定向网页检索，另查具体论文。按 [Crossref 出版者 78](https://api.crossref.org/members/78) 限定 Elsevier BV 做 16 组题名查询，得到 800 行、610 个不同 DOI，覆盖 59 个不同期刊名。其中 444 个 DOI 未见于首轮检索题录。 | 公开索引中可读取部分 ScienceDirect 摘要和文章预览。直接读取站内检索页返回 HTTP 403。出版者限定结果来自 Crossref，不能视为 ScienceDirect 全文检索。 |
| 中国知网 CNKI | 24 组网页检索的站点范围包含知网域名，另有三组 site 限定检索。读取知网期刊平台的实际文章页与摘要，见下表。 | [KNS 主库](https://kns.cnki.net/) 进入安全验证，未获得可导出的全库结果。未核遍中国硕博论文、会议和早期非数字化成果。 |
| 中文题名补充 | 在 Crossref 另以 8 组中文关键词查询，不限制出版者，返回 400 行、287 个 DOI。 | 这些记录单列为 ZH，不能计作知网命中。中文分词噪声大，返回了不少无关文献。 |
| 万方、维普、中文高校及期刊网站 | 对万方、维普做站点限定检索。补查中国高校学位公告、学位论文系统、南开大学作者稿、高教社期刊平台和 SciOpen。 | [万方](https://s.wanfangdata.com.cn/paper?q=边着色完全图) 返回检索页面框架，[维普](https://www.cqvip.com/) 可查到部分期刊页面。未获得两站完整站内结果。 |
| zbMATH Open | 15 组题名检索中，7 组正常返回共 32 条记录，8 组 HTTP 404。 | 404 单独记为未取得结果，不能作零命中处理。已查到 [原题题录](https://api.zbmath.org/v1/document/903094564)。 |
| OpenAIRE | 15 组题名检索共 98 条返回记录。 | 同一论文可能有多条题录或多个版本标识。 |
| OpenAlex | 18 组题名及摘要条件检索返回 20 行。另以原题和三项相关研究为种子，得到 43 行施引记录。 | 引文记录跨种子重复，按小写题名简单合并有 40 个题名。索引显示的引用计数有时大于实际返回的可见记录数。 |
| DataCite / Zenodo | [原题 DOI 的引文关系](https://api.datacite.org/dois/10.48550/arxiv.2607.03243?include=citations) 返回 10 个 DOI，逐项解析版本关系。 | 对应同一篇预印本的合集及 9 条版本记录，详见下节。 |
| Scopus、Semantic Scholar、DBLP | Scopus 公开页面仅给出 Preview，检索接口返回 HTTP 401。Semantic Scholar 接口限速，DBLP 接口要求浏览器验证。 | 只使用可访问的公开页面作补充。未取得上述数据库的完整结果集。 |

本次两组 Crossref 结果合计 897 个不同 DOI，和首轮检索的 1,385 个 DOI 重合 166 个，新增 **731 个**，并集为 **2,116 个 DOI**。这是题录规模。其他平台返回行数未直接累加。用题名规则筛出 104 个候选 DOI，其中新增 56 个。筛选会同时产生误报和遗漏，未逐篇核验全部全文。首轮检索标出的未来卷期记录仍在历史基数中，未据此认定其为先行发表。

## 原问题的引文追踪

[OpenAlex 原题记录](https://openalex.org/W7167591460) 的 [施引查询](https://api.openalex.org/works?filter=cites:W7167591460&per_page=100&select=id,title,doi,publication_year) 只返回一个题名。DataCite 的 10 条关系中，合集 DOI 为 [10.5281/zenodo.23548858](https://doi.org/10.5281/zenodo.23548858)，其他 9 条都以 IsVersionOf 指向该合集。两种索引在按版本归并后指向同一成果。

[Peter Graham 的预印本](https://api.datacite.org/dois/10.5281/zenodo.23548858) 讨论三色完全图中保证存在单色 10 顶点路所需的宿主阶数。该问题允许宿主比目标路更大，要求整条路单色。它的主结论不回答这里的双色同阶树极值问题。未被数据库识别的引文、未引用原题的平行研究和使用其他术语的先行论文仍可能存在。

## 重点候选与差异

### 直接涉及指定树或近似目标

| 论文与可见证据 | 最接近之处 | 关键差异 |
|---|---|---|
| [Hollom、Lichev、Mond、Portier，Discrepancies of spanning trees in dense graphs](https://arxiv.org/abs/2410.17034)，作者稿摘要 | 固定 $T$、同阶完全图与边染色，量词非常接近。 | 研究指定颜色边数相对随机嵌入期望的偏差。上述 5 顶点路例子说明为何还需要局部顶点信息。 |
| [Deng，Prescribed Color Patterns in Tight Hamilton Cycles and Spanning Trees](https://arxiv.org/pdf/2611.07421#page=3)，2026 年预印本，核对定理 1.3 | 给定同阶树，允许逐边预设图层。 | 图层集合的最小度假设无法由红蓝互补分解满足，且有最大度限制。 |
| [Li、Lu、Su、Zhang，Discrete Mathematics 349 (2026), 115131](https://www.sciencedirect.com/science/article/pii/S0012365X2600155X)，ScienceDirect 公开摘要与引言片段 | 给定树、细分与生成嵌入同时出现。 | 宿主禁止单色三角形，要求相邻边异色。此处只优化发生变色的顶点数，宿主允许任意双色染色。 |
| [Furuya 与 Tsuchiya，Journal of Combinatorics 9 (2018)](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2018/0009/0004/JOC-2018-0009-0004-a006.pdf#page=1)，原文 | 任意双色完全图，保证存在无度数 2 顶点的大型单色树。 | 自由选择树形，结论可只覆盖 $n-1$ 个顶点。 |
| [Barát、Gyárfás、Tóth，Journal of Graph Theory](https://doi.org/10.1002/jgt.23058)，[作者稿](https://www.renyi.hu/~gyarfas/Cikkek/205_jgt3.pdf#page=1) | 二色完全图与单色生成树。 | 对有序图的边对位置作限制，树形可选。 |

### Elsevier 的其他邻近问题

| 已发表来源 | 已核对的差异 |
|---|---|
| [Erdős、Gyárfás、Pyber，JCT B 51 (1991)](https://www.sciencedirect.com/science/article/pii/0095895691900077)，摘要 | 若干互不相交的单色部分覆盖顶点。缺少把所有部分重接成指定树所需的约束。 |
| [Reload cost problems: minimum diameter spanning tree，Discrete Applied Mathematics 113 (2001)](https://www.sciencedirect.com/science/article/pii/S0166218X00003929)，摘要 | 沿路径计算换色费用并优化直径。不同路径可能多次经过同一顶点。 |
| [On the 1-switch conjecture，Discrete Mathematics 340 (2017)](https://www.sciencedirect.com/science/article/pii/S0012365X16303636)，摘要 | 同样限制换色次数，宿主是超立方体，目标是连接对踵点的路。另见 [Hollom 2026 年预印本](https://arxiv.org/abs/2605.20184)。 |
| [Fujita 等，Discrete Mathematics 349 (2026), 114921](https://www.sciencedirect.com/science/article/pii/S0012365X25005291)，摘要 | 在满足额外着色限制的二部图中找彩虹或正常着色生成树。 |
| [The parameterized complexity of the properly colored spanning tree problem，Discrete Applied Mathematics 392 (2026)](https://www.sciencedirect.com/science/article/pii/S0166218X26003094)，摘要 | 决定给定图中是否存在相邻边异色的某棵生成树，研究计算复杂性。 |

### 中文平台与学位论文

| 题名与核对层级 | 对首创性判断的意义 |
|---|---|
| [刘大瑾、白路锋《关于圈对完全图的多色 Ramsey 数》](https://zzdz.cbpt.cnki.net/portal/journal/portal/client/paper/ZZDZ_bd6dd7f6-76f5-4c0a-903b-5f6165a549c7)，郑州大学学报，2014，知网期刊页摘要 | 多个偶圈与完全图的 Ramsey 数上界。按宿主阶数保证单色图。 |
| [《关于 Ramsey 数及 Schur 数的上界》](https://zzdz.cbpt.cnki.net/portal/journal/portal/client/paper/ed73e199152d2db89d3baad0efaa790f)，知网期刊页摘要 | 研究多色完全图中的同色三角形等经典 Ramsey 数问题。 |
| [Cheng、Wu《边着色完全图中的单色圈和单色树》](https://www.sciopen.com/article/10.13568/j.cnki.651094.651316.2021.12.08.0001)，新疆大学学报，2022，英文摘要与[中文卷期目录](https://cjournal.hep.com.cn/2096-7675/CN/2022/39/01) | 研究三色完全图中所能保证的最大单色树阶数。允许看到染色后再选树形，本题则预先固定树形。此文核对渠道是 SciOpen 及期刊目录。 |
| [张涛等《完全图在圈和路分解下的彩虹生成树》](https://cjournal.hep.com.cn/1004-602X/CN/1329023156833554692)，延安大学学报，2026，正文定理 | 由特定圈或路分解给出着色，讨论彩虹生成树的存在、计数与边不交性。 |
| [王光辉、周珊《完全图中的正常染色的路和圈》](https://www.ort.shu.edu.cn/CN/abstract/abstract98.shtml)，运筹学学报，2011，摘要 | 要求路或圈相邻边颜色不同。与尽量减少变色顶点方向不同。 |
| [廖軒裕《有色約束生成樹問題：難解的情況》](https://etd.lib.nycu.edu.tw/cgi-bin/gs32/hugsweb.cgi?o=dnthucdr&s=id%3D%22G021100625810%22.&searchmode=basic)，2023 年硕士论文，中英文摘要 | 对每个顶点某颜色的关联边数或出边数设上限。没有直接按两色兼有的顶点数计费。 |
| [杨悦《边着色图的划分及子图存在性研究》](https://math.nwpu.edu.cn/info/1131/43597.htm)，西北工业大学，2026 年 3 月，答辩公告 | **仅核实题名。** 暂未取得论文摘要或全文，不能据此排除重叠。 |
| [Jin、Kano、Li、Wei，南开大学馆藏作者稿](https://cfc.nankai.edu.cn/_upload/article/files/c6/e1/a2c52bf04b1896f59003b5993582/ee5de583-108e-4620-8d07-66f1346895c4.pdf#page=12)，定理 4.3 | 处理二色完全多部图的单色树划分。划分中的树形可选择，所优化的是划分树数。 |

### 二叉树下界及技术来源

本文已引用 [Bharadwaj 与 Chandran 2009 年的等周计数定理](https://doi.org/10.1016/j.disc.2008.01.021) 和 [Hrubeš 与 Yehudayoff 2016 年的边界估计](https://doi.org/10.4230/LIPIcs.ICALP.2016.89)。补查后还有以下线索。

- [Vrt’o，Discrete Mathematics 310 (2010)](https://www.sciencedirect.com/science/article/pii/S0012365X09006141) 改进完全树的边与顶点等周峰值界。等周峰值涉及选择一个困难的集合大小，不能直接指定本文所用割大小。
- [Chandran、Das、Ruskey，2012 年作者稿](https://arxiv.org/abs/1210.0405) 把特定无限二叉树的边等周问题化为用带符号的 $2^d-1$ 表示整数的最少项数。这个先例值得在第 5.4 节讨论。本文还需处理有限非完美树，以及两个子节点变化时其父点只付一次的计数。
- [Bonato 等的公开稿](https://arxiv.org/abs/2406.12989) 研究完全树的外顶点边界。[作者主页](https://www.math.ryerson.ca/~abonato/publications.html) 将其列为 Journal of Graph Theory 已接收。本次未用卷期出版信息作推断。
- [He 的 2026 年 12 月 Zenodo 记录](https://api.datacite.org/dois/10.5281/zenodo.25066595) 摘要给出按指定集合大小计算完全树最小外顶点边界的算法。本文中顶点是否变色取决于其邻居是否分居两侧，与该顶点自身属于哪一侧无关。这两个参数不能直接替换。

## 数据与复查

[Crossref 查询清单](CrossrefQueries.csv) 和 [去重题录](CrossrefRecords.csv) 保留出版者、期刊、标识符和查询号。EL 指 Elsevier 出版者限定，ZH 指中文关键词。In initial search 栏为 Y 的 DOI 已在首轮检索题录中出现。每次最多取前 50 条，限定题录出版日期截至 2026 年 12 月 13 日。Group 1 优先匹配颜色转换、混色顶点、边染色树与树的等周等术语，Group 2 扩展到树的 Ramsey 数、偏差、单色分块及中文相关词，Group 3 为其余命中。分组只用于初筛。

[其他平台查询](PlatformQueries.csv) 与 [平台返回行](PlatformRecords.csv) 通过查询号关联。198 行含 OpenAIRE 98 行、zbMATH 32 行、OpenAlex 题名摘要检索 20 行、4 条种子和 43 条施引记录、DataCite 原题 1 条。各平台可能把同一成果写作不同题名或附上多个 DOI，故保留来源，不与 Crossref 的 2,116 个 DOI 相加。[版本关系](CitationVersions.csv) 单列 DataCite 的 10 条引用对应关系。[网页检索记录](WebQueries.csv) 保留 79 组关键词和站点范围，网页入口可用性与学术数据库站内命中数分别处理。

**尚待核实**　优先查阅杨悦硕士论文的全文、补查知网 KNS 中的硕博及会议文献，并在具备访问权限的 Scopus 文献库核对原题的引用。这些空白限制了首创性结论。
