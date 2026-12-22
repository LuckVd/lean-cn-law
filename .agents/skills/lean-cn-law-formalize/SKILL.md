---
name: lean-cn-law-formalize
description: "Lean 4 法条形式化建模与旧模型迁移、漏洞反例证明、语义架构门禁、NormVerify 对照、脚本与回归测试开发。Use when implementing Lean models, counterexamples, calibration, scripts, CI tooling, or regression tests in lean-cn-law."
---

# 按路线图自主推进一个专题

## 一、先找能验收的增量

执行[入口的查重步骤](../lean-cn-law-start/SKILL.md)。已有选题就深入该题。没有指定时，自行比较至少两个可行方向，按**能解决的实际问题、可惠及的同类任务、证据能否复验、与现有工作的重叠**选一项。简述选择、受影响范围和验收例，随即动手。用户时间有限，先做最小的完整验证，再把方法推广到同一专题。

- 从[路线图](../../../docs/ROADMAP.md)未完成项出发。结合看板与原帖回复定位一批尚未解决的例外、同类反例或共用工具的缺口。看板只有复核总入口时也能从实际争议反推工程任务。
- **全国法律专题合批**：运行 `python scripts/semantic_coverage.py --uncovered`，可追加 `--department Economic` 等部门过滤。先核实是否有未登记成果。按完整法律问题组织批次，优先可复核的空缺、例外和跨法衔接，兼顾已有模型的修正。同一法律只计一次，禁止为增加部数拆单，也严禁以仅照搬单句固定罚款的浅层占位模型充数（见 [`docs/decisions.md`](../../../docs/decisions.md) 实质建模准入红线）。
- **有证明的候选**先读原定理，改变一个争议前提，检验正例、边界和反例。**只有法学问题的候选**先查依据，可计算的部分建模，保留尚须人判断的分歧。查多个来源合并的旧 ID、[复核意见](../../../reports/national_300_semantic_audit/review-ledger.md)、关联 PR 和现有模块，避免重证。
- **收到法学纠偏**先复现旧反例，固定能区分两种前提的最小场景和应保持不变的正例。若错误来自共同的抽取规则或生成器，追到上游修复，重跑同类题；改完现有 Lean 定义或定理前后分别运行 `python scripts/review_impact.py snapshot --lean -o before.json` 与 `snapshot --lean -o after.json`，再执行 `diff before.json after.json` 计算受影响复核题，并通过 `review_queue.py` / `review_diff.py` 生成增量复核包回传[复核者](../lean-cn-law-legal-review/SKILL.md)。跨法推广要先核对各自的法定作用域。
- **工程任务**直接走实现与核验。先复现失败，找出同类输入，修改共用脚本并补正反例测试。给出修复前后同输入的结果、覆盖范围和剩余异常。**只读会话**也要用手头数据做一次实际核对，直接逐项核对并交付带证据的差异和检验用例。若材料包含看板，数出可见样本和各状态，列明每个编号的处理依据。
- 沿用现有模块、生成器和专题映射。切分、调度和受影响模块由仓库工具处理；普通条文 PR 不手选 CI 分片或重建顺序。按章或专题合批，独立缺陷与定向修复可单独提交。跨越多个独立子系统时先交付可复用且能独立核验的部分，说明下一批怎样接续。
- 有认领授权和权限时按[开发指南](../../../docs/developer-guide.md)查重、复用并回读 Project #1 卡片。发布前再查一遍变化，避免抢占他人任务。无写权限时本地完成并附可粘贴的交接说明。

### 作者入口：把条文内容写在树上

最短路径：[运行最小夹具](syntax-worked-examples.md)，选同结构实条，写树后跑层级标注、Lean 专项和 `author_preflight.py`。以下是写作检查项，可以交叉进行，不是固定顺序。链接的完整夹具可运行，树片段需放回夹具，分析时不要把结构候选与法律解释混在一起。

1. **先看最小例子，再独立写。** 先按[冷工作区命令](syntax-worked-examples.md)跑最小夹具；简单实条可看[宪法第三十五条](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/035-PoliticalFreedoms.lean)，再按需读宪法第一条的 [`stateNature` 树与术语、`fundamentalSystem` 竞争解释、`partyLeadership` 的 2018 年新增句](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean)；用声明名查找。用自己的话说明主干、修饰、证据和沿用范围，不照搬旧模型。
2. **先逐版验句法，再验模型。** 先查[宏关键字及可推导范围](article-audit.md#自定义语法逐项核查)，再按[逐条复核示例](article-audit.md)核句界、主从句、并列连接与共享范围、否定、例外、数量和指代。宪法第 1 至 48 条顺序复核时从第 1 条起逐条记录，缺项标待核，不能跳条或以局部通过放行。
   - **列全有原文依据、结构实质不同的句法候选。** 逐一试挂主从句、修饰语、条件、否定和量词，核对真正的并列及共享成分。记下原文片段、各自挂接和依据；不以相邻或标点为并列的充分证据，不穷举无依据的组合。
   - **比较并暂定最有依据的结构。** 用语序、虚词、标点和同版上下文说明它为何优于其他读法、其他读法为何保留或排除。证据不足以分高下就标待核，不硬选默认。区分句法候选、同一句法下的法律解释和历史版次差异。
     - **拿不准时查原始句法指南。** 分不清状语与从句、修饰挂接或并列边界时，先查[《宾州汉语树库标注指南》](https://www.cs.brandeis.edu/~clp/ctb/parseguide.3rd.ch.pdf)的动词短语附加语（§ IV.3）、并列（§ VII）、从句（§ VIII）或标点（§ IX）；若需核对并列成分共享哪些修饰语，再查 [Universal Dependencies 的共享依存](https://universaldependencies.org/u/overview/enhanced-syntax.html#conjoined-verbs-and-verb-phrases)。用最相近的例子回查法条原文，把参考章节和取舍记在分析笔记，不抄进作者树。两个状语修饰同一谓语组，不另造共同成分；介词作中心语的状语可用 `ADP .adjunction`。明确逐项适用才在原状语节点标 `adjunctDistribution := .distributive`；由内核连至各谓语，不逐项手写，也不据此推定授权。指南只辅助句法判断，不替法条决定默认读法、法律含义或效力。仍有歧义就保留候选。
   - **先查前文和索引，复用后仍核词内关系。** 整词含义相同就沿用。若合并或漏掉成分会改变判断，在归属节点补有依据的关系。分开记整词、内部角色与解释扩展，不逐字猜条件。
   - **交叉复核。** 术语查询或词法分析若改变了中心、挂接、作用域或候选依据，就重比相关读法；句法发现新的词组范围，也重新查术语。逐字（含标点）重拼原文，确认词法与句法一致再定稿。仍有依据的备选及简短理由只挂在最小分歧节点，复用原节点，不抄草图或为每个组合复制整棵树。
3. **版次落在实际改动处。** 宪法先运行 `python3 corpus/constitution-history/reconstruct.py --article <条号>` 查归档和各版重建；1954、1975、1978 年同条号不自动视为沿革。增删或替换只挂在最小完整的受影响节点，未动的部分继续沿用。引文版次、条文有效期、解释适用范围分别核对；同文不等于同解释，也不凭空标修法。词、标点或短语根共用 `retained_from` 和 `through`。仅需截止版时直接写 `through`，子节点继续缩进。见[作者入口盘点](article-audit.md#作者入口盘点)。同义换序用 `use_term` 引前文，不另写分支表或缺席分支；见[两个可编译的增删／替换回归](../../../CnLaw/Semantics/Constitution/Tests/Syntax/RetainedTree.lean)。未找到本版法源或分支不唯一时，不能沿用最近一版。正文未变而款号顺移时，只写一棵句树，在句的 `source` 声明各版款位。条、句与项及其子节点的 `source` 只登记坐标和必要的版次窗口，解释、模型和外部引文审计各循自己的入口。改号、合并、拆分、整条增删或混合变动须独立核对两端与真实树层级，见[条文沿革](article-audit.md#条文沿革)。不得用版次标记冒充原文改动。
4. **写模型前确认术语选择。** 沿用分析中已经核实的结果；对新增或尚待核实的候选，冷工作区先用 `--source-search`，有可核验索引再依下文查询，按需加法域、法条、日期核对定义出处和候选解释。在工作笔记标明「已复用／有依据新增／待核」，不把查询清单抄进条文。只有查了可用索引且没有合适结果，才进入新增审查；索引缺失、过期或查不到，不等于仓库没有登记。同名不能自动复用，索引也不替使用条文选择解释。
5. **按树的层级写。** 命名空间按法律和所在章归属；直接迁移时，声明、引用和生成物同批核验。入库前完成[新架构迁移验收](semantics-architecture-ref.md#新架构迁移验收)。 同级竖线必须对齐，子级比父级多缩进两空格；续行对齐所属表达式，不把一行挤成难读的长串。句子头 `| S … source …` 不接 `=>`；词节点只附说明或复用已绑定的审阅值时，直接在词后写逗号注记，不手写 `ClauseTree.word` 包装；需建立新绑定时用 `model`。两空格是仓库书写规范，不是 Lean 的语法限制。
6. **正式模型只写在树上。** 对象声明、条件、解释、法源和证明放在对应节点；已有术语直接引用。 正式条文文件不得手写 `legal_model` 或 `legal_auxiliary` 属性，模型登记由句树生成。正式条文不手写 `at_slot`，在所属短语上表达挂接和作用域。查找、组合、证据核对由通用树接口承担，不要求作者在树外写本条专用辅助函数或手写生成物。词节点用 `scopeFacets`、短语用 `scope`，只补正文及说明未表达的限制。
   - 正式规范先查[规范关系与术语复用](normative-relations.md)：区分行为、通用模态、具体规范及其履行；道德理由不自动成为法定义务。
   - 先在每层标清内部关系。直属修饰标记可沿用 `.adjunction`，同层首项后各项均标 `.conj`、成员稳定且仅末项前有一个连词时，连词可直接写 `| CCONJ "和"`，也可加审阅说明。固定的单一 collect 组若全是与父层同词性的名词或动词模型、仅末项前有一个连词，中间用标点分隔，可整组省略 `.conj`。不要只省其中一项。复杂并列先分清成员、共同中心词与修饰范围；不能仅按同层出现推断连词范围。需要明确指向父关系时用 `[]`。并列组可在父层写一个稳定的锚点（如 `| VERB [coordination]`），两个具名子关系按树序取得；顿号只标 `[]`。只在部分版次印出的结构词可写 `[] through .amended1999` 等，在该词处登记出现范围并沿用同一个父层关系。只表示句法时，由父层已标明的修饰或直接并列结构生成原文定位，不另建法律模型（见第二条的「的」「和」「，」）。不靠字面猜含义，也不越过直接父层。
7. **逐层核对原文标注。** 每个句子和短语层级上方保留 `-- AI 层级原文：层级｜原文`；带引号的词叶（含 `PROPN`）不加层级标注。一个原句有多个分句时仍用一棵整句树，把分句留在树内。
   - 在仓库根目录先用 `lake build CnLaw.Syntax.Article` 准备检查器的导入，再运行 `python scripts/verification/article_layer_advisory.py <本次修改的Lean文件>`。有缺失或过时提示时加 `--fix` 从树生成注释，再去掉 `--fix` 复跑。
   - 交付前确认确实检查到本次条文和层级且没有 `ADVISORY`；不能只看退出码。此检查只核对显示用的原文标注，不阻塞 CI，也不代替法源忠实度和句法核对。

8. **新条文同时交可运行的回归。** 宪法逐条回归放在条文源文件末尾的 `CNLAW-EMBEDDED-TESTS` 注释块，由验证脚本提取执行，不进入正式构建。跨条回归保留在 `CnLaw/Semantics/Constitution/Tests/`。核原文与版次、附着范围、确切标识，以及成立、明确否定和缺证三种结果；在 `scripts/verification/embedded_article_inventory.py` 登记。用能编译的错挂或错并列变异验证回归确实失败。逐个核对原文主体、条件、例外和否定是否改变最终结果；[用只改一项的反例验测试](syntax-worked-examples.md#检查条件有没有接进最终查询)，不把模型值当作预期。

**身份稳定不等于状态恒定。** 名称和标识用于指同一对象，不据此断言它在任一时点存在、具有某种身份或处于某种状态。归类、任职、登记等用带参与者、实际时点或区间、解释与证据的关系表达；属性视图按需从关系派生，不另存无条件的布尔属性。法定日期只用于版次和效力窗口，事实查询保留原来的 `Instant`，不手写日期换算或把同日时刻合并。查无记录或记录冲突是待核，不是反面已证。

## 二、建模与证明四大铁律（零妥协）

### 1. 反隐藏冲突铁律（The No-Hiding Rule）
在对法条进行正面形式化建模时，如果发现**边界真空、算术断崖、罚则轻重倒挂、表决或程序死锁、跨法条号错位、失效引用、或多重合法解释分歧**：
- **严禁静默绕过！** 绝对禁止通过擅自补加原文不存在的前置假设、偷偷收窄输入域、裁剪边界分支或弱化定理结论来“让一个看似干净的正面证明勉强通过”。
- **必须如实显性化并证明冲突**：
  1. 忠实按法定原文建立可执行规则。若同一句法有多种有依据的竞争法律解释，在所属节点分别登记解释及法源并调用内核校验；不同句法挂接先在树上区分，不混作同一并列结构；
  2. 编写**实质、非平凡的反例或分歧定理**（严禁 `True`、`1 = 1` 或在假设中循环预设矛盾的假证明），用纯内核严格证出该边界真空、倒挂或解释分歧；
  3. 达到复核登记标准的缺陷或分歧同步登记入缺陷复核账本（`SEMANTIC_FAULTS` / 分片映射 / 对应 `legal-review` 队列），并可另附经全称证明消除瑕疵的候选修法补丁定理，交由法学复核者定性（`legislativeDefect` / `interpretiveGap` / `constructiveLeave`）。

### 2. 法律术语相对性、既有原语复用与架构门禁
同一中文法律术语（如「善意」「占有」「亲属」「重大损失」「经营者」「行政行为」「内水」「船舶」等）在不同法律或不同编章中往往具有不同外延（可参考 `python scripts/extract_definitions.py`）：
- **按法、按条限定作用域**：除非制定法明文转致，**严禁将异义术语合并为单一全局共享类型或谓词**；应限定在所属法律与专题命名空间下并在映射文档注明定义条文与版本。
- **新建或迁移 `CnLaw/Semantics/` 前，先读两处**：
  1. **架构与法源关联细则（按需全文）**：[`semantics-architecture-ref.md`](semantics-architecture-ref.md)（与 [语料版本与内核架构参考](../../../docs/corpus-and-kernel-internals.md#法源解释与模型关联) 同步）。新增或修改的 Semantics 模块必须通过 `check_semantics_conformance.py --base` 六项硬门禁：
     - 实质模型的解释与法源从所属树节点派生，不在树外手写第二次登记；只有必须维护未迁移模块时，才查阅参考文档的旧接口兼容细则。新架构生产文件不得直接或间接导入旧模型文件。运行 [全仓导入检查](../../../scripts/verification/check_architecture_imports.py)，用实测导入图要求旧依赖为零；语料核对与测试单独运行。
     - 条号使用显式 `ArticleId.ordinary` / `.inserted` / `.dotted` / `.body`，禁止旧 `⟨n, s⟩`（`ArticleId.mk`）、已弃用的 `ArticleKey` / `ArticleId.numbered` 与 `DatedReference`；
     - 有限法律枚举显式标注 `@[legal_action]` 或 `@[legal_non_action]`，沿用旧动作枚举时保留其唯一适配器与 `EnumerationMapping`；新树上入口由条文本身定义动作，需要复用时明确引用定义出处，不把同名动作全局合并；
     - 版次和时效使用注册法源、树上的沿用范围及真实改动节点；树接口统一生成登记，不手写各版模型，也不跨文件复制裸法源声明；
     - 普通 `CnLaw/Semantics/` 严禁导入 `CnLawNational.*`、`CnLawNormVerify.*` 或 `CnLaw.Generated.*.NormVerify`；
     - `scripts/**/*.lean` 属于**仅允许删除式迁移**的历史存量，CI 增量门禁会直接拒绝在 `scripts/` 下新增或改写任何 `.lean` 文件。
  2. **先查再写——核心原语与共享组件速查表**（避免重复造轮子）：

| 法律建模需求 | 优先复用的 Kernel / Shared 模块 |
|---|---|
| 法定节假日、调休与工作日历 | `CnLaw/Kernel/StatutoryHolidayCalendar.lean`（参考 `CnLaw/Examples/PrcStateCouncilHolidays2024To2025.lean`）、`CnLaw/Kernel/TimePeriod.lean`、`CnLaw/Semantics/Shared/StatutoryTimePeriodBridge.lean` |
| 精确金额（分）、按比例清偿与多级顺位 | `CnLaw/Kernel/Basic.lean`、`CnLaw/Kernel/Allocation.lean`、`CnLaw/Semantics/Shared/StatutoryAllocation.lean` |
| 法定人数、表决比例与差额选举可解性 | `CnLaw/Kernel/VotingThreshold.lean`、`CnLaw/Semantics/Shared/StatutoryVoting.lean` |
| 数值界限、阶梯切换与开放列举 | `CnLaw/Kernel/ThresholdChange.lean`、`CnLaw/Kernel/RulePair.lean`、`CnLaw/Semantics/Shared/{NumericBounds,OpenEnumeration,ComparisonConditions}.lean` |
| 版本身份、时间效力、法源与条文沿革 | `CnLaw/Kernel/{Edition,TemporalValidity,LawSource,TextPosition,LegalModel}.lean` |
| 国家机构、地域、授权层级与多解释 | `CnLaw/Kernel/{Organization,InterpretiveAuthority,Interpretation,InterpretationReview,OfficeHolding}.lean`（`Organization.lean` 含机构与地域边界类型） |
| 旧共享动作兼容，以及已有主题、限定与关系原语 | `CnLaw/Semantics/Shared/{ActionVocabulary,PublicAffairs,QuantityCriteria,Relations,ActionManners}.lean` |

### 句法驱动写作与迁移（全仓）

本流程适用于全仓新增和迁移的条文。宪法第一条是可编译的参考示例，迁移背景见 [#2343](https://github.com/lean-cn-law/lean-cn-law/issues/2343)；不是适用范围限制。

**重写已有形式化时**，先读[实改迁移手册](syntax-migration-ref.md)，按旧输出、单句转换、编译导出和同版边界对照四步推进。没有旧模型的新增条目不需要伪造前后对照。

- **先固定证据，再写。** 记录法源提交、版次、条/款/项和原文选区。重写已有形式化时另外冻结公有声明、推论、题包键和已观察边界。新增条目时没有旧基线，就明确写「无旧模型」，不要补造旧结果。
- **一个作者入口。** 在正式条文声明中只写一次有类型的对象、句法关系、解释及其依据。新架构的生产查询只依赖正式条文和通用内核，旧模块及其公开兼容入口标为 `deprecated`，由旧入口调用正式模型。给每个可复核的词、短语或句子确定位置及角色。整句、词项投影、历史版和复核对象由该入口生成。使用 `formalized_article` 的文件和宪法已迁移的前两章目录内所有文件不得在树外新增模型、辅助声明、属性登记或对照器，也不得换文件补写。回归放入文末测试区。预检和架构检查按 Lean 命令核对，冻结的旧命令只供迁出。保留独立法律输入和证明时，说明为什么不能从节点推出。
- **值留在定义节点。** 需要进入整句模型的词或短语，在相应词或短语节点上用 `model root_field` 绑定一次；普通词只写解释或局部引用。词节点上 `model` 的审阅记录默认展示已绑定值，投影、关系和例证仍显式写 `value`。词或短语引用已有确定类型的值时，省略重复的类型注解。若复合术语由本条后句整组复用，宏展开时须能核对各成员同型，保留成员的显式类型（见第 007、016 条）。不把整句结果回填成子树的输入。跨句引用应在使用处标明目标节点或同版字段，不另写公用读法清单。
- **版本和解释分开追踪。** 从版别注册、有效窗口与引用得出版次。只在有证据处保留或替换子树。未登记、材料不足与废止不能互换。原文相同不表示解释或依据相同。身份、定性和程度属性用带主体、取值、时效和依据的关系表达；词节点的属性键不构成个案事实。「最」要接到实际被修饰的属性，不从程度词推出数值阈值或唯一性。跨句、跨法使用实际字段或关系引用，不按同文字猜测。对象、类别和关系键用 `ObjectId`。人和组织共用编号类型；指称用 `ObjectRef.object` 或带体系和类别的 `ObjectRef.category`，旧 `OrgRef` 已弃用。用 RelationClaims 的时变分类记录确认身份角色；分类事实和上下位关系均绑定分类体系，只沿当时同体系的证据推导。通用类别键先复用已有 `RelationClaims.Category`，具体分类与层级仍需法源。点号按稳定语义分段，例如 `⟨"property.degree"⟩`。定义时写编号，后续引用节点绑定或已导出的术语。条款位置、版次和词性留在出处。同一概念跨法复用同一编号。不同法域使用同名但实质有别的概念时，用 `jurisdiction.cn.…` 等层级标明法域；通用的程度属性及取值保持共享，具体适用由关系的法源限定。多元关系用角色取参与者，词序和固定左右位次不代替角色。保留已发布的历史身份；修改正式条文时，CI 和提交钩子拒绝 Lean 标记为弃用的声明和语法，也拒绝关闭对应诊断。兼容模块继续使用自己的既有检查。
- **三份验收结果。** 查询读取当版类型化模型；前端审计按需读取节点、法源地址、解释和版次；CI 以独立的语料清单校验文件摘要，核对各版原文、条款项句地址与漏标或重标。宪法专用快照、解码与比对入口归入审计，`CnLawNormVerify` 保留通用能力。逐字拼合不证明已表达全部法律关系。核对中心词是否被误包进其修饰语、共享状语是否确实覆盖每项。迁移时比较同版 Norm 对照前后范围，不能把生成器一致当作覆盖无损。忠实度独立核对关系端点、条件、排除、极性和范围，只在有同版独立证据时使用专项 NormVerify。法学意见的版本和对象另记，不从编译、解析器、Norm 或历史意见推定当前已审。
- **给下一轮留可复现材料。** 每次 agent 按本轮仓库 skill 提交工作。输出区分新增与重写，包含精确源码位置、导出前后差异、已运行命令及未核范围。发现重复、漏项或错挂，给出最小修正及真实证据，不把合成反例放进正式释义或题包。未迁移旧条文需要兼容时，继续使用已发布的旧接口；走现行 CI，不把兼容路径当作新写法。

### 术语：先查，再复用或导出

1. **查询。** 先查同法前文，尚无编译产物或索引也能查原文。要核验模型和术语导出，再用同版编译产物和锁定索引。冷工作区还可用[源码检索](syntax-worked-examples.md#冷工作区先查术语)。查无结果不等于可新建。

   - **找同法前文、包括未导出的词：** `python3 scripts/query_terminology.py --law cn_01_001 --edition 2018-03-11 --before-article 3 地方各级`。按原文检索，不搜索目录或别的版次；没有完整登记原文就报错。建议同句的候选词一次查：加 `--before-paragraph 4` 显示当前第四款并纳入本条前三款；附加 `--also 地方 --also 统一领导`，结果按词分开。不自动切词。加 `--compiled-syntax` 及对应版次的句法导出文件可定位确切树节点；有完整锁定索引时，用 `--index` 和 `--require-full-at` 核对该处的直接术语导出。缺证时显示未核验，不当成未导出。最早同字不等于最早同义，确认范围后再回原节点导出，不自动重写前文。
   ```sh
   python scripts/query_terminology.py '工农联盟'
   python scripts/query_terminology.py '社会主义' --country CN --law cn_01_001 --article 1 --at 2018-03-11
   ```
   冷工作区先用[术语查找的快速入口](syntax-worked-examples.md#冷工作区先查术语)，有同提交的可信全量产物就复用。需要全量对比时，不能用源码命中或 `--module` 的局部索引代替；另有 `--department` 可按来源法律部门筛选。
2. **同一对象就引用。** 查看查询结果里的法源、候选和 `reuse`，导入实际定义模块。在消费节点用 `use_term` 引用。引用唯一词模型时，`use_term laborRights.laborTerm => { explanation := "复用本条劳动概念。" }` 自动绑定词节点。句模型还需要读这个值时才写 `as root_field owner`；审阅字段无须重写 `value`。对已导出的候选集，`use_term termId as reading => …` 继承原候选及默认行为，仅需限制时追加 `only [候选键,…]`，必要时追加 `default 候选键`。索引结果不证明解释适用于当前法条。另核对当前条文的法源、主体、事实时点与条件；`--at` 只报告登记出处的已知效力，同名不等于同义。
3. **只在归属节点导出。** 词节点写 `| PROPN "中华人民共和国" export_term prcTerm => …`，短语可写 `| NOUN export_term fundamentalSystemTerm`。索引词形和位置来自节点本身；导出父节点不会导出子节点。只有解释、没有独立术语时，解释留在原节点，不为进索引强设术语。
4. **共享中心语仍用 `export_term`。** 只在值得单独复用的概念上登记。并列成员共用原文中心词时，在共同短语的树线写 `export_term economyAffairs ["经济", "事业"]`；由直接子节点核对分段原文，不手填数字位置。两个出口可以共享同一词叶，既不新增原文、也不自动给法律解释；查到的 `use_term` 只复用术语标识。见[可编译示例](../../../tests/fixtures/authoring/terms/DerivedTerminology.lean)。
5. **检查新增与改名。** 新导出、改名或新增竞争解释都跑术语预检。已发布的同一术语确需移回最早同义出处时，可在新出处用 `export_term _root_.旧完整声明名` 保留标识，旧出处改 `use_term`；不要保留第二个定义。查实际导出、版次、Lean 导入闭包和声明引用，验环。法源转引与实现依赖分开记，不能按编号或旧命名空间猜方向。新术语仍用短名。索引可发现碰撞，不证明法律上的异同；确为不同对象，才在 `docs/review/terminology-name-distinctions.json` 对两个标识写实质区别。新增竞争模型在该节点用 `Offer.withDifferences` 及 `QueryContext.distinguish`：以同一组已知事实、同一时点和语境，证明与每个适用旧模型的确定结果不同；同批新模型逐对比较一次。直接复用或首个模型无需另造反例。
   - 同节点的布尔反例可用 `NodeCompetition.Certificate.opposite`，两个模型必须对同一事实、同一时点都适用且判定相反。已选解释的归类用 `ObjectClassificationQuery.classifiesAt_of_selected`，缺少第二判据用 `refinement_unresolved_of_missing`；这些只复用推导，事实、法源和判断证据仍在节点。

### 3. 纯内核、精确算术与自动化变异检验
- **纯 Lean 4.36.0**（严格对齐 [`lean-toolchain`](../../../lean-toolchain)）：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、不引入未解释的编译告警（明确标记、尚待迁移的兼容弃用警告单列）；全部公开定理依赖严格限于 `{propext, Classical.choice, Quot.sound}`。
- 金额统一采用整数“分”（`Nat` / `Int`），比例与份额采用正分母有理数，杜绝浮点近似；对返回 `Option` 的规则函数实行 fail-closed 防御性校验，并为 `none` 分支与临界值（0、1 分、恰好等于门槛、门槛 ±1）补充全称量化定理（拒绝空真）。
- **法定自然月/年期间防呆**：凡法条原文按「三个月」「六个月」「一年」「二年」「三年」「五年」等公历月/年计期（而非原文直写「九十日」「一百八十日」），新建或改写语义模型须优先导入 [`CnLaw/Kernel/TimePeriod.lean`](../../../CnLaw/Kernel/TimePeriod.lean)（`Ymd`、`PeriodSpec`、`computePeriodEnd`），**严禁静默硬编码 `90`/`180`/`365`/`730`/`1095`/`1825` 天近似**；确需保留显式近似对照时须标注 `-- time-period-approx-ok: <具体理由>`，并通过 `python scripts/check_time_period_hygiene.py --check-topic --base origin/main` 检查。
- **自动化边界、三态与分量变异检验（必读清单）**：编写或修改法律语义模型前，先读 [`proof-and-modeling-checklist.md`](proof-and-modeling-checklist.md)（逐项覆盖 `FactStatus` 三态完整刻画、多分量输出防错接、强克莱尼口径、六类法条语义误区、金额与期间边界、映射作用域头与对抗自攻三问）。对关键分支，先从法源和人类给出的场景独立写出期望值，再核对模型输出及下游结果；优先运行确定性、零工作区污染的变异测试引擎 `python scripts/semantic_mutation_check.py --file <path/to/Module.lean> --check-downstream --fail-on-survived`（详见 [`docs/semantic-mutation-testing.md`](../../../docs/semantic-mutation-testing.md)，默认包含边界比较、阈值扰动、守卫互换、分支省略以及 `FactStatus` 三态塌缩与多分量错接 6 类算子）；超出自动算子范围的法定前提或例外缺失，再在隔离副本验证负控后恢复。若变异未被捕获（`SURVIVED`），补上独立约束或对照例并保留原规则（参见 [Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739)）。

### 4. 配套规范核查、专用工具与版权防火墙
- 宣称任何漏洞或空白前，自动核查 `corpus/`、本地 `local_refs/public_domain/`（若存在）或官方公开渠道中的配套司法解释、行政法规、部门规章与登记提交材料规范；
- 线下可用 `local_refs/commercial_books_local_only/` 排查假阳性，但**严禁将受著作权保护的商业书文字提交进仓库、注释或 PR 描述**。
- **按需调用的现代专用工具**：
  - **跨版本司法解释条号映射**：`python scripts/edition_links.py --check`（需重建时运行 `python scripts/edition_links.py --mirror /path/to/china-law --write`，详见 [`docs/edition-links.md`](../../../docs/edition-links.md)），引用历史条号前先核对沿革，防止把旧解释引用的历史条号误判为失效引用；
  - **修法草案前置压测**：[`scripts/draft_stress.py`](../../../scripts/draft_stress.py)（须传对照文本/方案与 `--out <dir>`，参数见 `--help` 与 [`docs/draft-stress.md`](../../../docs/draft-stress.md)）；
  - **引用与授权证据缺口**：`python scripts/citation_evidence_gaps.py --source <id> --article <n> --paragraph <p> --as-of YYYY-MM-DD`、`python scripts/citation_candidates.py --as-of YYYY-MM-DD`、`python scripts/authority_evidence.py`；
  - **全国专题 PR 差异预览**：`python scripts/semantic_batch.py --base "<base-ref>"`；
  - **改 Lean 后复核影响分析**：修改前后分别运行 `python scripts/review_impact.py snapshot --lean -o before.json` / `after.json` → `python scripts/review_impact.py diff before.json after.json` → `review_queue.py` → `review_diff.py`（[`docs/review/README.md`](../../../docs/review/README.md)）；
  - **语义 Agent 边界评测与离线复验**：[`docs/semantic-agent-runtime.md`](../../../docs/semantic-agent-runtime.md)（`scripts/evaluate_semantic_agents.py`）。

## 三、专题 PR 路径与生成文件

遵守 [顶层目录契约](../../../ARCHITECTURE.md)，运行 `python3 scripts/verification/repo_layout.py --check`。只改本专题文件及对应验证登记。模块路径、双语映射、判例回放及不得手改的生成文件见[专题 PR 路径与生成文件](semantics-architecture-ref.md#g-专题-pr-路径与生成文件)。

## 四、本地全量核验与提交前自检

### 1. 文件卫生与统一核验入口
- 全量新增与修改文件必须为 **UTF-8（无 BOM）+ LF（`\n`）换行**。
- Windows 下通过 WSL 运行 Lean 时，**严禁并发运行多个 `lake build`**，以免触发 Lake 锁冲突。
- 每次提交前先检查 `git status -sb`，**严禁 `git add -A` 或 `git add .`**，始终按显式路径暂存。
- 普通条文 PR：提交到本地分支后运行 `python scripts/verify_all.py --pr`，不填 CI 分片、反向依赖或常规基线。工具从本地 `upstream/main`（或 `origin/main`）与当前提交找共同基线，自动运行现有检查；目标不是主分支时才用 `--base` 明示。无远端基线的快照用[局部预检](syntax-worked-examples.md#隔离快照预检)。只记录实际通过或未运行的项目。新模块只写表达法律模型所需的直接 `import`；依赖发现、生成登记和分片调度不由普通条文作者手写。
- 若检查报告共用语法、生成器或依赖问题，在 PR 写清具体失败和受影响范围；不为凑绿灯改无关条文或移除检查。

- 在 `main` 或同步分支上执行无基线核验时，`verify_all.py` 改用 `--no-base`，并额外执行 `python scripts/sync_registry.py --check-semantics-imports` 检查全仓语义模块可达性；`check_semantics_conformance.py` 不接受 `--no-base`，全仓盘点用 `python scripts/check_semantics_conformance.py --inventory`；无关模块阻断时单列，不当作本模块通过或失败。
- **NormVerify 专项**：只在有独立同版证据时核查条件、排除等关系的忠实度，不能替代由正式句法入口导出的完整度核查。位置和可用对照由工具从编译结果发现，作者无需注册投影。缺少同版证据或不支持的语义须单列。只修改旧 Norm 生成输入时，才按[存量迁移参考](semantics-architecture-ref.md#f-存量迁移及提交验收)处理生成物；不要手写与正式模型平行的抽取模型。
- 新模块快速单文件预检可先执行 `lake env lean <path/to/Module.lean>` 与独立 `#print axioms` 检查；环境不全时如实记录已过与未跑项。

### 2. 提交 PR 前内置自检（对齐独立审查焦点）
在创建 PR（或转为 `Ready for review`）前，按 [`.github/PULL_REQUEST_TEMPLATE.md`](../../../.github/PULL_REQUEST_TEMPLATE.md) 与将命中的专项清单做简洁自检，不在 PR 正文预填独立审查结论：
- **核心三底线（Intent / System / Safety）**：写明源需求（Issue/Discussion/卡片）与可证伪验收边界；反查受影响的文档、Skills、测试与解析器消费者保持同步；零版权书原文、零敏感信息、不手改全局热点与冻结归档。
- **外发前冷读清洗（读者意识硬闸门）**：PR 标题、正文、Commit 与公开文档必须按 [`../lean-cn-law-clear-writing/SKILL.md`](../lean-cn-law-clear-writing/SKILL.md) 完成零上下文冷读清洗——严禁把私聊临时菜单代号（如“方案 A / 方案 1”“选项一”）、会话指示词（如“刚才说的”“按你推荐的”）、未附语境的裸 `#编号` 或内部黑话带进公开文案（草稿文件可直接用 `python scripts/tests/test_human_readability.py --check-draft <草稿路径>` 预检）。
- **按改动命中的专项自查**：涉法条与 Lean 建模时对照 [`proof-and-modeling-checklist.md`](proof-and-modeling-checklist.md) 自查原文忠实、反隐藏冲突、术语相对性、`FactStatus` 三态完整刻画与多分量逐项锁死、纯内核零 `sorry`/自定义公理、提交后、提请审查前运行 `python scripts/preflight_pr.py --base "<base-ref>"`（含 `verify_all.py --base`、`theorem_map_build.py --check-topic`、提交后的 `check_semantics_conformance.py --base` 与定向变异检验）、深度语义覆盖实质门槛（拒绝仅照搬单句固定罚款的浅层占位模型）与双语映射成对同步；涉高影响基建路径时在 PR 正文写明**在途开放 PR 影响评估**与过渡方案（对照 [`../lean-cn-law-pr-review/high-impact.md`](../lean-cn-law-pr-review/high-impact.md)）。

### 3. 送审与交付

作者授权送审时，按[送审检查](../lean-cn-law-pr-repair/ready.md)完成发布并回读。工具默认创建的 Draft 也要在本轮核实。

PR 提交或本地核验交付完成后，仅面向对话中的贡献者本人按需读取 [`../lean-cn-law-start/contributor-feedback-loop.md`](../lean-cn-law-start/contributor-feedback-loop.md) 对应阶段交付简洁价值回执（绝不写入代码注释、Commit、PR 正文或评审差异）。

### AI：提交前的作者检查
开发时运行 `python scripts/author_preflight.py`；涉及术语复用、索引、导入或竞争解释时，按[作者预检参数](semantics-architecture-ref.md#作者预检参数)检查。

### AI：提交前先审作者需要写什么

- 逐项核对作者写下的类型、字段列表、组合和时点查询。只要能从已命名的句法节点、法定沿用窗口或现有事实接口推出，就不让作者重写。
- 检查作者是否在同一次声明中列了两个相同清单，或为了证明再定义一套模型。命名证明引用句法树导出的对象；事实和明确的解释选择仍由调用者提供。不能从树推出的，指出缺的具体信息，不使用空缺作否定。
- 迁移旧模块时先核对源码、生成器、测试和已知下游。仍有人导入的纯转发入口用 `deprecated_module` 指向新路径；无已知调用且不承载正式定义才删除。混有在用定义的文件先分离现行模型，不能整份标弃用。
