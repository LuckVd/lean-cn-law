# 句法、拆词和复句：作者示例

## 先运行一个完整条文

[最小示例](../../../tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean)：首次构建会装载固定版 Linglib 及其传递依赖；需要联网或同提交、同工具链的可信缓存。冷工作区先运行 `lake build CnLaw.Syntax.Article CnLaw.Syntax.EditionRegistry`，再运行 `lake env lean tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean`。先看版本登记、原文树、词节点的有类型值和同一条文生成的法源，再按需求阅读下面的结构。示例法源为人工夹具，实际条文复用已登记的版次，不另造版次。

## 定稿前交叉核对

- **对照法源核句界。** 逐句核对原文和版次。一个原句只登记一个 `| S … source …`；逗号、分号先在原句里分析，不为编译方便另登记为一句。
- **列候选并比较。** 用「原文片段｜挂接对象｜依据｜取舍」做短笔记。例：「依法办理登记、备案。」里，「依法」可能统摄两个事项，也可能只限定登记。这里两项共用「办理」，且「依法」在谓语前，更支持统摄两项；顿号分开事项，本身不决定「依法」的范围。
- **查术语和辨词法可与句法并行。** 先查当前完整词组：若查到适用的「工人阶级」，就在该短语层引用，不再拆「工／人／阶级」；仍检查整段修饰谁。只对不能复用的词组检查内部是否有独立作用，必要时拆分。例中「依法」内部有「依」和依据「法」，而「备案」不因是两个字就拆成两个动作。拆开后回到树上，确认整个「依法」仍挂在涵盖「登记、备案」的层级，不能只靠文字说明它统摄两项。若拆分产生新候选，重新用原文比较。
- **定稿前对照草图和正式树。** 有依据的结构分歧在最小受影响节点登记 `syntaxCandidates`，注明理由并复用原节点；分不出高下就记待核。法律解释另登记来源、范围和区分证据。重拼同版原文（含标点）并运行标注检查；标注通过不等于句法或法律解释正确。

## 词组何时拆，术语何时保留

在该术语的定义处，「工人阶级」的中心是「阶级」，「工人」限定是哪一类阶级；其中「工」提供身份限定，「人」提供对象类别条件。把作用画在树上，保留整段「工人阶级」的术语出口与成员解释，不为「工」和「人」各复制一套成员模型。反过来，如果按字拆开不能指出新的中心、修饰、量化、并列或解释分歧，就先保留术语整体，不拿拆得细当成分析得好。实际写法见[第一条的工人阶级节点](../../../CnLaw/Semantics/Constitution/GeneralPrinciples/StateOrgans.lean#L72-L141)。

下面是同一结构的最小 Lean 片段，只展示句法，不登记法律模型：

```lean
(| NOUN
  | NOUN .adjunction
    | NOUN "工"
    | NOUN "人"
  | NOUN "阶级")
```

## 在一棵树里表达分句

人工例句「材料齐全的，机关应当登记。」的条件是「材料齐全的」，主句是「机关应当登记」。逗号和句号保留在同一棵树，两个分句是不同子树而不是不同法源。正式条文在唯一的 `| S … source …` 下写这个结构；下面的注记挂在其内部的短语，不写在带 `source` 的句头。下面是可移入正式句内的独立 Lean 片段，用树上已有的 `formalization` 注记接入 Linglib 的分句关系：

```lean
(| VERB
  | VERB
    | NOUN "材料"
    | ADJ "齐全"
    | PART "的"
  | PUNCT "，"
  | VERB
    | NOUN "机关"
    | AUX "应当"
    | VERB "登记"
  | PUNCT "。"
  , { formalization := fun node => node.withClauseLink .conditional (some 0) (some 2) })
```

`withClauseLink` 只标记原节点上的分句关系，不从文字推出法律规则。例中的 `0` 和 `2` 是从零起数的直接子节点，逗号也占一个位置；不要写成整句词序。非对称的关系才有支持与中心方向。必要时才写这两个位置，不因为有逗号就添加链接。底层需要从既有子树构造新节点时才使用 `ClauseTree.linked`；已经有作者树就别用它重新列子树。

[运行夹具](../../../tests/fixtures/authoring/syntax/ArticleExactText.lean)：`lake env lean tests/fixtures/authoring/syntax/ArticleExactText.lean`。它核对整句逐词与标点，并确认人工句法树上的条件链接；它不测试正式条文生成几个法源记录。法律模型仍按实际法源另写；本例不代表现行法。正式条文见[第三十七条第二款](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/037-PersonalFreedom.lean)，其中的条件链接与法律模型分别接受测试。

## 让条件真正参与模型

人工例句「凭证齐备且在有效期内，机关受理申请。」里，分别声明两个东西：**条件判断**和**主体、行为、对象组成的关系**。只登记三个标识，还不能回答「哪一个机关、以什么关系、对应哪一类事项」。

执行版的原文树只写一次。在两个范围对应的节点上，使用已有写法：

```lean
-- 条件节点：缺证不会被判成否定。
model root_field conditions : FactStatus → FactStatus → FactStatus :=
  FactStatus.and => node

-- 受理子句：机关、受理、申请已在各自词节点命名。
model scope : (Instant : Type) → EditionClock Instant →
    TemporalRelation Instant ObjectId ObjectId ObjectId :=
  (fun _ clock => ⟨office, process, application,
    ⟨fun instant => exampleArticle.retainedWindow.statusAtInstant
      clock instant == .inForce⟩, .interpreted acceptApplication.reading, true⟩) => node
```

同句模型中，短名 `office`、`process`、`application` 取现有词节点；短名适用于例中短语上的普通 `model`；同句另一个 `root_field` 如需读取已声明的根字段，先用 `句名.字段`，不要假定兄弟根字段已在短名作用域。父短语的根字段先登记，不能引用其下尚未声明为根字段的词叶。前序句用 `句名.字段`，其中句名是 `| S` 后的首个标识；有版本差异时按版核对。字段不能互相循环，不另生成别名。父层只需给已有对象赋一个局部关系时，用普通 `model`；只有整句要导出的字段才写 `root_field`。复合类型可直接写，已有括号写法仍可用。

[完整可运行夹具](../../../tests/fixtures/authoring/relations/AuthorRelationExample.lean)（`lake env lean tests/fixtures/authoring/relations/AuthorRelationExample.lean`）在相同输入上逐个改变条件和三个关系端点，并查生效前的未知结果。这只演示怎样发出有法源、版次的查询，不给真实机关授权，也不认定一次受理已发生。

## 冷工作区先查术语

没有编译产物时，可以不启动 Lean，先定位可能已有的写法：

```sh
python scripts/query_terminology.py --source-search '民主集中制'
```

结果只是源码线索；未命中不代表没登记，尤其是拆段导出或不同写法。若已有可信来源（例如同一提交成功 CI 上传）的全量 `terminology-index` 产物，解压后可直接查：

```sh
python scripts/query_terminology.py --index /path/to/terminology.json \
  --require-full-at "$(git rev-parse HEAD)" '民主集中制'
```

此命令校验产物声明的提交、全量范围和清洁状态，不为来历不明的产物背书。新登记、改名和新增竞争解释仍按[术语准入](SKILL.md#术语先查再复用或导出)做全量对比；局部索引不能替代它。确实没有可复用的全量产物时再运行 `python scripts/query_terminology.py --refresh`。


## 从一个相同结构的实条开始

第三十六条适合对照多款、并列禁止与证据不足；[条文文件末尾的回归](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean) 展示
`article36.reviewProjection.sentences` 的版别、款号和原文检查。要检查附着关系，导入后
`open CnLaw.Syntax`，用[第三条文件末尾的嵌入回归](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/003-StateOrganization.lean)的 `constituentSpans`。
逐条测试沿用独立 Lean 文件的写法，先导入条文模块，再写断言。把测试放在条文文件末尾的 `/- CNLAW-EMBEDDED-TESTS` 和 `CNLAW-END-TESTS -/` 之间，两个标记各占一行。
在 `scripts/verification/verify.py` 的宪法测试组登记 `run_embedded_article("2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean")` 这样的调用。
构建条文模块后，可在 Bash 或 WSL 中单独运行这组测试。

```bash
set -o pipefail
python3 scripts/verification/embedded_article_tests.py CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean | lake env lean --stdin
```

有现成的法源绑定机关类别可直接用，例如第三条复用 `peopleCourtType`；若无已导出术语，
不为了索引重建机关。复用身份不等于复用职权。词节点附加范围用 `scopeFacets`，短语用 `scope`。

## 隔离快照预检

没有远端基线时，在改动前保存快照提交 `BASE=$(git rev-parse HEAD)`。改完运行
`python scripts/author_preflight.py --base "$BASE" <修改的条文和测试路径>`。只核验局部改动；
不能替代有目标基线的 PR 检查，也不证明全仓术语没有重名。


## 检查条件有没有接进最终查询

[可运行夹具的 `acceptance`](../../../tests/fixtures/authoring/relations/AuthorRelationExample.lean) 用完整查询验证「齐备且在有效期内」。先固定主体、时点和其余事实，逐一改动原文限定：条件满足、明确不满足、缺证。再换主体或时点，确认不串用这条规则。预期从原文独立写；对象标识也不要从被测定义反取。未找到适用条文与找到条文但证据不足，是不同结果。

在隔离副本中把夹具的 `FactStatus.and` 改成 `fun ready _ => ready`，重新运行该 Lean 文件。错误版本必须能编译到断言，且最终查询应因忽略有效期而失败；恢复后应通过。实际条文照此逐项检查关键主体、条件和例外。析取组逐项单独成立，其余明确不成立；若有彼此独立的析取组，交叉覆盖其有效的单项组合（例如三类主体、两种行为，至少六项）。全成立的正例不能查出漏项。否定检查作用域。若错误版本仍过，补测试，不提交变异或借前置编译失败算作捕获。

## 非默认句法与可选推理

`syntaxCandidates` 在分歧节点登记。以当前挂接为 `fromTargets`，备选挂接为 `target`；一个修饰组对应一个当前目标。检查在树与版别选定后运行：定位到原树的词段，无需复制正文，不允许重复、重叠、跨版缺失或只换名不换挂接。候选保持非默认。

结构成立不等于已有法律模型。需要可推理的候选时，加同句唯一 `key`，用 `SyntaxModelAlternative` 绑定类型一致的模型及同输入证据。若选定观察不变则给等价证明，否则给具体区分输入；调用 `ClauseTree.selectSyntaxModel` 时不指定则走主树，显式选择失败不回落。见[第三十七条](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/037-PersonalFreedom.lean)及文件末尾的对照测试。
