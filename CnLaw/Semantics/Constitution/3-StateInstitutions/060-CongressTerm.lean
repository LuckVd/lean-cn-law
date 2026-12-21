import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Kernel.NumericBounds
import CnLaw.Kernel.TimePeriod

/-!
# 全国人大任期与换届选举

沿用原有日历口径。届满日倒推两个公历月，含截止日。非常情况结束后不计当日，
一年末日计入，遇月末截取。非常情况是否导致不能选举，须就本次换届取证。
推迟选举与延长任期的许可不证明已经执行，也不适用于推迟一次会议。
-/

namespace CnLaw.Semantics.Constitution.CongressTerm

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.VotingThreshold
open CnLaw.TimePeriod (Ymd)

formalized_article article60
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会每届任期五年。
  | S termLength source 60 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会每届
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "本条任期及换届所涉的全国人大。", value := .term congress }
      | DET "每届" =>
          model_word eachTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "每届分别适用。", value := .term eachTerm }
    -- AI 层级原文：名词短语｜任期五年
    | NOUN
      | NOUN "任期" export_term tenureTerm =>
          model_word tenure : ObjectId := ⟨"cn.constitution.art60.tenure"⟩ =>
            { explanation := "通常任期，不预断是否依法延长。", value := .term tenure }
      -- AI 层级原文：名词短语｜五年
      | NOUN
        | NUM "五" =>
            model_word years : Nat := 5 =>
              { explanation := "通常任期的数量。", value := .term years }
        | NOUN "年" =>
            model_word year : CnLaw.Semantics.ComparisonConditions.Unit := .calendarYear =>
              { explanation := "按公历年计。", value := .term year }
      , { formalization := fun node =>
          model_phrase root_field duration :
            (CnLaw.Objects.ObjectRef × CnLaw.LegalModel.ScopeQuantifier × ObjectId × Nat × CnLaw.Semantics.ComparisonConditions.Unit) :=
            (termLength.congress, termLength.eachTerm, termLength.tenure, termLength.years, termLength.year) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。
  | S ordinary source 60 "2"
    -- AI 层级原文：名词短语·修饰｜全国人民代表大会任期届满的两个月以前
    | NOUN .adjunction
      -- AI 层级原文：名词短语｜全国人民代表大会任期届满的两个月
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国人民代表大会任期届满的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜全国人民代表大会任期届满
          | VERB
            -- AI 层级原文：名词短语｜全国人民代表大会任期
            | NOUN
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "本条任期及换届所涉的全国人大。", value := .term congress }
              | NOUN "任期" =>
                  use_term termLength.tenureTerm =>
                    model_word tenure : ObjectId := termLength.tenure =>
                      { explanation := "本届任期。", value := .term tenure }
            | VERB "届满" =>
                model_word expiry : ObjectId := ⟨"cn.constitution.art60.expiry"⟩ =>
                  { explanation := "从届满日倒推。", value := .term expiry }
          | PART "的",
            { explanation := "限定起算锚点。", value := .term ordinary.expiry }
        -- AI 层级原文：名词短语｜两个月
        | NOUN
          | NUM "两" =>
              model_word months : Nat := 2 =>
                { explanation := "以月为单位倒推。", value := .term months }
          | NOUN "个月",
            { explanation := "按公历月计算。", value := .term ordinary.months }
      | NOUN "以前",
        { explanation := "沿用旧接口，含截止日。", value := .term ordinary.expiry }
    | PUNCT "，"
    | PROPN "全国人民代表大会常务委员会" =>
        use_term standing.npcscTerm =>
          model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
            { explanation := "不将常委会替换为大会或其他机关。", value := .term committee }
    -- AI 层级原文：动词短语｜必须完成下届全国人民代表大会代表的选举
    | VERB
      | AUX "必须" =>
          model_word obligation : NKind := .duty =>
            { explanation := "要求完成，不能以启动代替。", value := .term obligation }
      | VERB "完成" =>
          model_word complete : ObjectId := ⟨"cn.constitution.art60.complete"⟩ =>
            { explanation := "完成下届代表选举。", value := .term complete }
      -- AI 层级原文：名词短语｜下届全国人民代表大会代表的选举
      | NOUN
        -- AI 层级原文：名词短语·修饰｜下届全国人民代表大会代表的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜下届全国人民代表大会代表
          | NOUN
            | NOUN "下届" .nmod =>
                model_word nextTerm : ObjectId := ⟨"cn.constitution.art60.nextTerm"⟩ =>
                  { explanation := "指向下届，区别于延长任期的本届。", value := .term nextTerm }
            -- AI 层级原文：名词短语｜全国人民代表大会代表
            | NOUN
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model_word nextCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "下届的全国人大。", value := .term nextCongress }
              | NOUN "代表" =>
                  use_term composition.deputyTerm =>
                    model_word deputy : ObjectId := composition.deputy =>
                      { explanation := "沿用第五十九条的代表身份。", value := .term deputy }
          | PART "的",
            { explanation := "限定选举对象。", value := .term ordinary.deputy }
        | NOUN "选举" =>
            use_term presiding.electionTerm =>
              model_word election : ObjectId := presiding.election =>
                { explanation := "第五十九条的全国人大代表选举。", value := .term election }
      , { formalization := fun node =>
          model_phrase root_field deadline :
            (CnLaw.Objects.ObjectRef × NKind × ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × Nat) :=
            (ordinary.committee, ordinary.obligation, ordinary.complete, ordinary.nextTerm,
              ordinary.nextCongress, ordinary.deputy, ordinary.election, ordinary.months) =>
          model_phrase timely :=
            (fun (event : ObjectId) (termEnd : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option Ymd)
                (record : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option Ymd) => do
              let (actor, _, act, next, body, role, target, lead) := deadline
              let date ← record event actor act next body role target
              let expires ← termEnd event congress tenure expiry
              let cutoff ← expires.subMonthsClamped? lead
              guard date.valid
              return date.le cutoff) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。
  | S exceptional source 60 "2"
    -- AI 层级原文：动词短语·修饰｜如果遇到不能进行选举的非常情况
    | VERB .adjunction
      | ADV "如果",
        { explanation := "以下条件约束推迟选举和延长任期。", value := .term exceptional.emergency }
      | VERB "遇到",
        { explanation := "须有非常情况发生。", value := .term exceptional.emergency }
      -- AI 层级原文：名词短语｜不能进行选举的非常情况
      | NOUN
        -- AI 层级原文：动词短语·修饰｜不能进行选举的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜不能进行选举
          | VERB
            | AUX "不能" =>
                model_word prevent : ObjectId := ⟨"cn.constitution.art60.prevent"⟩ =>
                  { explanation := "须达到不能进行选举的程度，非仅有困难。", value := .term prevent }
            | VERB "进行",
              { explanation := "不能进行的事项是选举。", value := .term exceptional.prevent }
            | NOUN "选举" =>
                use_term presiding.electionTerm =>
                  model_word election : ObjectId := presiding.election =>
                    { explanation := "不能选举的事实须关联本次换届。", value := .term election }
          | PART "的",
            { explanation := "限定非常情况。", value := .term exceptional.prevent }
        | NOUN "非常情况" export_term emergencyTerm =>
            model_word emergency : ObjectId := ⟨"cn.constitution.art60.emergency"⟩ =>
              { explanation := "须核实具体情形与不能进行本次选举的关系。", value := .term emergency }
    | PUNCT "，"
    -- AI 层级原文：动词短语·修饰｜由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过
    | VERB .adjunction
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
      | ADP .adjunction
        | ADP "由",
          { explanation := "由常委会表决。", value := .term exceptional.committee }
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "不将常委会替换为大会或其他机关。", value := .term committee }
      -- AI 层级原文：介词短语·修饰｜以全体组成人员的三分之二以上的多数
      | ADP .adjunction
        | ADP "以",
          { explanation := "引入表决要求。", value := .term exceptional.approve }
        -- AI 层级原文：名词短语｜全体组成人员的三分之二以上的多数
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全体组成人员的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全体组成人员
            | NOUN
              | DET "全体" =>
                  model_word base : DenominatorBase := .totalEligible =>
                    { explanation := "以全体为分母，不以出席者为分母。", value := .term base }
              | NOUN "组成人员" =>
                  model_word members : ObjectId := ⟨"cn.constitution.art60.members"⟩ =>
                    { explanation := "这里限常委会组成人员。", value := .term members }
            | PART "的",
              { explanation := "全体成员为计算基数。", value := .term exceptional.members }
          -- AI 层级原文：名词短语·修饰｜三分之二以上的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜三分之二以上
            | NOUN
              | NUM "三分之二" =>
                  model_word ratio : (Nat × Nat) := (2, 3) =>
                    { explanation := "按整数交叉相乘核对比例。", value := .term ratio }
              | ADV "以上" =>
                  model_word inclusive : ThresholdKind := .atLeast =>
                    { explanation := "恰好达到门槛也通过。", value := .term inclusive }
            | PART "的",
              { explanation := "修饰多数。", value := .term exceptional.inclusive }
          | NOUN "多数",
            { explanation := "合并基数、比例与边界。", value := .term exceptional.approve }
      | VERB "通过" =>
          model_word approve : ObjectId := ⟨"cn.constitution.art60.approve"⟩ =>
            { explanation := "表决必须针对本次换届的推迟与延任。", value := .term approve }
      , { formalization := fun node =>
          model_phrase root_field threshold : VoteRule :=
            { quorum := none, approvalBase := exceptional.base
              approval := ⟨exceptional.ratio.1, exceptional.ratio.2, exceptional.inclusive⟩ } => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜可以推迟选举，延长本届全国人民代表大会的任期
    | VERB
      | AUX "可以" =>
          model_word allowance : NKind := .permission =>
            { explanation := "通过后的许可，不说明已经执行。", value := .term allowance }
      -- AI 层级原文：动词短语｜推迟选举，延长本届全国人民代表大会的任期
      | VERB
        -- AI 层级原文：动词短语｜推迟选举
        | VERB
          | VERB "推迟" =>
              model_word deferElection : ObjectId := ⟨"cn.constitution.art60.deferElection"⟩ =>
                { explanation := "对象为选举，不是大会会议。", value := .term deferElection }
          | NOUN "选举" =>
              use_term presiding.electionTerm =>
                model_word deferred : ObjectId := exceptional.election =>
                  { explanation := "前述同一次选举。", value := .term deferred }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜延长本届全国人民代表大会的任期
        | VERB .conj
          | VERB "延长" =>
              model_word extend : ObjectId := ⟨"cn.constitution.art60.extend"⟩ =>
                { explanation := "延长本届任期，不能推出下届任期变更。", value := .term extend }
          -- AI 层级原文：名词短语｜本届全国人民代表大会的任期
          | NOUN
            -- AI 层级原文：名词短语·修饰｜本届全国人民代表大会的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜本届全国人民代表大会
              | NOUN
                | DET "本届" =>
                    model_word current : ObjectId := ⟨"cn.constitution.art60.current"⟩ =>
                      { explanation := "指向本届全国人大。", value := .term current }
                | PROPN "全国人民代表大会" =>
                    use_term powerOrgans.npcTerm =>
                      model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                        { explanation := "本条任期及换届所涉的全国人大。", value := .term congress }
              | PART "的",
                { explanation := "限定任期所属。", value := .term exceptional.current }
            | NOUN "任期" =>
                use_term termLength.tenureTerm =>
                  model_word tenure : ObjectId := termLength.tenure =>
                    { explanation := "本届任期，不推断延长的具体长度。", value := .term tenure }
      , { formalization := fun node =>
          model_phrase root_field authorization :
            (NKind × CnLaw.Objects.ObjectRef × VoteRule × (ObjectId × ObjectId) ×
              (ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId)) :=
            (exceptional.allowance, exceptional.committee, exceptional.threshold,
              (exceptional.deferElection, exceptional.deferred),
              (exceptional.extend, exceptional.current, exceptional.congress, exceptional.tenure)) =>
          model_phrase permissionAt :=
            (fun (event : ObjectId)
                (blocked : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (ballot : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → (ObjectId × ObjectId) →
                  (ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId) → Option Tally) =>
              let (mode, actor, rule, delay, extension) := authorization
              let obstacle := blocked event emergency prevent election
              let vote : FactStatus :=
                match ballot event actor members approve delay extension with
                | some t =>
                  if t.excluded != 0 then .undetermined else
                  match evaluateVote rule t with
                  | some .approved => .established
                  | some .rejected => .negated
                  | _ => .undetermined
                | none => .undetermined
              (mode, obstacle.and vote)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。
  | S recovery source 60 "2"
    -- AI 层级原文：介词短语·修饰｜在非常情况结束后一年内
    | ADP .adjunction
      | ADP "在",
        { explanation := "以非常情况结束后的期间为限。", value := .term recovery.years }
      -- AI 层级原文：名词短语｜非常情况结束后一年内
      | NOUN
        -- AI 层级原文：名词短语｜非常情况结束后
        | NOUN
          -- AI 层级原文：动词短语｜非常情况结束
          | VERB
            | NOUN "非常情况" =>
                use_term exceptional.emergencyTerm =>
                  model_word emergency : ObjectId := exceptional.emergency =>
                    { explanation := "回指导致不能选举的非常情况。", value := .term emergency }
            | VERB "结束" =>
                model_word ended : ObjectId := ⟨"cn.constitution.art60.ended"⟩ =>
                  { explanation := "结束日为后续期限锚点。", value := .term ended }
          | NOUN "后",
            { explanation := "不计结束当天。", value := .term recovery.ended }
        -- AI 层级原文：名词短语｜一年
        | NOUN
          | NUM "一" =>
              model_word years : Nat := 1 =>
                { explanation := "结束后一年。", value := .term years }
          | NOUN "年" =>
              model_word year : CnLaw.Semantics.ComparisonConditions.Unit := termLength.year =>
                { explanation := "公历年，与通常届期的单位相同。", value := .term year }
        | NOUN "内",
          { explanation := "含末日。", value := .term recovery.years }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜必须完成下届全国人民代表大会代表的选举
    | VERB
      | AUX "必须" =>
          model_word obligation : NKind := .duty =>
            { explanation := "按本款前句承接常委会的完成义务。", value := .term obligation }
      | VERB "完成" =>
          model_word complete : ObjectId := ordinary.complete =>
            { explanation := "仍须完成选举，区别于许可推迟。", value := .term complete }
      -- AI 层级原文：名词短语｜下届全国人民代表大会代表的选举
      | NOUN
        -- AI 层级原文：名词短语·修饰｜下届全国人民代表大会代表的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜下届全国人民代表大会代表
          | NOUN
            | NOUN "下届" .nmod =>
                model_word nextTerm : ObjectId := ordinary.nextTerm =>
                  { explanation := "指向下届，区别于延长任期的本届。", value := .term nextTerm }
            -- AI 层级原文：名词短语｜全国人民代表大会代表
            | NOUN
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model_word nextCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "下届的全国人大。", value := .term nextCongress }
              | NOUN "代表" =>
                  use_term composition.deputyTerm =>
                    model_word deputy : ObjectId := composition.deputy =>
                      { explanation := "沿用第五十九条的代表身份。", value := .term deputy }
          | PART "的",
            { explanation := "限定选举对象。", value := .term recovery.deputy }
        | NOUN "选举" =>
            use_term presiding.electionTerm =>
              model_word election : ObjectId := presiding.election =>
                { explanation := "第五十九条的全国人大代表选举。", value := .term election }
      , { formalization := fun node =>
          model_phrase root_field deadline :
            (CnLaw.Objects.ObjectRef × NKind × ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × Nat) :=
            (ordinary.committee, recovery.obligation, recovery.complete, recovery.nextTerm,
              recovery.nextCongress, recovery.deputy, recovery.election, recovery.years) =>
          model_phrase timely :=
            (fun (event : ObjectId)
                (endDate : ObjectId → ObjectId → ObjectId → Option Ymd)
                (record : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option Ymd) => do
              let (actor, _, act, next, body, role, target, limit) := deadline
              let last ← endDate event emergency ended
              let date ← record event actor act next body role target
              let cutoff ← last.addYearsClamped? limit
              guard date.valid
              return last.lt date && date.le cutoff) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLawNational.N.Constitution.S001.Part001
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressTerm
private def sentences := article60.reviewProjection.sentences
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6

open CnLaw.TimePeriod (Ymd)
open CnLaw.VotingThreshold
open CnLaw.Semantics.OrganizationAuthority
open CnLawNational.N.Constitution.S001
open CnLaw.Semantics.Constitution.CongressComposition
private def national60 := i_130.rules ++ i_131.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national60.map (·.quote)
#guard sentences.all fun row =>
  let p := row.source.provision
  let rows := sentences.filter (·.source.provision.edition == p.edition)
  let parts := rows.flatMap fun r => r.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  rows.map (·.source.provision.paragraph) == ["1","2","2","2"] &&
    parts.contains ["全国人民代表大会每届","任期五年","。"] &&
    parts.contains ["全国人民代表大会任期届满的两个月以前","，","全国人民代表大会常务委员会",
      "必须完成下届全国人民代表大会代表的选举","。"] &&
    parts.contains ["不能进行选举的","非常情况"] &&
    parts.contains ["由全国人民代表大会常务委员会","以全体组成人员的三分之二以上的多数","通过"] &&
    parts.contains ["全体组成人员的","三分之二以上的","多数"] &&
    parts.contains ["全体组成人员","的"] && parts.contains ["全体","组成人员"] &&
    parts.contains ["三分之二以上","的"] && parts.contains ["三分之二","以上"] &&
    parts.contains ["本届","全国人民代表大会"] && parts.contains ["本届全国人民代表大会的","任期"] &&
    parts.contains ["不能","进行","选举"] && parts.contains ["非常情况","结束"] &&
    parts.contains ["可以","推迟选举，延长本届全国人民代表大会的任期"] &&
    parts.contains ["推迟选举","，","延长本届全国人民代表大会的任期"] &&
    parts.contains ["在非常情况结束后一年内","，","必须完成下届全国人民代表大会代表的选举","。"] &&
    parts.count ["下届","全国人民代表大会代表"] == 2
#guard termLength.model.expected.duration ==
  (.organization npcOrgId,.universal,⟨"cn.constitution.art60.tenure"⟩,Congress.ordinaryTermYears,.calendarYear)
#guard i_130.rules.all fun r =>
  Congress.congressTermQuantityProjection.decode r.what == some [(termLength.years,termLength.year)] &&
    Congress.congressTermOrganProjection.decode r.who == some [npcOrgId]
-- 快照对非常情况的结构化条件未列全体分母及表决门槛。只核对其实际记载。
#guard i_131.rules[1]?.any fun r =>
  r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "可以推迟选举，延长本届全国人民代表大会的任期" &&
    r.cond == ["遇到不能进行选举的非常情况"] && r.amt == ""

private def event60 : ObjectId := ⟨"election-cycle"⟩
private def meeting60 : ObjectId := ⟨"third-session"⟩
private def completion60 (key : ObjectId) (date : Ymd)
    (ev : ObjectId) (actor : CnLaw.Objects.ObjectRef) (act next : ObjectId) (office : CnLaw.Objects.ObjectRef) (role subject : ObjectId) :=
  if ev == key && actor == .organization npcscOrgId && act == ⟨"cn.constitution.art60.complete"⟩ &&
      next == ⟨"cn.constitution.art60.nextTerm"⟩ && office == .organization npcOrgId &&
      role == composition.deputy && subject == presiding.election then some date else none
private def expiry60 (date : Ymd) (ev : ObjectId) (body : CnLaw.Objects.ObjectRef) (tenure endpoint : ObjectId) :=
  if ev == event60 && body == .organization npcOrgId && tenure == termLength.tenure &&
      endpoint == ⟨"cn.constitution.art60.expiry"⟩ then some date else none
private def end60 (date : Ymd) (ev issue endpoint : ObjectId) :=
  if ev == event60 && issue == ⟨"cn.constitution.art60.emergency"⟩ &&
      endpoint == ⟨"cn.constitution.art60.ended"⟩ then some date else none
#guard ordinary.obligation == .duty && recovery.obligation == .duty && recovery.year == .calendarYear
#guard ordinary.months == 2 && recovery.years == 1
#guard [((⟨2024,4,30⟩ : Ymd),(⟨2024,2,29⟩ : Ymd),some true),
    (⟨2024,4,30⟩,⟨2024,3,1⟩,some false),(⟨2023,4,30⟩,⟨2023,2,28⟩,some true),
    (⟨2023,4,31⟩,⟨2023,2,28⟩,none),(⟨2023,4,30⟩,⟨2023,2,29⟩,none)].all fun (last,date,answer) =>
  ordinary.timely event60 (expiry60 last) (completion60 event60 date) == answer &&
    Congress.ordinaryElectionTimely last date == answer &&
    (ordinary.timely event60 (expiry60 last) (completion60 meeting60 date)).isNone
#guard [((⟨2024,2,29⟩ : Ymd),some false),(⟨2024,3,1⟩,some true),(⟨2025,2,28⟩,some true),
  (⟨2025,3,1⟩,some false),(⟨2025,2,29⟩,none)].all fun (date,answer) =>
  let last : Ymd := ⟨2024,2,29⟩
  recovery.timely event60 (end60 last) (completion60 event60 date) == answer &&
    Congress.electionAfterEmergency last date == answer &&
    (recovery.timely event60 (end60 last) (completion60 meeting60 date)).isNone &&
    (recovery.timely event60 (fun _ _ _ => none) (completion60 event60 date)).isNone

private def blocked60 (key : ObjectId) (s : FactStatus) (ev issue condition target : ObjectId) :=
  if ev == key && issue == ⟨"cn.constitution.art60.emergency"⟩ &&
      condition == ⟨"cn.constitution.art60.prevent"⟩ && target == presiding.election then s
  else .undetermined
private def ballot60 (key : ObjectId) (actor : OrgId) (t : Tally)
    (ev : ObjectId) (who : CnLaw.Objects.ObjectRef) (members vote : ObjectId)
    (delay : ObjectId × ObjectId) (extension : ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId) :=
  if ev == key && who == .organization actor && members == ⟨"cn.constitution.art60.members"⟩ &&
      vote == ⟨"cn.constitution.art60.approve"⟩ &&
      delay == (⟨"cn.constitution.art60.deferElection"⟩,presiding.election) &&
      extension == (⟨"cn.constitution.art60.extend"⟩,⟨"cn.constitution.art60.current"⟩,
        .organization npcOrgId,termLength.tenure)
  then some t else none
private def tally60 (yes : Nat) : Tally := {total := 30, present := 24, yes}
private def decide60 := exceptional.permissionAt event60 (blocked60 event60 .established)
#guard exceptional.threshold.approval == atLeastTwoThirds &&
  exceptional.threshold.approvalBase == .totalEligible && exceptional.threshold.quorum.isNone
#guard (List.range 25).all fun yes =>
  let pass := yes >= 20
  decide60 (ballot60 event60 npcscOrgId (tally60 yes)) ==
      (.permission, if pass then .established else .negated) &&
    Congress.mayExtendTerm npcscOrgId true yes 30 == decide pass
#guard [tally60 25, {total := 0,present := 0,yes := 0},
  {total := 30,present := 31,yes := 20}, {tally60 19 with excluded := 2}].all fun t =>
    decide60 (ballot60 event60 npcscOrgId t) == (.permission,.undetermined)
#guard [npcOrgId,stateCouncilOrgId].all fun who =>
  decide60 (ballot60 event60 who (tally60 20)) == (.permission,.undetermined)
#guard exceptional.permissionAt event60 (blocked60 event60 .negated)
  (ballot60 event60 npcscOrgId (tally60 20)) == (.permission,.negated)
#guard exceptional.permissionAt event60 (blocked60 meeting60 .established)
  (ballot60 event60 npcscOrgId (tally60 20)) == (.permission,.undetermined)
-- 推迟本届第三次会议与推迟换届选举不同。下列票数仅用于假设的错事件测试。
#guard decide60 (ballot60 meeting60 npcscOrgId (tally60 20)) == (.permission,.undetermined)
#guard decide60 (fun _ _ _ _ _ _ => none) == (.permission,.undetermined)
CNLAW-END-TESTS -/
