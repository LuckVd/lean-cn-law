import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Kernel.NumericBounds
import CnLaw.Kernel.VotingThreshold

/-!
# 全国人大会议的召集与主持

临时召集的两条路径按本次会议分别核证。达到条件表示可以召集；
实际召集、召开和选举本次主席团各有事实依据。
-/

namespace CnLaw.Semantics.Constitution.CongressSessions

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.VotingThreshold

formalized_article article61
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。
  | S annual source 61 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会会议
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "本条所称全国人民代表大会。", value := .term congress }
      | NOUN "会议" export_term meetingTerm =>
          model_word meeting : ObjectId := ⟨"cn.constitution.art61.meeting"⟩ =>
            { explanation := "全国人大会议，个案按会议标识查证。", value := .term meeting }
    -- AI 层级原文：动词短语｜每年举行一次
    | VERB
      | ADV "每年" =>
          model_word period : CnLaw.Semantics.ComparisonConditions.Unit := .calendarYear =>
            { explanation := "按年。", value := .term period }
      | VERB "举行" =>
          model_word hold : ObjectId := ⟨"cn.constitution.art61.hold"⟩ =>
            { explanation := "举行会议。", value := .term hold }
      -- AI 层级原文：名词短语｜一次
      | NOUN
        | NUM "一" =>
            model_word count : Nat := 1 =>
              { explanation := "每年一次。", value := .term count }
        | NOUN "次",
          { explanation := "计数单位为次数。", value := .term annual.count }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会召集
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
      | ADP .adjunction
        | ADP "由",
          { explanation := "指明召集机关。", value := .term annual.committee }
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "常委会承担召集或必要性认定。", value := .term committee }
      | VERB "召集" export_term conveneTerm =>
          model_word convene : ObjectId := ⟨"cn.constitution.art61.convene"⟩ =>
            { explanation := "与举行会议分开。", value := .term convene }
      , { formalization := fun node =>
          model_phrase root_field arrangement :
            (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × CnLaw.Semantics.ComparisonConditions.Unit × Nat × CnLaw.Objects.ObjectRef × ObjectId) :=
            (annual.congress, annual.meeting, annual.hold, annual.period, annual.count, annual.committee, annual.convene) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。
  | S extraordinary source 61 "1"
    -- AI 层级原文：动词短语·修饰｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议
    | VERB .adjunction
      | ADV "如果",
        { explanation := "引出两个可独立满足的条件。", value := .term extraordinary.necessity }
      -- AI 层级原文：动词短语｜全国人民代表大会常务委员会认为必要
      | VERB
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "常委会承担召集或必要性认定。", value := .term committee }
        -- AI 层级原文：动词短语｜认为必要
        | VERB
          | VERB "认为",
            { explanation := "常委会的认定。", value := .term extraordinary.necessity }
          | ADJ "必要" =>
              model_word necessity : ObjectId := ⟨"cn.constitution.art61.necessity"⟩ =>
                { explanation := "须认定本次临时会议必要。", value := .term necessity }
      | PUNCT "，"
      | CCONJ "或者" =>
          ClauseTree.word { explanation := "两条路径择一即可。", value := .term extraordinary.proposal }
      -- AI 层级原文：动词短语｜有五分之一以上的全国人民代表大会代表提议
      | VERB .conj
        | VERB "有",
          { explanation := "须有实际提议。", value := .term extraordinary.proposal }
        -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
        | NOUN
          -- AI 层级原文：名词短语·修饰｜五分之一以上的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜五分之一以上
            | NOUN
              | NUM "五分之一" =>
                  model_word ratio : (Nat × Nat) := (1, 5) =>
                    { explanation := "以全体全国人大代表为比例基数。", value := .term ratio }
              | ADV "以上" =>
                  model_word inclusive : ThresholdKind := .atLeast =>
                    { explanation := "包含恰好五分之一。", value := .term inclusive }
            | PART "的",
              { explanation := "比例限定提议代表。", value := .term extraordinary.ratio }
          -- AI 层级原文：名词短语｜全国人民代表大会代表
          | NOUN
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "本条所称全国人民代表大会。", value := .term congress }
            | NOUN "代表" =>
                use_term composition.deputyTerm =>
                  model_word deputy : ObjectId := composition.deputy =>
                    { explanation := "全国人大代表。", value := .term deputy }
        | VERB "提议" =>
            model_word proposal : ObjectId := ⟨"cn.constitution.art61.proposal"⟩ =>
              { explanation := "对象是本次临时会议。", value := .term proposal }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜可以临时召集全国人民代表大会会议
    | VERB
      | AUX "可以" =>
          model_word permissionMode : NKind := .permission =>
            { explanation := "许可召集。", value := .term permissionMode }
      | ADV "临时" .advmod =>
          model_word special : ObjectId := ⟨"cn.constitution.art61.special"⟩ =>
            { explanation := "限定召集类型。", value := .term special }
      | VERB "召集" =>
          use_term annual.conveneTerm =>
            model_word convene : ObjectId := annual.convene =>
              { explanation := "与通常召集行为同类。", value := .term convene }
      -- AI 层级原文：名词短语｜全国人民代表大会会议
      | NOUN
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word body : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "被召集会议所属机关。", value := .term body }
        | NOUN "会议" =>
            use_term annual.meetingTerm =>
              model_word meeting : ObjectId := annual.meeting =>
                { explanation := "全国人大会议，个案按会议标识查证。", value := .term meeting }
      , { formalization := fun node =>
          model_phrase root_field authority :
            (NKind × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × RatioThreshold) :=
            (extraordinary.permissionMode, extraordinary.committee, extraordinary.necessity,
              extraordinary.convene, extraordinary.special, extraordinary.body, extraordinary.meeting,
              extraordinary.proposal, ⟨extraordinary.ratio.1, extraordinary.ratio.2, extraordinary.inclusive⟩) =>
          model_phrase mayConveneAt :=
            (fun (event : ObjectId)
                (necessary : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (proposed : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → Option (Nat × Nat)) =>
              let (mode, chair, need, action, special, body, target, proposal, threshold) := authority
              let byCommittee := necessary event chair need action special target
              let byDeputies := match proposed event body deputy proposal target with
                | some (count, total) =>
                  if total > 0 && count ≤ total then FactStatus.ofBool (threshold.meets count total)
                  else .undetermined
                | none => .undetermined
              (mode, byCommittee.or byDeputies)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜全国人民代表大会举行会议的时候，选举主席团主持会议。
  | S chairing source 61 "2"
    -- AI 层级原文：名词短语·修饰｜全国人民代表大会举行会议的时候
    | NOUN .adjunction
      -- AI 层级原文：动词短语·修饰｜全国人民代表大会举行会议的
      | VERB .adjunction
        -- AI 层级原文：动词短语｜全国人民代表大会举行会议
        | VERB
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "本条所称全国人民代表大会。", value := .term congress }
          | VERB "举行" =>
              model_word hold : ObjectId := annual.hold =>
                { explanation := "本次会议正在举行。", value := .term hold }
          | NOUN "会议" =>
              use_term annual.meetingTerm =>
                model_word meeting : ObjectId := annual.meeting =>
                  { explanation := "全国人大会议，个案按会议标识查证。", value := .term meeting }
        | PART "的",
          { explanation := "时间限制。", value := .term chairing.hold }
      | NOUN "时候",
        { explanation := "在举行本次会议时。", value := .term chairing.hold }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜选举主席团主持会议
    | VERB
      | VERB "选举" =>
          model_word elect : ObjectId := ⟨"cn.constitution.art61.elect"⟩ =>
            { explanation := "须为本次会议选举。", value := .term elect }
      | NOUN "主席团" =>
          model_word presidium : OrgType := ⟨"prc.npc.session_presidium"⟩ =>
            { explanation := "本次会议选出的主席团。", value := .term presidium }
      -- AI 层级原文：动词短语｜主持会议
      | VERB
        | VERB "主持" =>
            model_word chair : ObjectId := ⟨"cn.constitution.art61.chair"⟩ =>
              { explanation := "主持本次会议。", value := .term chair }
        | NOUN "会议" =>
            use_term annual.meetingTerm =>
              model_word chairedMeeting : ObjectId := annual.meeting =>
                { explanation := "全国人大会议，个案按会议标识查证。", value := .term chairedMeeting }
      , { formalization := fun node =>
          model_phrase root_field procedure :
            (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × OrgType × ObjectId × ObjectId × ObjectId) :=
            (chairing.congress, chairing.hold, chairing.elect, chairing.presidium,
              chairing.chair, chairing.meeting, chairing.chairedMeeting) =>
          model_phrase mayChairAt :=
            (fun (event candidate : ObjectId)
                (inSession : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus)
                (elected : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → OrgType → ObjectId → ObjectId → FactStatus) =>
              let (body, hold, elect, group, chair, held, target) := procedure
              (inSession event body hold held).and (elected event candidate body elect group chair target)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressSessions

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLawNational.N.Constitution.S001.Part001
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressSessions
private def sentences := article61.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open CnLaw.Semantics.OrganizationAuthority
open CnLawNational.N.Constitution.S001
open CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution.CongressComposition

#guard (sentences.map (·.source.quotation)).eraseDups == (i_132.rules ++ i_133.rules).map (·.quote)
#guard sentences.all fun row =>
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.quotation.startsWith "如果" then
    q.contains ["如果","全国人民代表大会常务委员会认为必要","，","或者",
      "有五分之一以上的全国人民代表大会代表提议"] &&
    q.contains ["五分之一","以上"] &&
    q.contains ["可以","临时","召集","全国人民代表大会会议"]
  else if row.source.provision.paragraph == "1" then
    q.contains ["全国人民代表大会会议","每年举行一次","，","由全国人民代表大会常务委员会召集","。"] &&
    q.contains ["每年","举行","一次"]
  else
    q.contains ["全国人民代表大会举行会议的时候","，","选举主席团主持会议","。"] &&
    q.contains ["选举","主席团","主持会议"]
#guard annual.model.expected.arrangement ==
  (.organization npcOrgId,⟨"cn.constitution.art61.meeting"⟩,⟨"cn.constitution.art61.hold"⟩,
    .calendarYear,1,.organization npcscOrgId,⟨"cn.constitution.art61.convene"⟩)

private def meeting61 : ObjectId := ⟨"meeting-a"⟩
private def otherMeeting61 : ObjectId := ⟨"meeting-b"⟩
private def amendment64 : ObjectId := ⟨"constitutional-amendment"⟩
private def target61 : ObjectId := ⟨"cn.constitution.art61.meeting"⟩
private def stages61 := [FactStatus.established,.negated,.undetermined]
private def expectedOr61 (a b : FactStatus) :=
  if a == .established || b == .established then FactStatus.established
  else if a == .negated && b == .negated then .negated else .undetermined
private def necessity61 (key : ObjectId) (known : FactStatus)
    (event : ObjectId) (actor : CnLaw.Objects.ObjectRef) (need action special target : ObjectId) :=
  if event == key && actor == .organization npcscOrgId && need == ⟨"cn.constitution.art61.necessity"⟩ &&
    action == ⟨"cn.constitution.art61.convene"⟩ && special == ⟨"cn.constitution.art61.special"⟩ &&
    target == target61 then known else .undetermined
private def proposal61 (key : ObjectId) (record : Option (Nat × Nat))
    (event : ObjectId) (body : CnLaw.Objects.ObjectRef) (role proposal target : ObjectId) :=
  if event == key && body == .organization npcOrgId && role == composition.deputy &&
    proposal == ⟨"cn.constitution.art61.proposal"⟩ && target == target61 then record else none

#guard stages61.all fun need =>
  [(some (2,10),FactStatus.established),(some (1,10),.negated),(none,.undetermined),
    (some (0,0),.undetermined),(some (11,10),.undetermined)].all fun (record, known) =>
      extraordinary.mayConveneAt meeting61 (necessity61 meeting61 need) (proposal61 meeting61 record) ==
        (.permission,expectedOr61 need known)
#guard [otherMeeting61,amendment64].all fun unrelated =>
  extraordinary.mayConveneAt meeting61 (necessity61 meeting61 .negated) (proposal61 unrelated (some (2,10))) ==
    (.permission,.undetermined) &&
  extraordinary.mayConveneAt unrelated (necessity61 unrelated .negated) (proposal61 unrelated (some (2,10))) ==
    (.permission,.established) &&
  extraordinary.mayConveneAt meeting61 (necessity61 unrelated .established) (proposal61 meeting61 (some (1,10))) ==
    (.permission,.undetermined)

private def candidate61 : ObjectId := ⟨"presidium-a"⟩
#guard stages61.all fun session =>
  [meeting61,otherMeeting61].all fun electedFor =>
    chairing.mayChairAt meeting61 candidate61
      (fun ev body hold target =>
        if ev == meeting61 && body == .organization npcOrgId && hold == ⟨"cn.constitution.art61.hold"⟩ &&
          target == target61 then session else .undetermined)
      (fun ev candidate body elect group chair target =>
        if ev == electedFor && candidate == candidate61 && body == .organization npcOrgId &&
          elect == ⟨"cn.constitution.art61.elect"⟩ && group == Congress.presidiumType &&
          chair == ⟨"cn.constitution.art61.chair"⟩ && target == target61
        then .established else .undetermined) ==
    (if electedFor == meeting61 then session else session.and .undetermined)

CNLAW-END-TESTS -/
