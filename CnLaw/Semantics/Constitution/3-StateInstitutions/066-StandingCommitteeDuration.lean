import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 全国人大常委会任期与连续任职限制

任期等长、履职延续、个人连续任职届数须分别核对。届期届满本身不能作为
下届全国人大已经选出新常委会的证据。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeDuration

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article66
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。
  | S duration source 66 "1"
    -- AI 层级原文：动词短语｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同
    | VERB
      -- AI 层级原文：名词短语｜全国人民代表大会常务委员会每届任期
      | NOUN
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word root_field committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "第五十七条所指常委会。", value := .term committee }
        | DET "每届",
          { explanation := "逐届配对比较。", value := .term duration.equalDuration }
        | NOUN "任期",
          { explanation := "常委会当届的任期长度。", value := .term duration.equalDuration }
      -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
      | ADP .adjunction
        | ADP "同" []
        -- AI 层级原文：名词短语｜全国人民代表大会每届任期
        | NOUN
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word root_field congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "对应的同届全国人大。", value := .term congress }
          | DET "每届",
            { explanation := "与常委会同一届次比较。", value := .term duration.equalDuration }
          | NOUN "任期",
            { explanation := "全国人大对应届次的任期长度。", value := .term duration.equalDuration }
      | ADJ "相同" =>
          model_word root_field equalDuration : (Nat → Nat → Bool) := (· == ·) =>
            { explanation := "用同一口径核对两届任期长度的相等关系。", value := .term equalDuration }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜它行使职权到下届全国人民代表大会选出新的常务委员会为止
    | VERB
      | PRON "它",
        { explanation := "回指本届常委会。", value := .term duration.committee }
      | VERB "行使",
        { explanation := "本届常委会继续履职，截止条件另核。", value := .term duration.continuesAt }
      | NOUN "职权",
        { explanation := "延续的是现有职权范围。", value := .term duration.continuesAt }
      -- AI 层级原文：介词短语·修饰｜到下届全国人民代表大会选出新的常务委员会为止
      | ADP .adjunction
        | ADP "到" []
        -- AI 层级原文：动词短语｜下届全国人民代表大会选出新的常务委员会
        | VERB
          -- AI 层级原文：名词短语｜下届全国人民代表大会
          | NOUN
            | ADJ "下届",
              { explanation := "选举机关是下届全国人大，须核对应届次。", value := .term duration.continuesAt }
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word root_field successorElector : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "选出新常委会的机关。", value := .term successorElector }
          | VERB "选出" =>
              model_word root_field completion : (FactStatus → FactStatus) := FactStatus.not =>
                { explanation := "选出新常委会时原常委会的履职延续结束；缺证时继续待定。",
                  value := .term completion }
          -- AI 层级原文：名词短语｜新的常务委员会
          | NOUN
            -- AI 层级原文：形容词短语·修饰｜新的
            | ADJ .adjunction
              | ADJ "新",
                { explanation := "新、旧常委会属同一制度机关的不同届次。", value := .term duration.continuesAt }
              | PART "的" []
            | NOUN "常务委员会" =>
                use_term standing.npcscTerm =>
                  model_word root_field electedBody : CnLaw.Objects.ObjectRef := standing.committee =>
                    { explanation := "这一选举的目标是新一届全国人大常委会。", value := .term electedBody }
        | PART "为止" []
      , { formalization := fun node =>
          model_phrase root_field continuesAt :
              (ObjectId → ObjectId → ObjectId → ObjectId →
                (ObjectId → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef → FactStatus) →
                FactStatus) :=
            (fun event outgoing incomingCongress incomingCommittee observed =>
              if outgoing == incomingCommittee then .undetermined
              else duration.completion
                (observed event outgoing incomingCongress duration.successorElector
                  incomingCommittee duration.electedBody)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜委员长、副委员长连续任职不得超过两届。
  | S consecutiveTenure source 66 "2"
    -- AI 层级原文：名词短语｜委员长、副委员长
    | NOUN collect_selected chairOffices
      | NOUN "委员长" =>
          use_term offices.chairTerm =>
            model_word chair : ObjectId := offices.chair =>
              { explanation := "常委会委员长适用连续任职限制。", value := .term chair }
      | PUNCT "、" []
      | NOUN "副委员长" .conj =>
          use_term offices.viceChairTerm =>
            model_word viceChair : ObjectId := offices.viceChair =>
              { explanation := "同一连续任职限制也适用于常委会副委员长。", value := .term viceChair }
    -- AI 层级原文：动词短语｜连续任职不得超过两届
    | VERB
      -- AI 层级原文：动词短语·修饰｜连续任职
      | VERB .adjunction
        | ADJ "连续",
          { explanation := "须统计连续届数；累计但不连续的届数不能代入。", value := .term consecutiveTenure.withinLimitAt }
        | VERB "任职",
          { explanation := "核查实际任职，并限定到被查询的人和职务。", value := .term consecutiveTenure.withinLimitAt }
      | AUX "不得" =>
          model_word root_field prohibition : NKind := .prohibition =>
            { explanation := "有超过法定届数的禁止。", value := .term prohibition }
      | VERB "超过" =>
          model_word root_field exceeds : (Nat → Nat → Bool) := (· > ·) =>
            { explanation := "恰为两届不超过上限。", value := .term exceeds }
      | NUM "两" =>
          model_word root_field limit : Nat := 2 =>
            { explanation := "连续任职上限为两届。", value := .term limit }
      | NOUN "届",
        { explanation := "计量的是连续任职届数。", value := .term consecutiveTenure.limit }
      , { formalization := fun node =>
          model_phrase root_field withinLimitAt :
              (ObjectId → ObjectId → (ObjectId → ObjectId → Option Nat) → Option FactStatus) :=
            (fun person office known =>
              if consecutiveTenure.chairOffices.contains office then
                some ((known person office).elim .undetermined
                  (fun count => FactStatus.ofBool
                    (!consecutiveTenure.exceeds count consecutiveTenure.limit)))
              else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeDuration

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«066-StandingCommitteeDuration»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.StandingCommitteeDuration
open CnLawNational.N.Constitution.S001

private def rows := article66.reviewProjection.sentences
#guard rows.length == 12
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6

-- The independent extraction combines term equality and transition in one record.
-- It supplies each paragraph's quotation and the second paragraph's explicit cap.
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).all fun row =>
  let item := if row.source.provision.paragraph == "1" then i_146 else i_147
  match item.rules with
  | [rule] => rule.quote == row.source.quotation && item.loc.valid &&
    item.loc.sec.articleId == .ordinary 66 && item.loc.path == row.source.provision.paragraph
  | _ => false
#guard i_147.rules.any (·.kind == .prohibition) &&
  consecutiveTenure.prohibition == .prohibition && consecutiveTenure.limit == 2

#guard duration.equalDuration 6 6 && !duration.equalDuration 5 6

private def election : ObjectId := ⟨"successor election"⟩
private def outgoing : ObjectId := ⟨"outgoing standing committee"⟩
private def incomingCongress : ObjectId := ⟨"next congress"⟩
private def incomingCommittee : ObjectId := ⟨"new standing committee"⟩

#guard [FactStatus.established, .negated, .undetermined].all fun evidence =>
  let observed := fun (event old congress : ObjectId) (actor : CnLaw.Objects.ObjectRef)
      (committee : ObjectId) (target : CnLaw.Objects.ObjectRef) =>
    if event == election && old == outgoing && congress == incomingCongress &&
       committee == incomingCommittee &&
       actor == CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npc &&
       target == CnLaw.Semantics.Constitution.CongressStatus.standing.committee
    then evidence else .undetermined
  let run := duration.continuesAt
  run election outgoing incomingCongress incomingCommittee observed == evidence.not &&
  run outgoing election incomingCongress incomingCommittee observed == .undetermined &&
  run election outgoing incomingCommittee incomingCongress observed == .undetermined &&
  run election outgoing incomingCongress outgoing observed == .undetermined

#guard [offices.chair, offices.viceChair].all fun office =>
  let person : ObjectId := ⟨"person with consecutive terms"⟩
  let run := consecutiveTenure.withinLimitAt
  let witnessed := fun count subject role =>
    if subject == person && role == office then some count else none
  run person office (witnessed 2) == some .established &&
  run person office (witnessed 3) == some .negated &&
  run person office (fun _ _ => none) == some .undetermined &&
  run incomingCommittee office (witnessed 3) == some .undetermined &&
  run person offices.ordinaryMember (fun _ _ => some 3) == none

CNLAW-END-TESTS -/
