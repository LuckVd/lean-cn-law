import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»

/-!
# 宪法第二章：科学文化自由与对创造性工作的鼓励和帮助

前句的活动自由不以证明工作有益于人民为前提。后句的「有益于人民」
限定创造性工作，不是对公民本人的附加分类。「鼓励」与「帮助」均
须输出；相关领域及有益性、创造性必须对应同一公民的同一工作。
-/
namespace CnLaw.Semantics.Constitution.CreativeFreedom

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.ScienceAndTechnology
open CnLaw.Semantics.Constitution.CultureAndHeritage






formalized_article article47
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有进行科学研究、文学艺术创作和其他文化活动的自由。
  | S culturalFreedoms source 47 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "按我国公民身份核对。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。", value := .term citizen }
    -- AI 层级原文：动词短语｜有进行科学研究、文学艺术创作和其他文化活动的自由
    | VERB
      | VERB "有" =>
          model_word has : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "公民具备本句自由；不另要求取得鼓励帮助。", value := .term has }
      -- AI 层级原文：名词短语｜进行科学研究、文学艺术创作和其他文化活动的自由
      | NOUN
        -- AI 层级原文：动词短语·修饰｜进行科学研究、文学艺术创作和其他文化活动的
        | VERB .adjunction
          | VERB "进行" =>
              model_word undertake : ObjectId := ⟨"cn.constitution.art47.undertake"⟩ =>
                { explanation := "涵盖分别列出的活动，不等同于活动已经发生。", value := .term undertake }
          -- AI 层级原文：名词短语｜科学研究、文学艺术创作和其他文化活动
          | NOUN collect_selected activities
            -- AI 层级原文：名词短语｜科学研究
            | NOUN
              | NOUN "科学",

                { explanation := "沿用第二十条的科学领域。", value := .term scienceAndTechnology.science }
              | NOUN "研究" =>
                  model_word research : ObjectId := scienceAndTechnology.research =>
                    { explanation := "研究不同于其结果；这里保护进行研究的自由。", value := .term research }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜文学艺术创作
            | NOUN .conj
              -- AI 层级原文：名词短语·修饰｜文学艺术
              | NOUN .adjunction
                | NOUN "文学",
                  { explanation := "与艺术共用创作中心语。", value := .term developCulture.literature }
                | NOUN "艺术" .conj,
                  { explanation := "与文学并列。", value := .term developCulture.art }
              | NOUN "创作" =>
                  model_word creation : ObjectId := ⟨"cn.constitution.art47.creation"⟩ =>
                    { explanation := "文学艺术创作是单列的自由。", value := .term creation }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "三类活动并列。", value := .term culturalFreedoms.activities }
            -- AI 层级原文：名词短语｜其他文化活动
            | NOUN .conj
              | DET "其他",
                { explanation := "限定开放项。", value := .term culturalFreedoms.otherCulturalActivity }
              -- AI 层级原文：名词短语｜文化活动
              | NOUN
                | NOUN "文化",
                  { explanation := "限定剩余活动是文化活动。", value := .term developCulture.culturalDomain }
                | NOUN "活动" =>
                    model_word otherCulturalActivity : ObjectId := ⟨"cn.constitution.art47.otherCulturalActivity"⟩ =>
                      { explanation := "需要有关活动属于文化活动的证据；不因开放列举无限扩张。", value := .term otherCulturalActivity }
          | PART "的",
            { explanation := "三类活动均属自由范围。", value := .term culturalFreedoms.freedom }
        | NOUN "自由" =>
            model_word freedom : NKind := .right =>
              { explanation := "确认三类活动自由，不附后句的有益性要求。", value := .term freedom }
      , { formalization := fun node =>
          model_phrase root_field freedomRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, status) => culturalFreedoms.has scope (status culturalFreedoms.citizen)
              blocked := fun _ => .negated
              effect := (culturalFreedoms.freedom, culturalFreedoms.activities) } =>
          model_phrase freedomAt :=
            (fun (person event : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → FactStatus)
                (participation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let applies := freedomRule.activeStatus (scope, identity person country)
              freedomRule.effect.2.map fun activity =>
                (activity, applies, participation event person undertake activity)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作，给以鼓励和帮助。
  | S encourageCreativeWork source 47 "1"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term state }
    -- AI 层级原文：介词短语·修饰｜对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作
    | ADP .adjunction
      | ADP "对于",
        { explanation := "指向符合两项修饰的工作。", value := .term encourageCreativeWork.work }
      -- AI 层级原文：名词短语｜从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作
      | NOUN
        -- AI 层级原文：名词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的公民的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜从事教育、科学、技术、文学、艺术和其他文化事业的公民
          | NOUN
            -- AI 层级原文：动词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的
            | VERB .adjunction
              | VERB "从事" =>
                  model_word engaged : ObjectId := ⟨"cn.constitution.art47.engaged"⟩ =>
                    { explanation := "须是该公民从事所列或有据的其他文化事业。", value := .term engaged }
              -- AI 层级原文：名词短语｜教育、科学、技术、文学、艺术和其他文化事业
              | NOUN collect_selected fields
                | NOUN "教育" =>
                    model_word education : ObjectId := developEducation.educationDomain =>
                      { explanation := "教育作为从事领域，非验证教育资格。", value := .term education }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model_word science : ObjectId := scienceAndTechnology.science =>
                      { explanation := "科学作为从事领域。", value := .term science }
                | PUNCT "、"
                | NOUN "技术" .conj =>
                    model_word technology : ObjectId := scienceAndTechnology.technicalCharacter =>
                      { explanation := "技术作为从事领域。", value := .term technology }
                | PUNCT "、"
                | NOUN "文学" .conj =>
                    model_word literature : ObjectId := developCulture.literature =>
                      { explanation := "文学作为从事领域。", value := .term literature }
                | PUNCT "、"
                | NOUN "艺术" .conj =>
                    model_word art : ObjectId := developCulture.art =>
                      { explanation := "艺术作为从事领域。", value := .term art }
                | CCONJ "和" =>
                    ClauseTree.word { explanation := "从事领域并列。", value := .term encourageCreativeWork.fields }
                -- AI 层级原文：名词短语｜其他文化事业
                | NOUN .conj
                  | DET "其他",
                    { explanation := "限定开放事业范围。", value := .term encourageCreativeWork.otherUndertaking }
                  -- AI 层级原文：名词短语｜文化事业
                  | NOUN
                    | NOUN "文化",
                      { explanation := "限定剩余事业范围是文化。", value := .term developCulture.culturalDomain }
                    | NOUN "事业" =>
                        model_word otherUndertaking : ObjectId := ⟨"cn.constitution.art47.otherUndertaking"⟩ =>
                          { explanation := "其他文化事业须另有适用证据，不限于前列五项。",
                            value := .term otherUndertaking }
                    , { formalization := fun node => use_term publicManagement.culturalAffairs => node }
              | PART "的",
                { explanation := "从事所列事业的公民。", value := .term encourageCreativeWork.holder }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word holder : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。", value := .term holder }
          | PART "的",
            { explanation := "工作归属于该公民。", value := .term encourageCreativeWork.work }
        -- AI 层级原文：名词短语｜有益于人民的创造性工作
        | NOUN
          -- AI 层级原文：动词短语·修饰｜有益于人民的
          | VERB .adjunction
            | VERB "有益" =>
                model_word benefit : ObjectId := ⟨"cn.constitution.art47.benefit"⟩ =>
                  { explanation := "所问的创造性工作有益于人民，不是公民本人的身份。", value := .term benefit }
            -- AI 层级原文：介词短语·修饰｜于人民
            | ADP .adjunction
              | ADP "于",
                { explanation := "有益关系的受益方。", value := .term encourageCreativeWork.people }
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word people : ObjectId := popularSovereignty.holder =>
                      { explanation := "有益关系的受益方。", value := .term people }
            | PART "的",
              { explanation := "有益于人民限定工作。", value := .term encourageCreativeWork.work }
          -- AI 层级原文：名词短语｜创造性工作
          | NOUN
            | ADJ "创造性" =>
                model_word creative : ObjectId := ⟨"cn.constitution.art47.creative"⟩ =>
                  { explanation := "须核同一工作的创造性。", value := .term creative }
            | NOUN "工作" =>
                model_word work : ObjectId := ⟨"cn.constitution.art47.work"⟩ =>
                  { explanation := "鼓励和帮助的对象是同一工作。", value := .term work }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜给以鼓励和帮助
    | VERB
      | VERB "给以" =>
          model_word support : NKind := .duty =>
            { explanation := "两项国家措施共享对象与条件。", value := .term support }
      -- AI 层级原文：名词短语｜鼓励和帮助
      | NOUN collect_selected measures
        | NOUN "鼓励" =>
            model_word encouragement : ObjectId := ⟨"cn.constitution.art47.encouragement"⟩ =>
              { explanation := "给予鼓励，不自动认定某一奖项。", value := .term encouragement }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "鼓励和帮助分项核对。", value := .term encourageCreativeWork.measures }
        | NOUN "帮助" .conj =>
            model_word assistance : ObjectId := ⟨"cn.constitution.art47.assistance"⟩ =>
              { explanation := "给予帮助，不推定某一金额或拨付。", value := .term assistance }
      , { formalization := fun node =>
          model_phrase root_field supportRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus) × (ObjectId → FactStatus) × (ObjectId → ObjectId → FactStatus)) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor, status, engaged, benefit) =>
                let area := FactStatus.any (encourageCreativeWork.fields.map engaged)



                scope.and ((actor encourageCreativeWork.state).and ((status encourageCreativeWork.holder).and
                  (area.and ((status encourageCreativeWork.creative).and
                    (benefit encourageCreativeWork.benefit encourageCreativeWork.people)))))
              blocked := fun _ => .negated
              effect := (encourageCreativeWork.support, encourageCreativeWork.work,
                encourageCreativeWork.measures) } =>
          model_phrase supportFor :
            ({Key : Type} → Key → FactStatus → (ObjectId → FactStatus) →
              (Key → ObjectId → FactStatus) →
              (Key → ObjectId → FactStatus) →
              (Key → ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun key scope actor status area benefit =>
              supportRule.activeStatus (scope, actor, status key, area key, benefit key)) =>
          model_phrase supportAt :=
            (fun (person project : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (author : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (participates : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (useful : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (performed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := supportFor (person, project) scope actor
                (fun (p, w) => author p w work)
                (fun (p, w) => participates p w engaged)
                (fun (p, w) => useful p w)
              supportRule.effect.2.2.map fun measure =>
                (measure, due, performed person project state measure)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CreativeFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«047-CreativeFreedom»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CreativeFreedom
private def sentences := article47.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_110.rules
private def freedom := culturalFreedoms.model.expected.freedomRule
private def support := encourageCreativeWork.model.expected.supportRule

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == [freedom.effect.1, support.effect.1]
#guard freedom.effect.2.eraseDups.length == 3
#guard support.effect.2.2.eraseDups.length == 2
#guard support.effect.2.2 == [encourageCreativeWork.encouragement, encourageCreativeWork.assistance]

private def one (x : ObjectId) (s : FactStatus := .established) (y : ObjectId) : FactStatus :=
  if x == y then s else .negated
private def state (id : OrgId) : FactStatus :=
  if id == encourageCreativeWork.state then .established else .negated
private def citizenAndCreative (kind : ObjectId) : FactStatus :=
  if kind == encourageCreativeWork.holder || kind == encourageCreativeWork.creative then .established else .negated
private def supportsBenefit (status : FactStatus) (r beneficiary : ObjectId) : FactStatus :=
  if r == encourageCreativeWork.benefit && beneficiary == encourageCreativeWork.people then status else .negated

#guard freedom.activeStatus (.established, one culturalFreedoms.citizen) == .established
#guard freedom.activeStatus (.established, one culturalFreedoms.citizen .undetermined) == .undetermined
#guard freedom.activeStatus (.established, one encourageCreativeWork.benefit) == .negated

#guard [encourageCreativeWork.education, encourageCreativeWork.science, encourageCreativeWork.technology,
    encourageCreativeWork.literature, encourageCreativeWork.art, encourageCreativeWork.otherUndertaking].all (fun field =>
  support.activeStatus (.established, state, citizenAndCreative, one field, supportsBenefit .established)
    == .established)
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.otherUndertaking .undetermined,
  supportsBenefit .established) == .undetermined
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.education,
  supportsBenefit .undetermined) == .undetermined
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.education,
  supportsBenefit .negated) == .negated
#guard support.activeStatus (.established, state, one encourageCreativeWork.holder, one encourageCreativeWork.education,
  supportsBenefit .established) == .negated

private structure CreativeWorkKey where
  citizen : ObjectId
  work : ObjectId
  deriving DecidableEq

private def key : CreativeWorkKey := ⟨⟨"citizen"⟩, ⟨"work"⟩⟩
private def query (target : CreativeWorkKey) :=
  encourageCreativeWork.supportFor target .established state (fun _ => citizenAndCreative)
    (fun _ => one encourageCreativeWork.education)
    (fun k => supportsBenefit (if k == key then .established else .undetermined))
#guard query key == .established
#guard query { key with work := ⟨"other-work"⟩ } == .undetermined
#guard query { key with citizen := ⟨"other-citizen"⟩ } == .undetermined

private def otherWork : CreativeWorkKey := {key with work := ⟨"unrelated-work"⟩}
private def splitSupport (statusWork areaWork benefitWork : CreativeWorkKey) :=
  encourageCreativeWork.supportFor key .established state
    (fun observed => if observed == statusWork then citizenAndCreative else fun _ => .undetermined)
    (fun observed => if observed == areaWork then one encourageCreativeWork.education
      else fun _ => .undetermined)
    (fun observed => supportsBenefit (if observed == benefitWork then .established else .undetermined))

#guard splitSupport key key key == .established
#guard splitSupport otherWork key key == .undetermined
#guard splitSupport key otherWork key == .undetermined
#guard splitSupport key key otherWork == .undetermined

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家对于")).all fun row =>
  row.tree.constituentSpans.any fun host =>
    spanText row host.span == "有益于人民的创造性工作" &&
    row.tree.constituentSpans.any (fun modifier =>
      spanText row modifier.span == "有益于人民的" && modifier.parent == some host.id)
#print axioms encourageCreativeWork.supportFor
#guard encourageCreativeWork.termEntries.any (fun row => row.spelling == "文化事业" && !row.declaresTerm)

open CnLaw.Semantics.Constitution
open ScienceAndTechnology CultureAndHeritage
#guard sentences.all fun row =>
  let p := row.source.provision
  let same := sentences.filter fun r => r.source.provision.edition == p.edition
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  p.paragraph == "1" && same.length == 2 &&
    if row.source.quotation.startsWith "国家对于" then
      parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的公民的", "有益于人民的创造性工作"] &&
      parts.contains ["有益于人民的", "创造性工作"] && parts.contains ["有益", "于人民", "的"] &&
      parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的", "公民"] &&
      parts.contains ["鼓励", "和", "帮助"]
    else parts.contains ["科学研究", "、", "文学艺术创作", "和", "其他文化活动"] &&
      parts.contains ["文学艺术", "创作"] && parts.contains ["其他", "文化活动"]
#guard encourageCreativeWork.fields == [Education.developEducation.educationDomain,
  scienceAndTechnology.science, scienceAndTechnology.technicalCharacter, developCulture.literature,
  developCulture.art, encourageCreativeWork.otherUndertaking]
#guard freedom.effect.2 == [scienceAndTechnology.research, culturalFreedoms.creation,
  culturalFreedoms.otherCulturalActivity]
#guard culturalFreedoms.freedomAt key.citizen key.work .established
  (fun person country kind => if person == key.citizen && country == GeneralPrinciple.stateNature.subject.id
    then one culturalFreedoms.citizen .established kind else .undetermined)
  (fun event person verb activity => if event == key.work && person == key.citizen &&
    verb == culturalFreedoms.undertake && activity == scienceAndTechnology.research then .established else .undetermined) ==
  [(scienceAndTechnology.research,.established,.established), (culturalFreedoms.creation,.established,.undetermined),
    (culturalFreedoms.otherCulturalActivity,.established,.undetermined)]

private def otherCitizen : CreativeWorkKey := {key with citizen := ⟨"other"⟩}
private def outcomes47 (who fieldWork usefulWork : CreativeWorkKey) (encouraged helped : FactStatus) :=
  encourageCreativeWork.supportAt who.citizen who.work .established state
    (fun person project kind => if person == key.citizen && project == key.work &&
      kind == encourageCreativeWork.work then citizenAndCreative else fun _ => .undetermined)
    (fun person project action => if person == fieldWork.citizen && project == fieldWork.work &&
      action == encourageCreativeWork.engaged then one developCulture.art else fun _ => .undetermined)
    (fun person project => supportsBenefit
      (if person == usefulWork.citizen && project == usefulWork.work then .established else .undetermined))
    (fun person project g action =>
      if person != key.citizen || project != key.work || state g != .established then .undetermined
      else if action == ⟨"cn.constitution.art47.encouragement"⟩ then encouraged
      else if action == ⟨"cn.constitution.art47.assistance"⟩ then helped else .undetermined)

private def facts47 : List FactStatus := [.established,.negated,.undetermined]
open encourageCreativeWork (encouragement assistance)
#guard facts47.all fun a => facts47.all fun b =>
  outcomes47 key key key a b == [(encouragement,.established,a), (assistance,.established,b)]
#guard [otherWork, otherCitizen].all fun other =>
  let missing := [(encouragement, FactStatus.undetermined, FactStatus.undetermined),
    (assistance, FactStatus.undetermined, FactStatus.undetermined)]
  outcomes47 key other key .undetermined .undetermined == missing &&
    outcomes47 key key other .undetermined .undetermined == missing &&
    outcomes47 other other other .established .established == missing
CNLAW-END-TESTS -/
