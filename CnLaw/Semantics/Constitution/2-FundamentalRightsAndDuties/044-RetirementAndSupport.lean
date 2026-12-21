import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»

/-!
# 宪法第二章：退休制度和退休人员的生活保障

首句规定国家依法实行特定人员的退休制度；不直接确定退休年龄、
办理结果或待遇数额。第二句确认退休人员生活受国家和社会保障，
不把首句工作单位类型额外设为第二句的适用前提。
-/
namespace CnLaw.Semantics.Constitution.RetirementAndSupport

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CivicSupervision
open CnLaw.Semantics.Constitution.RestAndLeave

formalized_article article44
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度。
  | S implementRetirement source 44 "1"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "实行退休制度的国家职责，不指定由哪一机关办理。", value := .term state }
    -- AI 层级原文：动词短语｜依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction .advmod
        | ADP "依照" =>
            model_word accordingTo : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence statute basis => evidence statute basis) =>
              { explanation := "把法律及其具体依据接到实行退休制度的条件；存在职责不证明已办妥退休。",
                value := .term accordingTo }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm =>
                model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
                  { explanation := "退休制度的具体条件和程序由法律规定。", value := .term law }
          | VERB "规定" =>
              model_word legalBasis : ObjectId := ⟨"cn.constitution.art44.legalBasis"⟩ =>
                { explanation := "核对本次实行的制度是否有对应法律依据。", value := .term legalBasis }
      | VERB "实行" =>
          model_word implementationModality : NKind := .duty =>
            { explanation := "国家有依法实行制度的职责，不能直接视为已经办妥退休。",
              value := .term implementationModality }
      -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员的退休制度
      | NOUN
        -- AI 层级原文：名词短语·修饰｜企业事业组织的职工和国家机关工作人员的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员
          | NOUN
            -- AI 层级原文：名词短语｜企业事业组织的职工
            | NOUN
              -- AI 层级原文：名词短语·修饰｜企业事业组织的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜企业事业组织
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜企业事业
                  | NOUN .adjunction collect_selected employerKinds
                    | NOUN "企业" =>
                        model_word enterprise : ObjectId := ⟨"cn.constitution.art44.enterprise"⟩ =>
                          { explanation := "没有「国有」限定；须核有关职工是否属于企业组织。",
                            value := .term enterprise }
                    | NOUN "事业" .conj =>
                        model_word institution : ObjectId := ⟨"cn.constitution.art44.publicServiceInstitution"⟩ =>
                          { explanation := "事业组织与企业组织并列，不要求同时具有双重任职。",
                            value := .term institution }
                  | NOUN "组织" =>
                      model_word organizationalScope : ObjectId := ⟨"cn.constitution.art44.employingOrganization"⟩ =>
                        { explanation := "企业与事业共用组织中心语。", value := .term organizationalScope }
                | PART "的",
                  { explanation := "两类组织共用职工这一中心词。", value := .term implementRetirement.organizationalScope }
              | NOUN "职工" =>
                  model_word employees : ObjectId := supportRest.employee =>
                    { explanation := "职工须属于该类组织；与国家机关工作人员分列。",
                      value := .term employees }
            | CCONJ "和",
              { explanation := "职工与机关工作人员都列入制度范围。", value := .term implementRetirement.retirementSystem }
            -- AI 层级原文：名词短语｜国家机关工作人员
            | NOUN .conj
              | NOUN "国家机关" =>
                  model_word stateOrgan : ObjectId := oversight.criticizedOrgan =>
                    { explanation := "限定工作人员所在机关。", value := .term stateOrgan }
              | NOUN "工作人员" =>
                  model_word officials : ObjectId := oversight.criticizedOfficial =>
                    { explanation := "核受雇或任职于国家机关，不以职工分支同行为前提。",
                      value := .term officials }
          | PART "的",
            { explanation := "退休制度覆盖前列两类人员。", value := .term implementRetirement.retirementSystem }
        -- AI 层级原文：名词短语｜退休制度
        | NOUN export_term retirementSystemTerm
          | VERB "退休" =>
              model_word root_field retirement : ObjectId := ⟨"cn.constitution.art44.retirement"⟩ =>
                { explanation := "作为制度调整的退休状态，不带法定退休年龄假设。",
                  value := .term retirement }
          | NOUN "制度" =>
              model_word retirementSystem : ObjectId := ⟨"cn.constitution.art44.retirementSystem"⟩ =>
                { explanation := "两类对象共用退休制度这一中心语；不保证各类具体规定相同。",
                  value := .term retirementSystem }
      , { formalization := fun node =>
            model_phrase root_field implement :
              (CnLaw.RulePair.Rule
                (FactStatus × (ObjectId → FactStatus) × (ObjectId → ObjectId → FactStatus) ×
                  (ObjectId → ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, actor, belongsAs, legal) =>
                  let staff := FactStatus.any (implementRetirement.employerKinds.map
                    (belongsAs implementRetirement.employees))

                  let official := belongsAs implementRetirement.officials implementRetirement.stateOrgan
                  scope.and ((actor implementRetirement.state).and
                    ((implementRetirement.accordingTo legal implementRetirement.law implementRetirement.legalBasis).and (staff.or official)))
                blocked := fun _ => .negated
                effect := (implementRetirement.implementationModality, implementRetirement.retirementSystem) } =>
            model_phrase systemAt :=
              (fun (person unit event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                  (appointment : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                  (basis : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                  (implemented : ObjectId → ObjectId → ObjectId → FactStatus)
                  (retired : ObjectId → ObjectId → ObjectId → FactStatus) =>
                let system := implement.effect.2
                let belongs := fun role kind => appointment event person unit role kind
                  (if role == employees then organizationalScope else stateOrgan)
                (implement.activeStatus (scope, actor, belongs, basis event system),
                 implemented event state system, retired event person retirement)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜退休人员的生活受到国家和社会的保障。
  | S protectRetiredLife source 44 "1"
    -- AI 层级原文：名词短语｜退休人员的生活
    | NOUN
      -- AI 层级原文：名词短语·修饰｜退休人员的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜退休人员
        | NOUN
          | VERB "退休" =>
              model_word actualRetirement : ObjectId := implementRetirement.retirement =>
                { explanation := "须核此人的实际退休身份；不能只据曾属某类单位。",
                  value := .term actualRetirement }
          | NOUN "人员" =>
              model_word retiredPerson : ObjectId := ⟨"cn.constitution.art44.retiredPerson"⟩ =>
                { explanation := "第二句的受保护者。", value := .term retiredPerson }
        | PART "的",
          { explanation := "保障对象是退休人员的生活。", value := .term protectRetiredLife.retiredPerson }
      | NOUN "生活" =>
          model_word livelihood : ObjectId := ⟨"cn.constitution.art44.livelihood"⟩ =>
            { explanation := "保障标的是退休人员生活，不在本条直接决定待遇数额。",
              value := .term livelihood }
    -- AI 层级原文：动词短语｜受到国家和社会的保障
    | VERB
      | AUX "受到" =>
          model_word receives : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
            PropertyAttribution.mk =>
            { explanation := "退休人员的生活是受保障对象；国家和社会是提供保障的两方。",
              value := .term receives }
      -- AI 层级原文：名词短语·修饰｜国家和社会的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜国家和社会
        | NOUN
          | NOUN "国家" =>
              model_word state : ObjectId := implementRetirement.state =>
                { explanation := "保障的国家一方。", value := .term state }
          | CCONJ "和",
            { explanation := "分别核对国家和社会的保障。", value := .term protectRetiredLife.support }
          | NOUN "社会" .conj =>
              model_word society : ObjectId := ⟨"cn.constitution.art44.society"⟩ =>
                { explanation := "社会一方与国家并列；未指定某个组织承担具体款项。",
                  value := .term society }
        | PART "的",
          { explanation := "两个主体共享保障这一中心词。", value := .term protectRetiredLife.support }
      | NOUN "保障" =>
          model_word support : ObjectId := ⟨"cn.constitution.art44.supportForRetiredLife"⟩ =>
            { explanation := "保障是针对退休人员生活的行为，不预判任何一方已经履行。",
              value := .term support }
      , { formalization := fun node =>
            model_phrase root_field protectionModality : NKind := .right =>
            model_phrase root_field protectedLife : (PropertyAttribution ObjectId ObjectId) :=
              (protectRetiredLife.receives protectRetiredLife.livelihood protectRetiredLife.support) =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × (ObjectId → ObjectId → FactStatus))
                (NKind × ObjectId × ObjectId × ObjectId) FactStatus) :=
              { applies := fun (scope, retired) => scope.and
                  (retired protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement)
                blocked := fun _ => .negated
                effect := (protectionModality, protectedLife.subject,
                  protectRetiredLife.state, protectRetiredLife.society) } =>
            model_phrase measuresFor :
              (ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus × FactStatus) :=
              (fun retiree stateEvidence societyEvidence =>
                (stateEvidence retiree protectRetiredLife.state protectedLife.subject protectedLife.property,
                 societyEvidence retiree protectRetiredLife.society protectedLife.subject protectedLife.property)) =>
            model_phrase protectionAt :=
              (fun (person event : ObjectId) (scope : FactStatus)
                  (status : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                  (byState : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                  (bySociety : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
                (protection.activeStatus (scope, status event person),
                 measuresFor person (byState event) (bySociety event))) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RetirementAndSupport

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RetirementAndSupport

private def national := CnLawNational.N.Constitution.S001.i_104.rules
private def sentences := article44.reviewProjection.sentences
private def implement := implementRetirement.model.expected.implement
private def protection := protectRetiredLife.model.expected.protection
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard sentences.all (·.source.provision.paragraph == "1")
#guard national.map (·.kind) == [implement.effect.1, protection.effect.1]

private def actor (id : OrgId) : FactStatus :=
  if id == implementRetirement.state then .established else .negated
private def membership (worker employer : ObjectId) (status : FactStatus := .established) :
    ObjectId → ObjectId → FactStatus :=
  fun a b => if a == worker && b == employer then status else .negated
private def law (kind prescription : ObjectId) : FactStatus :=
  if kind == implementRetirement.law && prescription == implementRetirement.legalBasis
  then .established else .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.enterprise, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.institution, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.stateOrgan, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.enterprise, law) == .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.stateOrgan, law) == .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.stateOrgan, fun _ _ => .undetermined) == .undetermined
#guard protection.activeStatus (.established,
  membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement) == .established
#guard protection.activeStatus (.established,
  membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement .undetermined) == .undetermined
#guard protection.activeStatus (.established, fun _ _ => .negated) == .negated
#guard protection.effect.2.2 == (implementRetirement.state, protectRetiredLife.society)
#guard protectRetiredLife.protectedLife.subject == protectRetiredLife.livelihood
#guard protectRetiredLife.protectedLife.property == protectRetiredLife.support

private def retiree : ObjectId := ⟨"article44.case.retiree"⟩
private def otherRetiree : ObjectId := ⟨"article44.case.other"⟩
private def observedMeasures (subject : ObjectId) (stateStatus societyStatus : FactStatus) :=
  protectRetiredLife.measuresFor subject
    (fun who actor target action =>
      if who == retiree && actor == implementRetirement.state && target == protectRetiredLife.livelihood &&
        action == protectRetiredLife.support then stateStatus else .undetermined)
    (fun who actor target action =>
      if who == retiree && actor == protectRetiredLife.society && target == protectRetiredLife.livelihood &&
        action == protectRetiredLife.support then societyStatus else .undetermined)

private def evidenceStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard evidenceStatuses.all (fun a => evidenceStatuses.all (fun b =>
  observedMeasures retiree a b == (a,b) &&
  protection.activeStatus (.established,
    membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement) == .established))
#guard observedMeasures otherRetiree .established .established == (.undetermined,.undetermined)

#guard implementRetirement.termEntries.any (fun r => r.spelling == "退休制度" && r.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  row.tree.constituentSpans.any fun first =>
    spanText row first.span == "企业事业组织的职工" &&
    row.tree.constituentSpans.any (fun second =>
      spanText row second.span == "国家机关工作人员" && second.parent == first.parent)
private def governanceEvidence (fact : FactStatus) (lawKey basisKey : ObjectId) : FactStatus :=
  implement.activeStatus (.established, actor,
    membership implementRetirement.officials implementRetirement.stateOrgan,
    fun l b => if l == lawKey && b == basisKey then fact else .undetermined)
#guard [.established, .negated, .undetermined].all (fun evidence =>
  governanceEvidence evidence implementRetirement.law implementRetirement.legalBasis == evidence)
#guard governanceEvidence .established implementRetirement.legalBasis implementRetirement.law == .undetermined

private def markerUnder (row : SentenceProjection) (phrase marker : String) : Bool :=
  row.tree.constituentSpans.any fun parent =>
    parent.phrase && spanText row parent.span == phrase &&
    row.tree.constituentSpans.any (fun child =>
      !child.phrase && spanText row child.span == marker && child.parent == some parent.id)

#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  markerUnder row "依照法律规定" "依照" &&
  markerUnder row "企业事业组织的" "的" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员" "和" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员的" "的"
#guard (sentences.filter (·.source.quotation.startsWith "退休人员的")).all fun row =>
  markerUnder row "退休人员的" "的" && markerUnder row "国家和社会" "和" &&
  markerUnder row "国家和社会的" "的"

#print axioms implementRetirement.implement

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let p := row.source.provision
  let pair := sentences.filter (·.source.provision.edition == p.edition)
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  pair.length == 2 &&
    if row.source.quotation.startsWith "国家依照" then
      groups.contains ["依照", "法律规定"] && groups.contains ["企业", "事业"] &&
      groups.contains ["企业事业", "组织"] &&
      groups.contains ["企业事业组织的职工和国家机关工作人员的", "退休制度"]
    else groups.contains ["退休人员的", "生活"] && groups.contains ["国家", "和", "社会"]
#guard implementRetirement.termEntries.any fun r =>
  !r.declaresTerm && r.term == RuleOfLaw.constitutionalSupremacy.nationalLawTerm

private def event44 : ObjectId := ⟨"case"⟩
private def unit44 : ObjectId := ⟨"unit"⟩
private def system44 (e who employer role kind : ObjectId) (done : FactStatus) :=
  implementRetirement.systemAt who employer e .established actor
    (fun event person unit job group head =>
      if event != event44 || person != retiree || unit != unit44 then .undetermined
      else if job == role && group == kind &&
        head == (if role == RestAndLeave.supportRest.employee then implementRetirement.organizationalScope
          else CivicSupervision.oversight.criticizedOrgan) then .established else .negated)
    (fun event system l b => if event == event44 && system == implementRetirement.retirementSystem
      then law l b else .undetermined)
    (fun event g system => if event == event44 && actor g == .established &&
      system == implementRetirement.retirementSystem then .established else .undetermined)
    (fun event person action => if event == event44 && person == retiree &&
      action == implementRetirement.retirement then done else .undetermined)

open implementRetirement (enterprise institution employees stateOrgan officials)
#guard enterprise != institution && employees != officials && stateOrgan != enterprise && stateOrgan != institution
#guard evidenceStatuses.all fun done =>
  [(employees, enterprise), (employees, institution), (officials, stateOrgan)].all fun (role, kind) =>
    let query := fun event person unit => system44 event person unit role kind done
    query event44 retiree unit44 == (.established, .established, done) &&
    query event44 otherRetiree unit44 == (.undetermined, .established, .undetermined) &&
    query unit44 retiree unit44 == (.undetermined, .undetermined, .undetermined) &&
    (query event44 retiree event44).1 == .undetermined
#guard [(officials, enterprise), (officials, institution), (employees, stateOrgan)].all fun (role, kind) =>
  (system44 event44 retiree unit44 role kind .established).1 == .negated

-- 保障只核退休人员身份，履行情况分别取自同一事件中对同一人的保障。
private def security44 (e who : ObjectId) (retired publicAid socialAid : FactStatus) :=
  protectRetiredLife.protectionAt who e .established
    (fun event person k act => if event == event44 && person == retiree &&
      k == protectRetiredLife.retiredPerson && act == implementRetirement.retirement then retired else .undetermined)
    (fun event person g obj act => if event == event44 && person == retiree && actor g == .established &&
      obj == protectRetiredLife.livelihood && act == protectRetiredLife.support then publicAid else .undetermined)
    (fun event person g obj act => if event == event44 && person == retiree && g == protectRetiredLife.society &&
      obj == protectRetiredLife.livelihood && act == protectRetiredLife.support then socialAid else .undetermined)
#guard evidenceStatuses.all fun r => evidenceStatuses.all fun a => evidenceStatuses.all fun b =>
  security44 event44 retiree r a b == (r,a,b)
#guard [(unit44, retiree), (event44, otherRetiree)].all fun (e,p) =>
  security44 e p .established .established .established == (.undetermined, .undetermined, .undetermined)
CNLAW-END-TESTS -/
