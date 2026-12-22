import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»

/-!
# 国家主席根据有权机关决定实施的行为

逐项核对主席身份、职务或事项、决定机关、决定本身及其所依据的权限。2004 年起用进入紧急状态替换发布戒严令。
-/

namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article80
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，发布戒严令宣布进入紧急状态，宣布战争状态，发布动员令。
  | S domestic source 80 "1"
      ({ conclusion := "国家主席根据全国人大和全国人大常委会有权作出的具体决定实施所列行为。",
         scopeNote := "既查明该项决定的权限，又以同一事项、行动和决定机关核对实际决定。",
         value := assessDecision headOfState })
    -- AI 层级原文：名词短语｜中华人民共和国主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model country : ObjectId := stateNature.subject.id =>
              { explanation := "限定国家主席职务所属国家。", value := .term country }
      | NOUN "主席" =>
          model headOfState : (ClauseKey `office) := election.electPresident =>
            { explanation := "复用第七十九条的国家主席职务。", value := .term headOfState }
    -- AI 层级原文：动词短语｜根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，发布戒严令宣布进入紧急状态，宣布战争状态，发布动员令
    | VERB bind_selected assessDecision :=
        (fun (headOfState : (ClauseKey `office)) =>
          let ordinary := [(promulgation, legalDocument),
            (appointment, ⟨cabinetInstitution.key⟩), (award, awardTarget), (award, honoraryTitle),
            (pardon, pardonOrder), (war, warState), (mobilize, mobilizationOrder)]
          let rules := ordinary ++ [priorStatus, laterStatus].reduceOption
          some (headOfState, bodies, cabinets, rules,
            fun (holder : (ClauseKey `office)) (action : ObjectId) (office : Option (ClauseKey `office))
                (targetKind target decision occasion : ObjectId) (issuer : CnLaw.Objects.ObjectRef)
                (competent decided : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option (ClauseKey `office) →
                  ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let knownDecisionBody := bodies.contains issuer
              let identifiedOffice :=
                if action == appointment then office.any (cabinets.contains ·) else office.isNone
              let authorizedBody :=
                if action == promulgation then knownDecisionBody && LegislativePower.legislation.actors.contains issuer
                else if action == war then knownDecisionBody
                else if action == appointment then
                  issuer == congressDecisionBody ||
                    (issuer == committeeDecisionBody && office != some premierPost)
                else issuer == committeeDecisionBody
              FactStatus.all [.ofBool
                (holder == headOfState && rules.contains (action, targetKind) &&
                  identifiedOffice && authorizedBody),
                competent issuer occasion action office targetKind target decision decisionKind,
                decided issuer occasion action office targetKind target decision decisionKind]))
      -- AI 层级原文：介词短语·修饰｜根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定
      | ADP .adjunction
        | ADP "根据",
            { explanation := "将有权机关的决定作为下列行动的共同依据。", value := .term (⟨"cn.constitution.art80.decisionKind"⟩ : ObjectId) }
        -- AI 层级原文：名词短语｜全国人民代表大会的决定和全国人民代表大会常务委员会的决定
        | NOUN bind_selected bodies := ([congressDecisionBody, committeeDecisionBody])
          -- AI 层级原文：名词短语｜全国人民代表大会的决定
          | NOUN
            -- AI 层级原文：专名短语·修饰｜全国人民代表大会的
            | PROPN .adjunction
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congressDecisionBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "沿用第二条的全国人民代表大会。", value := .term powerOrgans.npc }
              | PART "的",
                  { explanation := "规定该决定所属全国人大。", value := .term powerOrgans.npc }
            | NOUN "决定" =>
                model decisionKind : ObjectId := ⟨"cn.constitution.art80.decisionKind"⟩ =>
                  { explanation := "具体决定及权限须核对。", value := .term (⟨"cn.constitution.art80.decisionKind"⟩ : ObjectId) }
          | CCONJ "和",
              { explanation := "两机关按各自职权作出决定。", value := .term (⟨"cn.constitution.art80.decisionKind"⟩ : ObjectId) }
          -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的决定
          | NOUN .conj
            -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
            | PROPN .adjunction
              | PROPN "全国人民代表大会常务委员会" =>
                  use_term standing.npcscTerm =>
                    model committeeDecisionBody : CnLaw.Objects.ObjectRef := standing.committee =>
                      { explanation := "沿用第五十七条的全国人大常委会。", value := .term standing.committee }
              | PART "的",
                  { explanation := "规定该决定属于全国人大常委会。", value := .term standing.committee }
            | NOUN "决定",
                { explanation := "复指作为依据的决定。", value := .term (⟨"cn.constitution.art80.decisionKind"⟩ : ObjectId) }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜公布法律
      | VERB
        | VERB "公布" =>
            model promulgation : ObjectId := ⟨"cn.presidency.action.promulgate"⟩ =>
              { explanation := "公布法律与决定法律内容为不同动作。", value := .term promulgation }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model legalDocument : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "沿用第五条的法律类别。", value := .term legalDocument }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
      | VERB .conj
        | VERB "任免" =>
            model appointment : ObjectId := ⟨"cn.presidency.action.appointOrRemove"⟩ =>
              { explanation := "限于条文所列国务院职务。", value := .term appointment }
        -- AI 层级原文：名词短语｜国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
        | NOUN
          -- AI 层级原文：专名短语·修饰｜国务院
          | PROPN .adjunction
            | PROPN "国务院" =>
                model cabinetInstitution : ObjectId :=
                  CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution =>
                  { explanation := "国务院限定整组任免职务。", value := .term cabinetInstitution }
          -- AI 层级原文：名词短语｜总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
          | NOUN collect_selected cabinets
            | NOUN "总理" =>
                model premierPost : (ClauseKey `office) := ⟨⟨"cn.office.premier"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term premierPost }
            | PUNCT "、"
            | NOUN "副总理" .conj =>
                model vicePremierPost : (ClauseKey `office) := ⟨⟨"cn.office.vicePremier"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term vicePremierPost }
            | PUNCT "、"
            | NOUN "国务委员" .conj =>
                model stateCouncillorPost : (ClauseKey `office) := ⟨⟨"cn.office.stateCouncillor"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term stateCouncillorPost }
            | PUNCT "、"
            | NOUN "各部部长" .conj =>
                model ministerPost : (ClauseKey `office) := ⟨⟨"cn.office.minister"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term ministerPost }
            | PUNCT "、"
            | NOUN "各委员会主任" .conj =>
                model commissionDirectorPost : (ClauseKey `office) := ⟨⟨"cn.office.commissionDirector"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term commissionDirectorPost }
            | PUNCT "、"
            | NOUN "审计长" .conj =>
                model auditorGeneralPost : (ClauseKey `office) := ⟨⟨"cn.office.auditorGeneral"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term auditorGeneralPost }
            | PUNCT "、"
            | NOUN "秘书长" .conj =>
                model secretaryGeneralPost : (ClauseKey `office) := ⟨⟨"cn.office.secretaryGeneral"⟩⟩ =>
                  { explanation := "任免明确列举的国务院职务。", value := .term secretaryGeneralPost }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜授予国家的勋章和荣誉称号
      | VERB .conj
        | VERB "授予" =>
            model award : ObjectId := ⟨"cn.presidency.action.awardHonor"⟩ =>
              { explanation := "执行相应的授勋或荣誉决定。", value := .term award }
        -- AI 层级原文：名词短语｜国家的勋章和荣誉称号
        | NOUN
          -- AI 层级原文：名词短语·修饰｜国家的
          | NOUN .adjunction
            | NOUN "国家" =>
                model awardCountry : ObjectId := stateNature.subject.id =>
                  { explanation := "限定勋章和荣誉称号为国家授予。", value := .term stateNature.subject.id }
            | PART "的",
                { explanation := "国家修饰两个并列对象。", value := .term stateNature.subject.id }
          | NOUN "勋章" =>
              model awardTarget : ObjectId := ⟨"cn.constitution.art80.awardTarget"⟩ =>
                { explanation := "第一类授予对象。", value := .term (⟨"cn.constitution.art80.awardTarget"⟩ : ObjectId) }
          | CCONJ "和",
              { explanation := "连接勋章和荣誉称号。", value := .term (⟨"cn.constitution.art80.awardTarget"⟩ : ObjectId) }
          | NOUN "荣誉称号" .conj =>
              model honoraryTitle : ObjectId := ⟨"cn.constitution.art80.honoraryTitle"⟩ =>
                { explanation := "第二类授予对象。", value := .term honoraryTitle }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发布特赦令
      | VERB .conj
        | VERB "发布" =>
            model pardon : ObjectId := ⟨"cn.presidency.action.issuePardon"⟩ =>
              { explanation := "发布特赦令。", value := .term pardon }
        | NOUN "特赦令" =>
            model pardonOrder : ObjectId := ⟨"cn.constitution.art80.pardonOrder"⟩ =>
              { explanation := "本项行为的对象。", value := .term pardonOrder }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发布戒严令宣布进入紧急状态
      | VERB .conj
        -- AI 层级原文：动词短语｜发布戒严令
        | VERB through .amended1999 bind_selected priorStatus := ((martial, martialOrder))
          | VERB "发布" =>
              model martial : ObjectId := ⟨"cn.presidency.action.publishMartialLaw"⟩ =>
                { explanation := "2004年修改前发布戒严令。", value := .term martial }
          | NOUN "戒严令" =>
              model martialOrder : ObjectId := ⟨"cn.constitution.art80.martialOrder"⟩ =>
                { explanation := "旧版明确列举的戒严令。", value := .term martialOrder }
        -- AI 层级原文：动词短语｜宣布进入紧急状态
        | VERB .conj retained_from .amended2004 bind_selected laterStatus := ((emergency, emergencyStatus))
          | VERB "宣布" =>
              model emergency : ObjectId := ⟨"cn.presidency.action.announceEmergency"⟩ =>
                { explanation := "2004年修改起宣布进入紧急状态。", value := .term emergency }
          -- AI 层级原文：动词短语｜进入紧急状态
          | VERB .ccomp
            | VERB "进入",
                { explanation := "限定宣布的是进入该状态。", value := .term domestic.emergency }
            | NOUN "紧急状态" =>
                model emergencyStatus : ObjectId := ⟨"cn.constitution.art80.emergencyStatus"⟩ =>
                  { explanation := "新版替代戒严令的状态。", value := .term emergencyStatus }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜宣布战争状态
      | VERB .conj
        | VERB "宣布" =>
            model war : ObjectId := ⟨"cn.presidency.action.announceWarState"⟩ =>
              { explanation := "根据适用的战争状态决定宣布。", value := .term war }
        | NOUN "战争状态" =>
            model warState : ObjectId := ⟨"cn.constitution.art80.warState"⟩ =>
              { explanation := "区别于一般国防行为。", value := .term warState }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发布动员令
      | VERB .conj
        | VERB "发布" =>
            model mobilize : ObjectId := ⟨"cn.presidency.action.issueMobilization"⟩ =>
              { explanation := "依有权机关的动员决定发布命令。", value := .term mobilize }
        | NOUN "动员令" =>
            model mobilizationOrder : ObjectId := ⟨"cn.constitution.art80.mobilizationOrder"⟩ =>
              { explanation := "须匹配该次动员及范围。", value := .term mobilizationOrder }
      , { description := "核对行动、对象、出处和实际决定。"
          formalization := fun node => model issuerBasis : ObjectId := decisionKind => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialDomesticPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«080-PresidentialDomesticPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article80.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_167.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
#guard editions.all fun edition => (StandingCommitteePowers.powers.modelAt edition).any fun model =>
  let operations := model.expected.items.flatMap fun (_, item) => match item with
    | .governed clauses => clauses.flatMap (·.actions)
    | .openClause _ _ => []
  ([⟨⟨"cn.action.chooseCabinetNominee"⟩⟩, ⟨⟨"cn.action.decideAwards"⟩⟩, ⟨⟨"cn.action.decideSpecialPardon"⟩⟩, ⟨⟨"cn.action.decideStateOfWar"⟩⟩,
    ⟨⟨"cn.action.decideMobilization"⟩⟩, ⟨⟨"cn.action.decideEmergencyStatus"⟩⟩] : List (ClauseKey `action)).all operations.contains
private def event : ObjectId := ⟨"event"⟩
private def document : ObjectId := ⟨"document"⟩
private def decision : ObjectId := ⟨"decision"⟩
private def different : ObjectId := ⟨"different"⟩
#guard editions.all fun edition => (domestic.modelAt edition).any fun model =>
  let (holder, bodies, offices, rules, _) := model.expected
  let modern := edition == .amended2004 || edition == .amended2018
  holder == ⟨⟨"cn.office.president"⟩⟩ && bodies == [powerOrgans.npc, standing.committee] &&
    bodies == LegislativePower.legislation.actors &&
    offices == [⟨⟨"cn.office.premier"⟩⟩, ⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩, ⟨⟨"cn.office.minister"⟩⟩, ⟨⟨"cn.office.commissionDirector"⟩⟩, ⟨⟨"cn.office.auditorGeneral"⟩⟩,
      ⟨⟨"cn.office.secretaryGeneral"⟩⟩] &&
    rules.map (·.1) == [⟨"cn.presidency.action.promulgate"⟩, ⟨"cn.presidency.action.appointOrRemove"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.issuePardon"⟩,
      ⟨"cn.presidency.action.announceWarState"⟩, ⟨"cn.presidency.action.issueMobilization"⟩, if modern then ⟨"cn.presidency.action.announceEmergency"⟩ else ⟨"cn.presidency.action.publishMartialLaw"⟩]
#guard (domestic.modelAt .amended2018).any fun model =>
  let (_, _, _, _, query) := model.expected
  let statute := (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId)
  let pardon := (⟨"cn.constitution.art80.pardonOrder"⟩ : ObjectId)
  let personnel := (⟨"cn-state-council"⟩ : ObjectId)
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  states.all fun competent => states.all fun decided =>
    let scope := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (standing.committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then competent else .undetermined
    let actual := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (standing.committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then decided else .undetermined
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event standing.committee scope actual ==
      competent.and decided &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document different event standing.committee confirmed actual ==
      .undetermined &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event powerOrgans.npc confirmed actual ==
      .undetermined &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.issuePardon"⟩ none pardon document decision event powerOrgans.npc confirmed confirmed ==
      .negated &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨⟨"cn.office.premier"⟩⟩) personnel document decision event standing.committee
      confirmed confirmed == .negated &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨⟨"cn.office.premier"⟩⟩) personnel document decision event powerOrgans.npc
      confirmed confirmed == .established &&
    query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨⟨"cn.office.militaryChair"⟩⟩) personnel document decision event powerOrgans.npc
      confirmed confirmed == .negated

#guard (domestic.modelAt .amended2018).any fun model =>
  let (_, _, _, rules, query) := model.expected
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  let missing := fun _ _ _ _ _ _ _ _ => FactStatus.undetermined
  (rules.filter (·.1 != ⟨"cn.presidency.action.appointOrRemove"⟩)).all fun (act, kind) =>
    query ⟨⟨"cn.office.president"⟩⟩ act none kind document decision event standing.committee confirmed confirmed == .established &&
    query ⟨⟨"cn.office.president"⟩⟩ act none kind document decision event standing.committee missing confirmed == .undetermined &&
    query ⟨⟨"cn.office.president"⟩⟩ act none kind document decision event standing.committee confirmed missing == .undetermined &&
    query ⟨⟨"cn.office.president"⟩⟩ act none kind document decision event powerOrgans.npc confirmed confirmed ==
      (if act == ⟨"cn.presidency.action.promulgate"⟩ || act == ⟨"cn.presidency.action.announceWarState"⟩ then .established else .negated)
#guard (domestic.modelAt .amended1999).any fun model =>
  let (_, _, _, _, query) := model.expected
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.publishMartialLaw"⟩ none ⟨"cn.constitution.art80.martialOrder"⟩
    document decision event standing.committee confirmed confirmed == .established &&
  query ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.presidency.action.announceEmergency"⟩ none ⟨"cn.constitution.art80.emergencyStatus"⟩
    document decision event standing.committee confirmed confirmed == .negated
CNLAW-END-TESTS -/
