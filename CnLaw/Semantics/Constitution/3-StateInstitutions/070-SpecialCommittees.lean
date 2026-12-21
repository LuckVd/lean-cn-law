import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

/-!
# 全国人大的专门委员会

宪法修正案第四十四条第二款自 2018 年更改法律委员会名称。其他名列机关与两款
领导、议案规则沿用。具体职责的另行规定不进入本条模型。
-/

namespace CnLaw.Semantics.Constitution.SpecialCommittees
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

formalized_article article70
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会设立民族委员会、、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。
  | S establishment source 70 "1"
      ({ conclusion := "按当版设立所列专门委员会；其他委员会须有设立需要。",
         scopeNote := "按版本选择名单。具体组织及需要均由事实核验。",
         value := some (issuer, NKind.power, establish, named,
           fun (actor : CnLaw.Objects.ObjectRef) (committee : ObjectId) (matter : ObjectId)
               (needed : ObjectId → ObjectId → OrgType → (ObjectId × ObjectId) → FactStatus) =>
             (FactStatus.ofBool (actor == issuer)).and
               (if named.contains committee then .established
                else if joinsOpenClasses && outsideList named committee then needed committee matter category (qualifier requestedAction necessary)
                else .negated)) })
    | PROPN "全国人民代表大会" =>
        use_term powerOrgans.npcTerm =>
          model_word issuer : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
            { explanation := "沿用第二条的全国人民代表大会。", value := .term issuer }
    -- AI 层级原文：动词短语｜设立民族委员会、、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会
    | VERB
      | VERB "设立" =>
          model_word establish : ObjectId := ⟨"cn.constitution.art70.establish"⟩ =>
            { explanation := "授权全国人民代表大会设立。", value := .term establish }
      -- AI 层级原文：名词短语｜民族委员会、、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会
      | NOUN
        -- AI 层级原文：名词短语｜民族委员会、、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会
        | NOUN collect_selected named
          | PROPN "民族委员会" =>
              model_word ethnic : ObjectId := ⟨"cn-npc-ethnic-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。", value := .term ethnic }
          | PUNCT "、"
          | PROPN "法律委员会" .conj through .amended2004 =>
              model_word historicLaw : ObjectId := ⟨"cn-npc-constitution-law-committee"⟩ =>
                { explanation := "2018年更名之前的委员会名称。", value := .term historicLaw }
          | PROPN "宪法和法律委员会" .conj retained_from .amended2018 =>
              model_word currentLaw : ObjectId := ⟨"cn-npc-constitution-law-committee"⟩ =>
                { explanation := "修正案改名，具体职责另由法律与相关决定规定。", value := .term currentLaw }
          | PUNCT "、"
          | PROPN "财政经济委员会" .conj =>
              model_word finance : ObjectId := ⟨"cn-npc-finance-economy-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。", value := .term finance }
          | PUNCT "、"
          | PROPN "教育科学文化卫生委员会" .conj =>
              model_word education : ObjectId := ⟨"cn-npc-education-science-culture-health-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。", value := .term education }
          | PUNCT "、"
          | PROPN "外事委员会" .conj =>
              model_word foreignAffairs : ObjectId := ⟨"cn-npc-foreign-affairs-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。", value := .term foreignAffairs }
          | PUNCT "、"
          | PROPN "华侨委员会" .conj =>
              model_word overseasChinese : ObjectId := ⟨"cn-npc-overseas-chinese-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。", value := .term overseasChinese }
        | CCONJ "和" =>
            model_word joinsOpenClasses : Bool := true =>
              { explanation := "将依需要设立的委员会包括在设立范围内。", value := .term joinsOpenClasses }
        -- AI 层级原文：名词短语｜其他需要设立的专门委员会
        | NOUN .conj
          | DET "其他" =>
              model_word outsideList : (List ObjectId → ObjectId → Bool) :=
                (fun listed candidate => !listed.contains candidate) =>
                { explanation := "明列委员会以外的开放范围。", value := .term outsideList }
          -- AI 层级原文：动词短语·修饰｜需要设立的
          | VERB .adjunction
            | VERB "需要" =>
                model_word necessary : ObjectId := ⟨"cn.constitution.art70.needToEstablishCommittee"⟩ =>
                  { explanation := "未列名的委员会须有设立需要。", value := .term necessary }
            | VERB "设立" =>
                model_word requestedAction : ObjectId := ⟨"cn.constitution.art70.establish"⟩ =>
                  { explanation := "复指本句设立行为。", value := .term requestedAction }
            | PART "的" =>
                model_word qualifier : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                  { explanation := "把设立需要限定到其他专门委员会。", value := .term qualifier }
          | NOUN "专门委员会" export_term specialCommitteeTerm =>
              model_word category : OrgType := ⟨"prc.npc.special_committee"⟩ =>
                { explanation := "开放范围仍限于专门委员会。", value := .term category }
      , { description := "在当版的专门委员会名单上行使设立权。"
          formalization := fun node => model_phrase mode : NKind := .power => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。
  | S recessLeadership source 70 "1"
    -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
    | ADP .adjunction
      | ADP "在",
          { explanation := "引出全国人大闭会时间范围。", value := .term recessLeadership.recess }
      -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国人民代表大会闭会
        | VERB .adjunction
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word sessionOf : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term sessionOf }
          | VERB "闭会" =>
              model_word recess : ObjectId := ⟨"cn.constitution.art70.recess"⟩ =>
                { explanation := "条件取决于全国人大闭会。", value := .term recess }
        | NOUN "期间",
            { explanation := "明确限制为本次闭会期间。", value := .term recessLeadership.recess }
    | PUNCT "，"
    -- AI 层级原文：名词短语｜各专门委员会
    | NOUN
      | DET "各" =>
          model_word scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一适用于专门委员会。", value := .term scope }
      | NOUN "专门委员会" =>
          use_term establishment.specialCommitteeTerm =>
            model_word unit : OrgType := ⟨"prc.npc.special_committee"⟩ =>
              { explanation := "须核是否为专门委员会。", value := .term unit }
    -- AI 层级原文：动词短语｜受全国人民代表大会常务委员会的领导
    | VERB
      | VERB "受" =>
          model_word under : ObjectId := ⟨"cn.constitution.art70.under"⟩ =>
            { explanation := "引出专门委员会所受的领导关系。", value := .term under }
      -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的领导
      | NOUN
        -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
        | PROPN .adjunction
          | PROPN "全国人民代表大会常务委员会" =>
              use_term standing.npcscTerm =>
                model_word leader : CnLaw.Objects.ObjectRef := standing.committee =>
                  { explanation := "沿用第五十七条的全国人大常委会。", value := .term leader }
          | PART "的",
              { explanation := "限定领导机关为全国人大常委会。", value := .term recessLeadership.leader }
        | NOUN "领导" =>
            model_word direct : ObjectId := ⟨"cn.constitution.art70.leadership"⟩ =>
              { explanation := "本句规定常委会在全国人大闭会期间的领导关系。", value := .term direct }
      , { formalization := fun node =>
          model_phrase root_field rule :
            (CnLaw.LegalModel.ScopeQuantifier × OrgType × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId) :=
            (recessLeadership.scope, recessLeadership.unit, recessLeadership.leader, recessLeadership.under,
              recessLeadership.direct, recessLeadership.sessionOf, recessLeadership.recess) =>
          model_phrase leadershipAt :=
            (fun (unit : CnLaw.Objects.ObjectRef) (leader : CnLaw.Objects.ObjectRef) (period : ObjectId)
                (membership : CnLaw.Objects.ObjectRef → OrgType → FactStatus)
                (session : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              let (_, category, director, _, _, sessionBody, closed) := rule
              (FactStatus.ofBool (leader == director)).and
                ((membership unit category).and (session sessionBody period closed))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜各专门委员会在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案。
  | S billWork source 70 "2"
    -- AI 层级原文：名词短语｜各专门委员会
    | NOUN
      | DET "各" =>
          model_word scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一适用于专门委员会。", value := .term scope }
      | NOUN "专门委员会" =>
          use_term establishment.specialCommitteeTerm =>
            model_word unit : OrgType := ⟨"prc.npc.special_committee"⟩ =>
              { explanation := "承接前款专门委员会类别。", value := .term unit }
    -- AI 层级原文：动词短语｜在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案
    | VERB
      -- AI 层级原文：介词短语·修饰｜在全国人民代表大会和全国人民代表大会常务委员会领导下
      | ADP .adjunction
        | ADP "在",
            { explanation := "引出三个议案动作共同适用的领导关系。", value := .term billWork.leaders }
        -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会领导
        | NOUN
          -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
          | NOUN collect_selected leaders
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word congressLeader : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "沿用第二条的全国人民代表大会。", value := .term congressLeader }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "两机关同属本款领导关系。", value := .term billWork.leaders }
            | PROPN "全国人民代表大会常务委员会" .conj =>
                use_term standing.npcscTerm =>
                  model_word standingLeader : CnLaw.Objects.ObjectRef := standing.committee =>
                    { explanation := "沿用第五十七条的全国人大常委会。", value := .term standingLeader }
          | NOUN "领导" =>
              model_word leadership : ObjectId := recessLeadership.direct =>
                { explanation := "本款同时列全国人大和常委会。", value := .term leadership }
        | ADP "下",
            { explanation := "限定三个动作在领导关系下开展。", value := .term billWork.leadership }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜研究、审议和拟订有关议案
      | VERB
        -- AI 层级原文：动词短语｜研究、审议和拟订
        | VERB collect_selected operations
          | VERB "研究" =>
              model_word study : ObjectId := ⟨"cn.constitution.art70.study"⟩ =>
                { explanation := "三个动作之一，共用议案对象。", value := .term study }
          | PUNCT "、" =>
              ClauseTree.word { explanation := "分隔研究与审议。", value := .term billWork.operations }
          | VERB "审议" .conj =>
              model_word consider : ObjectId := ⟨"cn.constitution.art70.consider"⟩ =>
                { explanation := "三个动作之一，共用议案对象。", value := .term consider }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "连结拟订与其前的并列动作。", value := .term billWork.operations }
          | VERB "拟订" .conj =>
              model_word draft : ObjectId := ⟨"cn.constitution.art70.draft"⟩ =>
                { explanation := "三个动作之一，共用议案对象。", value := .term draft }
        -- AI 层级原文：名词短语｜有关议案
        | NOUN
          | ADJ "有关" .amod =>
              model_word relevant : ObjectId := ⟨"cn.constitution.art70.relatedBill"⟩ =>
                { explanation := "议案须与专门委员会工作有关。", value := .term relevant }
          | NOUN "议案" =>
              model_word bill : ObjectId := ⟨"cn.constitution.art70.bill"⟩ =>
                { explanation := "为三个动作共同指向的议案。", value := .term bill }
      , { formalization := fun node =>
          model_phrase root_field rule :
            (NKind × CnLaw.LegalModel.ScopeQuantifier × OrgType × List CnLaw.Objects.ObjectRef × ObjectId ×
              List ObjectId × ObjectId × ObjectId) :=
            (.duty, billWork.scope, billWork.unit, billWork.leaders, billWork.leadership,
              billWork.operations, billWork.bill, billWork.relevant) =>
          model_phrase billAt :=
            (fun (unit : CnLaw.Objects.ObjectRef) (matter action : ObjectId)
                (membership : CnLaw.Objects.ObjectRef → OrgType → FactStatus)
                (directed : CnLaw.Objects.ObjectRef → List CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus)
                (scope : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (_, _, category, leaders, leadership, operations, bill, relevant) := rule
              let directedHere := directed unit leaders matter leadership
              (FactStatus.ofBool (operations.contains action)).and
                (((membership unit category).and directedHere).and (scope unit matter bill relevant))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SpecialCommittees

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.SpecialCommittees
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article70.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_152.rules ++ CnLawNational.N.Constitution.S001.i_153.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard reference.map (·.kind) == [.power,.procedure,.duty]
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation) ==
  reference.map (·.quote)
#guard rows.all fun row =>
  let modern := row.source.provision.edition == "2018-03-11"
  if row.source.quotation.startsWith "全国人民代表大会设立" then
    (row.source.quotation.splitOn (if modern then "宪法和法律委员会" else "、法律委员会、")).length == 2 &&
    (row.source.quotation.splitOn (if modern then "、法律委员会、" else "宪法和法律委员会")).length == 1
  else true

private def time : ObjectId := ⟨"time"⟩
private def unit : CnLaw.Objects.ObjectRef := .organization ⟨"cn-npc-ethnic-committee"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
private def editions : List CnLaw.Semantics.Constitution.Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def listed : List OrgId := [
  ⟨"cn-npc-ethnic-committee"⟩, ⟨"cn-npc-constitution-law-committee"⟩,
  ⟨"cn-npc-finance-economy-committee"⟩, ⟨"cn-npc-education-science-culture-health-committee"⟩,
  ⟨"cn-npc-foreign-affairs-committee"⟩, ⟨"cn-npc-overseas-chinese-committee"⟩]
private def additional : OrgId := ⟨"not-listed"⟩
#guard editions.all fun edition => (establishment.modelAt edition).any fun model =>
  let (issuer, kind, action, named, mayEstablish) := model.expected
  issuer == powerOrgans.npc && kind == .power && action == ⟨"cn.constitution.art70.establish"⟩ &&
    named == listed && states.all fun state =>
      let evidence := fun candidate matter category keys =>
        if candidate == additional && matter == time && category == ⟨"prc.npc.special_committee"⟩ &&
            keys == (⟨"cn.constitution.art70.establish"⟩, ⟨"cn.constitution.art70.needToEstablishCommittee"⟩)
        then state else .undetermined
      (listed.all fun candidate => mayEstablish issuer candidate time evidence == .established) &&
      mayEstablish issuer additional time evidence == state &&
      mayEstablish standing.committee additional time evidence == .negated &&
      mayEstablish issuer additional ⟨"another-period"⟩ evidence == .undetermined
#guard states.all fun npc => states.all fun standingCommittee =>
  let membership := fun member category =>
    FactStatus.ofBool (member == unit && category == ⟨"prc.npc.special_committee"⟩)
  let session := fun actor event state =>
    if event != time || state != ⟨"cn.constitution.art70.recess"⟩ then .undetermined
    else if actor == powerOrgans.npc then npc
    else if actor == standing.committee then standingCommittee else .undetermined
  recessLeadership.leadershipAt unit standing.committee time membership session == npc &&
  recessLeadership.leadershipAt unit powerOrgans.npc time membership session == .negated
#guard billWork.operations == [⟨"cn.constitution.art70.study"⟩, ⟨"cn.constitution.art70.consider"⟩,
  ⟨"cn.constitution.art70.draft"⟩]
#guard states.all fun scope =>
  let membership := fun _ _ => .established
  let directed := fun member leaders event action =>
    FactStatus.ofBool (member == unit && leaders == [powerOrgans.npc, standing.committee] &&
      event == time && action == ⟨"cn.constitution.art70.leadership"⟩)
  let relevant := fun member event target condition =>
    if member == unit && event == time && target == ⟨"cn.constitution.art70.bill"⟩ &&
        condition == ⟨"cn.constitution.art70.relatedBill"⟩ then scope else .undetermined
  billWork.operations.all (fun act => billWork.billAt unit time act membership directed relevant == scope) &&
  billWork.billAt unit time ⟨"cn.constitution.art70.establish"⟩ membership directed relevant == .negated
CNLAW-END-TESTS -/
