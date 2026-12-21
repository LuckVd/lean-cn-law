import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»

/-!
# 公民的守法及其他行为义务

「必须」统摄六组行为。遵守宪法和法律有两个并列对象，其他宾语各有自己的限定。
尊重社会公德是明文义务。评价个案须另核适用依据和事实，本条不直接给出违法、
主管机关或处罚结论。
-/

namespace CnLaw.Semantics.Constitution.CivicDuties

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PublicProperty (inviolability)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CivicEducation
open CnLaw.Semantics.Constitution.LaborAndEmployment (laborRights)
open CnLaw.Semantics.Constitution.RetirementAndSupport (protectRetiredLife)

formalized_article article53
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民必须遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德。
  | S civicDuties source 53 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定本句的公民身份。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "全部并列义务的主体。", value := .term citizen }
    -- AI 层级原文：动词短语｜必须遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德
    | VERB
      | AUX "必须" =>
          model_word modality : NKind := .duty =>
            { explanation := "六组行为均为一般法定义务。", value := .term modality }
      -- AI 层级原文：动词短语｜遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德
      | VERB collect_selected clauses
        -- AI 层级原文：动词短语｜遵守宪法和法律
        | VERB
          | VERB "遵守" =>
              model_word comply : ObjectId := complianceDuty.compliance =>
                { explanation := "沿用第五条遵守宪法和法律的行为，不移入其组织主体范围。", value := .term comply }
          -- AI 层级原文：名词短语｜宪法和法律
          | NOUN
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm =>
                  model_word constitution : ObjectId := constitutionalSupremacy.constitution =>
                    { explanation := "遵守的第一个法源对象。", value := .term constitution }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "分别遵守两个法源，不能互相替代。", value := .term civicDuties.comply }
            | NOUN "法律" .conj =>
                model_word laws : ObjectId := complianceDuty.laws =>
                  { explanation := "沿用第五条遵守义务中的法律，不按规范位阶并列中的法律类别缩限。", value := .term laws }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜保守国家秘密
        | VERB .conj
          | VERB "保守" =>
              model_word keep : ObjectId := ⟨"cn.constitution.art53.keep"⟩ =>
                { explanation := "保守秘密，不等同行使定密权。", value := .term keep }
          -- AI 层级原文：名词短语｜国家秘密
          | NOUN export_term stateSecretTerm
            | NOUN "国家" .nmod =>
                model_word state : ObjectId := stateNature.subject.id =>
                  { explanation := "国家秘密的范围，不能替换为通信秘密。", value := .term state }
            | NOUN "秘密" =>
                model_word secret : ObjectId := ⟨"cn.constitution.art53.secret"⟩ =>
                  { explanation := "是否属于国家秘密须有依据。", value := .term secret }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜爱护公共财产
        | VERB .conj
          | VERB "爱护" =>
              model_word care : ObjectId := ⟨"cn.constitution.art53.care"⟩ =>
                { explanation := "爱护公共财产与国家保护财产的职责分立。", value := .term care }
          -- AI 层级原文：名词短语｜公共财产
          | NOUN export_term publicPropertyTerm
            | ADJ "公共" .amod =>
                model_word publicCharacter : ObjectId := inviolability.publicCharacter =>
                  { explanation := "沿用第十二条的公共性质。", value := .term publicCharacter }
            | NOUN "财产" =>
                model_word propertyDomain : ObjectId := inviolability.propertyDomain =>
                  { explanation := "沿用财产概念，不在此认定具体权属。", value := .term propertyDomain }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜遵守劳动纪律
        | VERB .conj
          | VERB "遵守" =>
              model_word observeDiscipline : ObjectId := ⟨"cn.constitution.art53.observeDiscipline"⟩ =>
                { explanation := "遵守劳动纪律，不能只凭参加劳动推定履行。", value := .term observeDiscipline }
          -- AI 层级原文：名词短语｜劳动纪律
          | NOUN export_term laborDisciplineTerm
            | NOUN "劳动" .nmod =>
                use_term laborRights.laborTerm =>
                  model_word labor : ObjectId := laborRights.labor =>
                    { explanation := "限定纪律适用的领域。", value := .term labor }
            | NOUN "纪律" =>
                model_word discipline : ObjectId := buildCivicCulture.discipline =>
                  { explanation := "沿用纪律概念，不引入第二十四条的教育义务。", value := .term discipline }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜遵守公共秩序
        | VERB .conj
          | VERB "遵守" =>
              model_word observeOrder : ObjectId := ⟨"cn.constitution.art53.observeOrder"⟩ =>
                { explanation := "遵守公共秩序，不移入国家维护社会秩序的职责。", value := .term observeOrder }
          -- AI 层级原文：名词短语｜公共秩序
          | NOUN export_term publicOrderTerm
            | ADJ "公共" .amod =>
                model_word publicSphere : ObjectId := ⟨"cn.constitution.art53.publicSphere"⟩ =>
                  { explanation := "限定秩序的公共范围，与财产的公共性质有别。", value := .term publicSphere }
            | NOUN "秩序" =>
                model_word order : ObjectId := ⟨"cn.constitution.art53.order"⟩ =>
                  { explanation := "是否符合具体秩序要求另行核对。", value := .term order }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜尊重社会公德
        | VERB .conj
          | VERB "尊重" =>
              model_word respect : ObjectId := ⟨"cn.constitution.art53.respect"⟩ =>
                { explanation := "明文规定尊重义务，不以道德评价直接判断具体违法。", value := .term respect }
          -- AI 层级原文：名词短语｜社会公德
          | NOUN export_term socialMoralsTerm
            | NOUN "社会" .nmod =>
                model_word society : ObjectId := protectRetiredLife.society =>
                  { explanation := "公德的社会范围。", value := .term society }
            | NOUN "公德" =>
                model_word morals : ObjectId := civicAdvocacy.civicVirtue =>
                  { explanation := "复用第二十四条的公德概念，不把国家提倡的内容直接当作违法判据。", value := .term morals }
      , { formalization := fun node =>
          model_phrase root_field duties :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus)
              (NKind × List (ObjectId × Option ObjectId × ObjectId)) FactStatus) :=
            { applies := fun (scope, member) => scope.and member
              blocked := fun _ => .negated
              effect := (civicDuties.modality, civicDuties.clauses.flatMap fun (act, first, second) =>
                if act == complianceDuty.compliance then [(act, none, first), (act, none, second)]
                else [(act, some first, second)]) } =>
          model_phrase dutiesAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (basis observed : ObjectId → ObjectId → ObjectId → Option ObjectId → ObjectId → FactStatus) =>
              let due := duties.activeStatus (scope, identity event person country citizen)
              duties.effect.2.map fun (act, qualifier, target) =>
                let applies := due.and (basis event person act qualifier target)
                (act, qualifier, target, applies, observed event person act qualifier target)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«053-CivicDuties»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CivicDuties
private def sentences := article53.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open civicDuties
open RuleOfLaw

-- i_120 只列一条合并义务。各分支的对应关系另以树形、类型和实际查询验证。
private def national53 := CnLawNational.N.Constitution.S001.i_120.rules
#guard national53.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national53.map (·.kind) == [civicDuties.model.expected.duties.effect.1]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["必须","遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德"] &&
  parts.contains ["遵守宪法和法律","，","保守国家秘密","，","爱护公共财产","，",
    "遵守劳动纪律","，","遵守公共秩序","，","尊重社会公德"] &&
  parts.contains ["遵守","宪法和法律"] && parts.contains ["宪法","和","法律"] &&
  parts.contains ["保守","国家秘密"] && parts.contains ["爱护","公共财产"] &&
  parts.contains ["遵守","劳动纪律"] && parts.contains ["遵守","公共秩序"] &&
  parts.contains ["尊重","社会公德"] &&
  [["国家","秘密"], ["公共","财产"], ["劳动","纪律"], ["公共","秩序"], ["社会","公德"]].all
    (fun words => parts.contains words)

private def branches53 : List (ObjectId × Option ObjectId × ObjectId) :=
  [(complianceDuty.compliance, none, constitutionalSupremacy.constitution),
   (complianceDuty.compliance, none, complianceDuty.laws),
   (keep, some ⟨GeneralPrinciple.stateNature.subject.id.key⟩, secret),
   (care, some PublicProperty.inviolability.publicCharacter, PublicProperty.inviolability.propertyDomain),
   (observeDiscipline, some LaborAndEmployment.laborRights.labor, CivicEducation.buildCivicCulture.discipline),
   (observeOrder, some publicSphere, civicDuties.order),
   (respect, some RetirementAndSupport.protectRetiredLife.society, CivicEducation.civicAdvocacy.civicVirtue)]
#guard civicDuties.model.expected.duties.effect == (.duty, branches53)
#guard branches53.eraseDups.length == 7 && observeDiscipline != observeOrder && respect != CivicEducation.civicAdvocacy.promoteVirtue
#guard laws != constitutionalSupremacy.nationalLaw && publicSphere != publicCharacter

private def event53 : ObjectId := ⟨"event"⟩
private def person53 : ObjectId := ⟨"person"⟩
private def unrelated53 : ObjectId := ⟨"unrelated"⟩
private def statuses53 : List FactStatus := [.established,.negated,.undetermined]
private def evidence53 (e p : ObjectId) (key : ObjectId × Option ObjectId × ObjectId)
    (s : FactStatus) (event actor act : ObjectId) (modifier : Option ObjectId) (target : ObjectId) :=
  if event == e && actor == p && (act, modifier, target) == key then s else .undetermined
private def membership53 (s : FactStatus) (e p org group : ObjectId) :=
  if e == event53 && p == person53 && org == GeneralPrinciple.stateNature.subject.id &&
      group == PrivateProperty.protectListedOwnership.citizen then s else .undetermined

#guard branches53.all fun key => statuses53.all fun member =>
  statuses53.all fun basis => statuses53.all fun observed =>
    dutiesAt event53 person53 .established (membership53 member)
      (evidence53 event53 person53 key basis) (evidence53 event53 person53 key observed) ==
      branches53.map fun (act, modifier, obj) =>
        let hit := (act, modifier, obj) == key
        (act, modifier, obj, member.and (if hit then basis else .undetermined),
          if hit then observed else .undetermined)

#guard branches53.all fun key => [(event53,unrelated53),(unrelated53,person53)].all fun (e,p) =>
  (dutiesAt event53 person53 .established (membership53 .established)
    (evidence53 e p key .established) (evidence53 e p key .negated)).all
      (fun (_, _, _, applies, actual) => applies == .undetermined && actual == .undetermined)

-- 有负面评价但没有相应个案适用依据。不得据此认定具体违法。
#guard (dutiesAt event53 person53 .established (membership53 .established)
    (fun _ _ _ _ _ => .undetermined)
    (evidence53 event53 person53 (respect, some society, morals) .negated)).getLast? ==
  some (respect, some society, morals, .undetermined, .negated)
#guard (dutiesAt event53 person53 .established (membership53 .established)
    (fun _ _ _ _ _ => .established)
    (evidence53 event53 person53 (CivicEducation.civicAdvocacy.promoteVirtue, some society, morals)
      .established)).all (fun (_, _, _, applies, actual) => applies == .established && actual == .undetermined)
CNLAW-END-TESTS -/
