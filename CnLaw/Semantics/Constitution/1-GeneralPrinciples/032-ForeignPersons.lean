import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：外国人的合法权益和庇护

第一款分别规定境内外国人受保护和遵守法律；第二款另设国家可以授予庇护的情形。
提出请求、存在政治原因和已经获得庇护是不同的事实，不能互相替代。
-/
namespace CnLaw.Semantics.Constitution.ForeignPersons

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article32
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国保护在中国境内的外国人的合法权利和利益，在中国境内的外国人必须遵守中华人民共和国的法律。
  | S protectAndComply source 32 "1"
    -- AI 层级原文：从句｜中华人民共和国保护在中国境内的外国人的合法权利和利益
    | S
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word root_field state : ObjectId := stateNature.subject.id =>
              { explanation := "第一分句的保护主体；不是确定的案件办理机构。", value := .term state }
      -- AI 层级原文：动词短语｜保护在中国境内的外国人的合法权利和利益
      | VERB
        | VERB "保护" =>
            model_word protect : ObjectId := ⟨"cn.constitution.art32.protect"⟩ =>
              { explanation := "保护适用于符合本分句条件的具体合法权利或利益。", value := .term protect }
        -- AI 层级原文：名词短语｜在中国境内的外国人的合法权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜在中国境内的外国人的
          | NOUN .adjunction
            -- AI 层级原文：介词短语·修饰｜在中国境内的
            | ADP .adjunction
              | ADP "在",
                { explanation := "引入属地限定。", value := .term protectAndComply.territory }
              -- AI 层级原文：名词短语｜中国境内
              | NOUN
                | PROPN "中国" =>
                    model_word territoryCountry : ObjectId := stateNature.subject.id =>
                      { explanation := "属地证据要对应中华人民共和国。", value := .term territoryCountry }
                | NOUN "境内" =>
                    model_word territory : ObjectId := ⟨"cn.constitution.art32.withinChina"⟩ =>
                      { explanation := "属地是本款条件；不由外国人身份推出。", value := .term territory }
              | PART "的",
                { explanation := "在中国境内限定受保护的外国人。", value := .term protectAndComply.territory }
            -- AI 层级原文：名词短语｜外国人
            | NOUN export_term foreignPersonTerm
              | ADJ "外国" =>
                  model_word root_field foreignLink : ObjectId := ⟨"cn.constitution.art32.foreignIdentityCharacter"⟩ =>
                    { explanation := "外籍自然人身份单独查证。", value := .term foreignLink }
              | NOUN "人" =>
                  model_word foreignPerson : ObjectId := ⟨"cn.constitution.art32.foreignPerson"⟩ =>
                    { explanation := "外国自然人；不把第十八条的外国企业、组织并入。", value := .term foreignPerson }
              , { description := "境内与外国人身份是两个证据项；无证据不能预设国籍、身份或在境内。" }
            | PART "的",
              { explanation := "权利和利益属于该外国人。", value := .term protectAndComply.foreignPerson }
          -- AI 层级原文：名词短语｜合法权利和利益
          | NOUN
            | ADJ "合法" =>
                model_word lawfulness : ObjectId := ⟨"cn.constitution.art32.lawfulItem"⟩ =>
                  { explanation := "合法同时修饰权利和利益，证据须对应所主张的那一项。", value := .term lawfulness }
            -- AI 层级原文：名词短语｜权利和利益
            | NOUN collect_selected protectedItems
              | NOUN "权利" =>
                  model_word protectedRight : ObjectId := ⟨"cn.constitution.art32.protectedRight"⟩ =>
                    { explanation := "独立核证的受保护对象类别。", value := .term protectedRight }
              | CCONJ "和" []
              | NOUN "利益" .conj =>
                  model_word protectedInterest : ObjectId := ⟨"cn.constitution.art32.protectedInterest"⟩ =>
                    { explanation := "独立核证的受保护对象类别。", value := .term protectedInterest }
        , { description := "合法同时限定权利和利益；查清一项权利是否合法，不等于核实所有其他权益。",
            formalization := fun node =>
              model_phrase root_field protection :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, foreignPerson, insideChina, lawfulInterest) =>
                    inScope.and ((foreignPerson.and insideChina).and lawfulInterest)
                  blocked := fun _ => .negated
                  effect := .right } =>
              model_phrase root_field protectionFor :
                (ObjectId → ObjectId → (ObjectId → FactStatus) → FactStatus) :=
                (fun who item evidence =>
                  if who == protectAndComply.state &&
                      (protectAndComply.protectedItems.contains item)
                  then protectAndComply.protection.activeStatus
                    (evidence protectAndComply.protect, evidence protectAndComply.foreignPerson,
                      evidence protectAndComply.territory, evidence protectAndComply.lawfulness)
                  else .negated) =>
              model_phrase rightOfHolder :
                (ObjectId → FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun who scope holder key classify locate lawful =>
                  if who != protectAndComply.state ||
                    !(protectAndComply.protectedItems.contains key)
                  then .negated else
                    protection.activeStatus (scope,
                      classify holder protectAndComply.foreignPerson protectAndComply.foreignLink,
                      locate holder protectAndComply.territoryCountry protectAndComply.territory,
                      lawful holder key protectAndComply.lawfulness)) =>
              model_phrase protectedInFact :
                (ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun holder key evidence =>
                  if protectAndComply.protectedItems.contains key then
                    evidence protectAndComply.state protectAndComply.protect holder key
                  else .negated) => node }
    | PUNCT "，"
    -- AI 层级原文：从句｜在中国境内的外国人必须遵守中华人民共和国的法律
    | S
      -- AI 层级原文：名词短语｜在中国境内的外国人
      | NOUN
        -- AI 层级原文：介词短语·修饰｜在中国境内的
        | ADP .adjunction
          | ADP "在",
            { explanation := "引入守法主体的属地。", value := .term protectAndComply.complianceTerritory }
          -- AI 层级原文：名词短语｜中国境内
          | NOUN
            | PROPN "中国" =>
                model_word complianceCountry : ObjectId := stateNature.subject.id =>
                  { explanation := "守法条款核对同一国家的境内事实。", value := .term complianceCountry }
            | NOUN "境内" =>
                model_word complianceTerritory : ObjectId := protectAndComply.territory =>
                  { explanation := "守法分句也要求境内；不要求当事人另行主张利益。", value := .term complianceTerritory }
          | PART "的",
            { explanation := "在中国境内限定守法主体。", value := .term protectAndComply.compliancePerson }
        -- AI 层级原文：名词短语｜外国人
        | NOUN
          | ADJ "外国" =>
              model_word complianceForeignLink : ObjectId := protectAndComply.foreignLink =>
                { explanation := "守法分句复用同一外国自然人范围。", value := .term complianceForeignLink }
          | NOUN "人" =>
              model_word compliancePerson : ObjectId := protectAndComply.foreignPerson =>
                { explanation := "与保护分句相同的身份类别。", value := .term compliancePerson }
          , { formalization := fun node => use_term protectAndComply.foreignPersonTerm => node }
      -- AI 层级原文：动词短语｜必须遵守中华人民共和国的法律
      | VERB
        | AUX "必须" =>
            model_word mandatory : NKind := .duty =>
              { explanation := "必须遵守是义务。", value := .term mandatory }
        | VERB "遵守" =>
            model_word obey : ObjectId := ⟨"cn.constitution.art32.obey"⟩ =>
              { explanation := "核对遵守中国法律的义务，不从权利主张推出。", value := .term obey }
        -- AI 层级原文：名词短语｜中华人民共和国的法律
        | NOUN
          -- AI 层级原文：名词短语·修饰｜中华人民共和国的
          | NOUN .adjunction
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model_word jurisdiction : ObjectId := stateNature.subject.id =>
                    { explanation := "法律所属国家，区别于守法主体。", value := .term jurisdiction }
            | PART "的",
              { explanation := "限定法律归属。", value := .term protectAndComply.jurisdiction }
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm =>
                model_word complianceLaw : ObjectId := constitutionalSupremacy.nationalLaw =>
                  { explanation := "原文所指为中华人民共和国的法律。", value := .term complianceLaw }
        , { description := "第二分句主体是相同范围的境内外国人；守法义务不以另行主张合法权益为前提。",
            formalization := fun node =>
              model_phrase root_field compliance :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, foreignPerson, insideChina) =>
                    inScope.and (foreignPerson.and insideChina)
                  blocked := fun _ => .negated
                  effect := protectAndComply.mandatory } =>
              model_phrase root_field complianceFor :
                (ObjectId → (ObjectId → FactStatus) → FactStatus) :=
                (fun law evidence =>
                  if law == protectAndComply.complianceLaw then
                    protectAndComply.compliance.activeStatus
                      (evidence protectAndComply.obey, evidence protectAndComply.compliancePerson,
                        evidence protectAndComply.complianceTerritory)
                  else .negated) =>
              model_phrase legalDutyForHolder :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun scope holder law classify locate =>
                  if law != protectAndComply.complianceLaw then .negated else
                    compliance.activeStatus (scope,
                      classify holder protectAndComply.compliancePerson protectAndComply.complianceForeignLink,
                      locate holder protectAndComply.complianceCountry protectAndComply.complianceTerritory)) =>
              model_phrase complianceInFact :
                (ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun person evidence =>
                  evidence person protectAndComply.obey protectAndComply.jurisdiction
                    protectAndComply.complianceLaw) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜中华人民共和国对于因为政治原因要求避难的外国人，可以给予受庇护的权利。
  | S asylum source 32 "2"
    | PROPN "中华人民共和国" =>
        use_term stateNature.prcTerm =>
          model_word root_field state : ObjectId := stateNature.subject.id =>
            { explanation := "可以给予庇护的国家主体，本句没有指定审理程序或机关。",
              value := .term state }
    -- AI 层级原文：动词短语｜对于因为政治原因要求避难的外国人，可以给予受庇护的权利
    | VERB
      -- AI 层级原文：介词短语·修饰｜对于因为政治原因要求避难的外国人
      | ADP .adjunction
        | ADP "对于",
          { explanation := "指明可以给予权利的对象。", value := .term asylum.applicant }
        -- AI 层级原文：名词短语｜因为政治原因要求避难的外国人
        | NOUN
          -- AI 层级原文：动词短语·修饰｜因为政治原因要求避难的
          | VERB .adjunction
            -- AI 层级原文：介词短语·修饰｜因为政治原因
            | ADP .adjunction
              | ADP "因为",
                { explanation := "政治原因限定要求避难。", value := .term asylum.politicalGround }
              -- AI 层级原文：名词短语｜政治原因
              | NOUN
                | ADJ "政治" =>
                    model_word political : ObjectId := ⟨"cn.constitution.art32.politicalCharacter"⟩ =>
                      { explanation := "限定请求的原因属于政治因素。", value := .term political }
                | NOUN "原因" =>
                    model_word politicalGround : ObjectId := ⟨"cn.constitution.art32.politicalGround"⟩ =>
                      { explanation := "关联的是本人的避难请求原因，不是国家作出授予的原因。", value := .term politicalGround }
            | VERB
              | VERB "要求" =>
                  model_word asylumRequest : ObjectId := ⟨"cn.constitution.art32.asylumRequest"⟩ =>
                    { explanation := "所请求的是避难；请求不能代替给予庇护的事实。", value := .term asylumRequest }
              | VERB "避难" =>
                  model_word refuge : ObjectId := ⟨"cn.constitution.art32.refugeSought"⟩ =>
                    { explanation := "被请求的是避难；与实际授予的权利分开。", value := .term refuge }
            | PART "的",
              { explanation := "请求行为限定申请人。", value := .term asylum.asylumRequest }
          -- AI 层级原文：名词短语｜外国人
          | NOUN
            | ADJ "外国" =>
                model_word applicantForeignLink : ObjectId := protectAndComply.foreignLink =>
                  { explanation := "复用外国人身份条件，不从第一款引入属地限制。", value := .term applicantForeignLink }
            | NOUN "人" =>
                model_word applicant : ObjectId := protectAndComply.foreignPerson =>
                  { explanation := "复用本条第一款的外国自然人类别，不继承境内条件。", value := .term applicant }
            , { formalization := fun node => use_term protectAndComply.foreignPersonTerm => node }
      | PUNCT "，"
      | AUX "可以" =>
          model_word discretion : NKind := .permission =>
            { explanation := "可以授予，不是必须授予。", value := .term discretion }
      | VERB "给予" =>
          model_word decision : ObjectId := ⟨"cn.constitution.art32.asylumGrant"⟩ =>
            { explanation := "实际有效的授予另待核证，不由申请成立推出。", value := .term decision }
      -- AI 层级原文：名词短语｜受庇护的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜受庇护的
        | VERB .adjunction
          | AUX "受",
            { explanation := "申请人是庇护的接受者。", value := .term asylum.shelter }
          | VERB "庇护" =>
              model_word shelter : ObjectId := ⟨"cn.constitution.art32.shelter"⟩ =>
                { explanation := "受庇护是权利内容，不由申请成立推出。", value := .term shelter }
          | PART "的",
            { explanation := "受庇护限定权利的内容。", value := .term asylum.shelter }
        | NOUN "权利" =>
            model_word right : ObjectId := ⟨"cn.constitution.art32.rightToAsylum"⟩ =>
              { explanation := "实际赋权须另有有效授予事实。", value := .term right }
      , { description := "国家可以授予；提出符合本条描述的请求并不自动取得权利，也不从第一款抄入未重述的属地条件。",
          formalization := fun node =>
            model_phrase root_field grant :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, foreignPerson, requested, politicalGround) =>
                  inScope.and ((foreignPerson.and requested).and politicalGround)
                blocked := fun _ => .negated
                effect := asylum.discretion } =>
            model_phrase root_field grantFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun who inScope evidence =>
                if who == asylum.state then
                  asylum.grant.activeStatus
                    (inScope, evidence asylum.applicant, evidence asylum.asylumRequest,
                      evidence asylum.politicalGround)
                else .negated) =>
            model_phrase root_field conferred :
              (FactStatus × FactStatus → FactStatus) :=
              (fun (applicableScope, effectiveGrant) => applicableScope.and effectiveGrant) =>
            model_phrase root_field conferredFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun who inScope evidence =>
                asylum.conferred (asylum.grantFor who inScope evidence, evidence asylum.decision)) =>
            model_phrase considerRequest :
              (ObjectId → FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × FactStatus) :=
              (fun who scope person request identity requested motivated granted =>
                let eligible := if who == asylum.state then
                  asylum.grant.activeStatus
                    (scope, identity person asylum.applicant asylum.applicantForeignLink,
                     requested person request asylum.asylumRequest asylum.refuge,
                     motivated person request asylum.asylumRequest asylum.politicalGround asylum.political)
                  else .negated
                (eligible, eligible.and (granted person request asylum.decision asylum.shelter asylum.right))) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignPersons

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ForeignPersons

private def sentences := article32.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def territorial := protectAndComply.model.expected
#guard territorial.protection.effect == .right
#guard territorial.compliance.effect == .duty
#guard territorial.protection.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard territorial.compliance.activeStatus (.established, .established, .established) == .established
#guard territorial.protection.activeStatus (.established, .established, .negated, .established) == .negated
#guard territorial.compliance.activeStatus (.established, .established, .undetermined) == .undetermined

private def decision := asylum.model.expected
#guard decision.grant.effect == .permission
#guard decision.grant.activeStatus (.established, .established, .established, .established) == .established
#guard decision.grant.activeStatus (.established, .established, .negated, .established) == .negated
#guard decision.grant.activeStatus (.established, .established, .established, .undetermined) == .undetermined
#guard decision.conferred (.established, .undetermined) == .undetermined
#guard decision.conferred (.established, .negated) == .negated
#guard decision.conferred (.established, .established) == .established

open CnLaw.Objects

#guard protectAndComply.termEntries.any (fun row => row.declaresTerm && row.spelling == "外国人")
#guard asylum.termEntries.any (fun row => !row.declaresTerm && row.spelling == "外国人")

private def protection := territorial.protectionFor
private def compliance := territorial.complianceFor
#guard protection protectAndComply.state protectAndComply.protectedRight
  (fun key => if key == protectAndComply.lawfulness then .undetermined else .established) == .undetermined
#guard protection protectAndComply.state protectAndComply.protectedInterest
  (fun key => if key == protectAndComply.territory then .negated else .established) == .negated
#guard protection protectAndComply.state ⟨"unlisted"⟩ (fun _ => .established) == .negated
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.lawfulness then .negated else .established) == .established
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.complianceTerritory then .undetermined else .established) == .undetermined

#guard decision.grantFor asylum.state .established (fun key =>
  if key == asylum.politicalGround then .undetermined else .established) == .undetermined
#guard decision.grantFor asylum.state .established (fun key =>
  if key == protectAndComply.territory then .negated else .established) == .established
#guard decision.grantFor ⟨"other"⟩ .established (fun _ => .established) == .negated
#guard decision.conferredFor asylum.state .established (fun key =>
  if key == asylum.decision then .undetermined else .established) == .undetermined

private def claimant : ObjectId := ⟨"case.claimant"⟩
private def requestOne : ObjectId := ⟨"case.request-one"⟩
private def requestTwo : ObjectId := ⟨"case.request-two"⟩

private def linkedRequest (motivatedRequest effectiveGrant : ObjectId) :=
  asylum.considerRequest asylum.state .established claimant requestOne
    (fun person category aspect => if person == claimant && category == asylum.applicant &&
      aspect == asylum.applicantForeignLink then .established else .negated)
    (fun person request action objective =>
      if person == claimant && request == requestOne && action == asylum.asylumRequest && objective == asylum.refuge
        then .established else .negated)
    (fun person request action reason nature =>
      if person == claimant && request == motivatedRequest && action == asylum.asylumRequest &&
        reason == asylum.politicalGround && nature == asylum.political then .established else .undetermined)
    (fun person request act content right =>
      if person == claimant && request == effectiveGrant && act == asylum.decision &&
        content == asylum.shelter && right == asylum.right then .established else .undetermined)
#guard linkedRequest requestOne requestOne == (.established, .established)
#guard linkedRequest requestTwo requestOne == (.undetermined, .undetermined)
#guard linkedRequest requestOne requestTwo == (.established, .undetermined)

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  if row.source.provision.paragraph == "1" then
    groups.contains ["在中国境内的外国人的", "合法权利和利益"] &&
    groups.contains ["合法", "权利和利益"] &&
    groups.contains ["在中国境内的外国人", "必须遵守中华人民共和国的法律"] &&
    groups.contains ["必须", "遵守", "中华人民共和国的法律"]
  else
    groups.contains ["因为政治原因", "要求避难", "的"] &&
    groups.contains ["因为政治原因要求避难的", "外国人"] &&
    groups.contains ["受庇护的", "权利"]

open CnLaw.Semantics.Constitution
#guard protectAndComply.protectedItems ==
  [protectAndComply.protectedRight, protectAndComply.protectedInterest]

private def identityFor (holder category aspect : ObjectId) : FactStatus :=
  if holder == claimant && category == protectAndComply.foreignPerson &&
    aspect == protectAndComply.foreignLink then .established else .undetermined

private def presenceEvidence (status : FactStatus) (holder : ObjectId) (country : OrgId)
    (location : ObjectId) : FactStatus :=
  if holder == claimant && country == GeneralPrinciple.stateNature.subject.id &&
    location == protectAndComply.territory then status else .undetermined

private def covered (who : OrgId) (holder key : ObjectId) (inside : FactStatus) :=
  protectAndComply.rightOfHolder who .established holder key identityFor (presenceEvidence inside)
    fun person item basis =>
      if person == claimant && item == protectAndComply.protectedInterest &&
        basis == protectAndComply.lawfulness then .established else .undetermined

private def dutyOf (holder law : ObjectId) (inside : FactStatus) :=
  protectAndComply.legalDutyForHolder .established holder law identityFor (presenceEvidence inside)

#guard [.established, .negated, .undetermined].all fun status =>
  covered GeneralPrinciple.stateNature.subject.id claimant protectAndComply.protectedInterest status == status &&
  dutyOf claimant RuleOfLaw.constitutionalSupremacy.nationalLaw status == status
#guard covered protectAndComply.state claimant protectAndComply.protectedRight .established == .undetermined
#guard covered ⟨"other"⟩ claimant protectAndComply.protectedInterest .established == .negated
#guard dutyOf ⟨"other"⟩ protectAndComply.complianceLaw .established == .undetermined
#guard dutyOf claimant asylum.right .established == .negated

-- 规范适用与实际保护、实际守法分开取证。
private def observedProtection (key : ObjectId) :=
  protectAndComply.protectedInFact claimant key fun who act person item =>
    if who == GeneralPrinciple.stateNature.subject.id && act == protectAndComply.protect &&
       person == claimant && item == protectAndComply.protectedRight then .established else .undetermined
#guard observedProtection protectAndComply.protectedRight == .established
#guard observedProtection protectAndComply.protectedInterest == .undetermined
#guard observedProtection asylum.right == .negated
#guard [.established, .negated, .undetermined].all fun status =>
  protectAndComply.complianceInFact claimant (fun person act country law =>
    if person == claimant && act == protectAndComply.obey &&
       country == GeneralPrinciple.stateNature.subject.id &&
       law == RuleOfLaw.constitutionalSupremacy.nationalLaw then status else .undetermined) == status
CNLAW-END-TESTS -/
