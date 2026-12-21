import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

/-!
# 宪法第二章：通信自由和通信秘密

两项权利分别受保护。第二句的「除……外」只排除一般禁止在特定
通信检查上的适用，不自行提供授权或认定行为合法。事由、机关、程序
均须核对同一行为；缺证不当成例外已成立或已被排除。
-/
namespace CnLaw.Semantics.Constitution.CommunicationsProtection

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.PersonalFreedom

formalized_article article40
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的通信自由和通信秘密受法律的保护。
  | S protectCommunication source 40 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的通信自由和通信秘密
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word country : ObjectId := stateNature.subject.id =>
                  { explanation := "限定为中华人民共和国公民。", value := .term country }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word citizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "两项通信权利适用的公民主体。", value := .term citizen }
        | PART "的",
          { explanation := "两项权利均归该公民。", value := .term protectCommunication.citizen }
      -- AI 层级原文：名词短语｜通信自由和通信秘密
      | NOUN collect_selected rights
        -- AI 层级原文：名词短语｜通信自由
        | NOUN export_term communicationFreedomTerm
          | NOUN "通信" =>
              model_word root_field communication : ObjectId := ⟨"cn.constitution.art40.communication"⟩ =>
                { explanation := "两项权利共同的通信范围；不自行将某种传播方式纳入或排除。",
                  value := .term communication }
          | NOUN "自由" =>
              model_word freedom : ObjectId := ⟨"cn.constitution.art40.freedom"⟩ =>
                { explanation := "通信自由是一项独立权利，不同于通信秘密。", value := .term freedom }
        | CCONJ "和" []
        -- AI 层级原文：名词短语｜通信秘密
        | NOUN .conj export_term communicationSecrecyTerm
          | NOUN "通信" =>
              model_word secrecyScope : ObjectId := protectCommunication.communication =>
                { explanation := "与通信自由共用通信范围，不把两项权利合并。", value := .term secrecyScope }
          | NOUN "秘密" =>
              model_word secrecy : ObjectId := ⟨"cn.constitution.art40.secrecy"⟩ =>
                { explanation := "通信秘密受保护，不以一并侵犯通信自由为前提。", value := .term secrecy }
    -- AI 层级原文：动词短语｜受法律的保护
    | VERB
      | AUX "受",
        { explanation := "保护依据为法律。", value := .term protectCommunication.law }
      -- AI 层级原文：名词短语·修饰｜法律的
      | NOUN .adjunction
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word root_field law : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "保护由法律落实，本句不规定每一种救济。", value := .term law }
        | PART "的",
          { explanation := "法律所给的保护。", value := .term protectCommunication.law }
      | VERB "保护" =>
          model_word rightModality : NKind := .right =>
            { explanation := "确认两项受保护的权利。", value := .term rightModality }
      , { formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × List ObjectId) FactStatus) :=
              { applies := fun (scope, citizen) => scope.and citizen
                blocked := fun _ => .negated
                effect := (protectCommunication.rightModality,
                  protectCommunication.rights.map Prod.snd) } =>
            model_phrase root_field protectionFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun right scope identity =>
                if protection.effect.2.contains right then
                  protection.activeStatus (scope, identity protectCommunication.citizen)
                else .negated) =>
            model_phrase protectedAt :=
              (fun (Time : Type) (instant : Time) (person right : ObjectId) (scope : FactStatus)
                  (classify : Time → ObjectId → ObjectId → ObjectId → FactStatus) =>
                protectionFor right scope (classify instant person protectCommunication.country)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜除因国家安全或者追查刑事犯罪的需要，由公安机关或者检察机关依照法律规定的程序对通信进行检查外，任何组织或者个人不得以任何理由侵犯公民的通信自由和通信秘密。
  | S noCommunicationInterference source 40 "1"
    -- AI 层级原文：从句｜除因国家安全或者追查刑事犯罪的需要，由公安机关或者检察机关依照法律规定的程序对通信进行检查外
    | S
      | ADP "除",
        { explanation := "引出针对本次通信检查的限定例外。", value := .term noCommunicationInterference.inspection }
      -- AI 层级原文：介词短语·修饰｜因国家安全或者追查刑事犯罪的需要
      | ADP .adjunction
        | ADP "因",
          { explanation := "须出于原文列举的需要。", value := .term noCommunicationInterference.need }
        -- AI 层级原文：名词短语｜国家安全或者追查刑事犯罪的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜国家安全或者追查刑事犯罪的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜国家安全或者追查刑事犯罪
            | NOUN
              -- AI 层级原文：名词短语｜国家安全
              | NOUN
                | NOUN "国家" =>
                    model_word securityCountry : ObjectId := stateNature.subject.id =>
                      { explanation := "国家是安全的归属方，不是检查的实际实施机关。",
                        value := .term securityCountry }
                | NOUN "安全" =>
                    model_word root_field nationalSecurity : ObjectId := ⟨"cn.constitution.art28.nationalSecurity"⟩ =>
                      { explanation := "1982 年即见于本句；第二十八条到 1999 年才沿用该概念。",
                        value := .term nationalSecurity }
                , { formalization := fun node =>
                      export_term _root_.CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm => node }
              | CCONJ "或者" =>
                  model_word eitherNeed : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                    { explanation := "两类需要择一即可；这一选择不免除机关和程序条件。",
                      value := .term eitherNeed }
              -- AI 层级原文：动词短语｜追查刑事犯罪
              | VERB .conj
                | VERB "追查" =>
                    model_word investigation : ObjectId := ⟨"cn.constitution.art40.criminalInvestigation"⟩ =>
                      { explanation := "作为通信检查的调查需要，不等于个案已有有罪判决。",
                        value := .term investigation }
                | NOUN "刑事犯罪" =>
                    model_word criminalMatter : ObjectId := ⟨"cn.constitution.art40.criminalMatter"⟩ =>
                      { explanation := "限定追查属于刑事犯罪事项，不把民事、行政事项直接纳入。",
                        value := .term criminalMatter }
            | PART "的",
              { explanation := "需要统摄两项事由。", value := .term noCommunicationInterference.need }
          | NOUN "需要" =>
              model_word need :
                ((ObjectId → Option ObjectId → FactStatus) → ObjectId → Option ObjectId → FactStatus) :=
                (fun evidence ground object => evidence ground object) =>
                { explanation := "要求同一检查有这类实际需要；不是事由字样一出现就成立。",
                  value := .term need }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜由公安机关或者检察机关
      | ADP .adjunction
        | ADP "由",
          { explanation := "限定检查的实施机关。", value := .term noCommunicationInterference.eitherOrgan }
        -- AI 层级原文：名词短语｜公安机关或者检察机关
        | NOUN collect_selected organs
          | PROPN "公安机关" =>
              model_word police : OrgType := arrestProtection.publicSecurityOrganization =>
                { explanation := "复用公安机关类别；个案实施主体须另核。", value := .term police }
          | CCONJ "或者" =>
              model_word eitherOrgan : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                { explanation := "同一次检查由公安机关或检察机关实施。", value := .term eitherOrgan }
          | PROPN "检察机关" .conj =>
              model_word procuratorate : OrgType := arrestProtection.procuratorateOrganization =>
                { explanation := "由检察机关实施是另一机关分支，不等于检察机关作过决定即可。",
                  value := .term procuratorate }
      -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
      | ADP .adjunction
        | ADP "依照",
          { explanation := "检查须遵循该程序。", value := .term noCommunicationInterference.procedure }
        -- AI 层级原文：名词短语｜法律规定的程序
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律规定的
          | NOUN .adjunction
            | NOUN "法律" =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model_word procedureSource : ObjectId := protectCommunication.law =>
                    { explanation := "程序的依据必须是法律规定。", value := .term procedureSource }
            | VERB "规定" =>
                model_word prescription : ObjectId := ⟨"cn.constitution.art40.prescription"⟩ =>
                  { explanation := "法律须规定该程序，不由本句拟制一套程序。", value := .term prescription }
            | PART "的",
              { explanation := "法律规定的是所遵循的程序。", value := .term noCommunicationInterference.prescription }
          | NOUN "程序" =>
              model_word procedure : ObjectId := ⟨"cn.constitution.art40.legallyPrescribedProcedure"⟩ =>
                { explanation := "核验本次检查实际遵循的法定程序。", value := .term procedure }
      -- AI 层级原文：动词短语｜对通信进行检查
      | VERB
        -- AI 层级原文：介词短语·修饰｜对通信
        | ADP .adjunction
          | ADP "对",
            { explanation := "检查对象是通信。", value := .term noCommunicationInterference.inspectedObject }
          | NOUN "通信" =>
              model_word inspectedObject : ObjectId := protectCommunication.communication =>
                { explanation := "例外对象只限通信。", value := .term inspectedObject }
        | VERB "进行" =>
            model_word carriesOut : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun actual act target => actual act target) =>
              { explanation := "核实施行检查及其通信对象，而非仅拟议、申请或批准。",
                value := .term carriesOut }
        | VERB "检查" =>
            model_word inspection : ObjectId := ⟨"cn.constitution.art40.communicationsInspection"⟩ =>
              { explanation := "须为本次通信检查，不能借同一机关的其他检查来排除禁止。",
                value := .term inspection }
      | PART "外",
        { explanation := "至此结束检查例外，不扩及其他行为。", value := .term noCommunicationInterference.inspection }
    | PUNCT "，"
    -- AI 层级原文：名词短语｜任何组织或者个人
    | NOUN
      | DET "任何" =>
          model_word allActors : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "及于两类主体。", value := .term allActors }
      -- AI 层级原文：名词短语｜组织或者个人
      | NOUN collect_selected actors
        | NOUN "组织" =>
            model_word organization : ObjectId := ⟨"cn.constitution.art40.organization"⟩ =>
              { explanation := "一般禁止的主体之一，不以属于实施检查的机关为前提。",
                value := .term organization }
        | CCONJ "或者" []
        | NOUN "个人" .conj =>
            model_word individual : ObjectId := ⟨"cn.constitution.art40.individual"⟩ =>
              { explanation := "一般禁止同样适用于个人。", value := .term individual }
    -- AI 层级原文：动词短语｜不得以任何理由侵犯公民的通信自由和通信秘密
    | VERB
      | AUX "不得" =>
          model_word banModality : NKind := .prohibition =>
            { explanation := "排除同一行为适用所列例外后，禁止侵犯任一受保护权利。",
              value := .term banModality }
      -- AI 层级原文：介词短语·修饰｜以任何理由
      | ADP .adjunction
        | ADP "以",
          { explanation := "理由不能扩大例外。", value := .term noCommunicationInterference.reasons }
        -- AI 层级原文：名词短语｜任何理由
        | NOUN
          | DET "任何" =>
              model_word allReasons : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "不因理由不同而免除禁令。", value := .term allReasons }
          | NOUN "理由" =>
              model_word reasons : ObjectId := ⟨"cn.constitution.art40.otherReasons"⟩ =>
                { explanation := "一般理由不能扩大本句列出的例外。", value := .term reasons }
      | VERB "侵犯" =>
          model_word disjunction : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
            { explanation := "侵犯任一项权利即满足本句行为范围。", value := .term disjunction }
      -- AI 层级原文：名词短语｜公民的通信自由和通信秘密
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "确认被侵犯权利所属的公民，不是行为人的身份。",
                    value := .term citizen }
          | PART "的",
            { explanation := "公民是两项权利的享有者。", value := .term noCommunicationInterference.citizen }
        -- AI 层级原文：名词短语｜通信自由和通信秘密
        | NOUN collect_selected rights
          -- AI 层级原文：名词短语｜通信自由
          | NOUN
            | NOUN "通信" =>
                model_word freedomScope : ObjectId := protectCommunication.communication =>
                  { explanation := "同一通信类型的自由。", value := .term freedomScope }
            | NOUN "自由" =>
                model_word freedom : ObjectId := protectCommunication.freedom =>
                  { explanation := "复用首句的自由。", value := .term freedom }
            , { formalization := fun node => use_term protectCommunication.communicationFreedomTerm => node }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜通信秘密
          | NOUN .conj
            | NOUN "通信" =>
                model_word secrecyScope : ObjectId := protectCommunication.communication =>
                  { explanation := "同一通信类型的秘密。", value := .term secrecyScope }
            | NOUN "秘密" =>
                model_word secrecy : ObjectId := protectCommunication.secrecy =>
                  { explanation := "复用首句的秘密。", value := .term secrecy }
            , { formalization := fun node => use_term protectCommunication.communicationSecrecyTerm => node }
      , { formalization := fun node =>
            model_phrase root_field prohibition :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × (ObjectId → FactStatus) × (ObjectId → ObjectId → FactStatus) ×
                 (ObjectId → ObjectId → FactStatus) × (ObjectId → Option ObjectId → FactStatus) ×
                 (OrgType → FactStatus) × (ObjectId → ObjectId → ObjectId → FactStatus))
                NKind FactStatus) :=
              { applies := fun (scope, citizen, actorIs, infringes, _, _, _, _) =>
                  let actor := FactStatus.any (noCommunicationInterference.actors.map actorIs)
                  let infringed := noCommunicationInterference.rights.map fun (object, right) =>
                    infringes object right
                  if noCommunicationInterference.allActors == .universal &&
                      noCommunicationInterference.allReasons == .universal then
                    scope.and (citizen.and (actor.and
                      (infringed.foldr noCommunicationInterference.disjunction .negated)))
                  else .undetermined
                blocked := fun (_, _, _, _, constitutes, necessaryFor, byOrgan, follows) =>
                  let need := noCommunicationInterference.eitherNeed
                    (noCommunicationInterference.need necessaryFor noCommunicationInterference.nationalSecurity none)
                    (noCommunicationInterference.need necessaryFor noCommunicationInterference.investigation
                      (some noCommunicationInterference.criminalMatter))
                  let organ := (noCommunicationInterference.organs.map byOrgan).foldr
                    noCommunicationInterference.eitherOrgan .negated
                  let inspected := noCommunicationInterference.carriesOut constitutes
                    noCommunicationInterference.inspection noCommunicationInterference.inspectedObject
                  let procedure := follows noCommunicationInterference.procedureSource
                    noCommunicationInterference.prescription noCommunicationInterference.procedure
                  inspected.and (need.and (organ.and procedure))
                effect := noCommunicationInterference.banModality } =>
            model_phrase prohibitionAt :=
              (fun (Time : Type) (instant : Time) (event actor holder message : ObjectId) (scope : FactStatus)
                  (classify : Time → ObjectId → ObjectId → ObjectId → FactStatus)
                  (actorIs : Time → ObjectId → ObjectId → FactStatus)
                  (load : Time → ObjectId → ObjectId → ObjectId → ObjectId → _) =>
                let citizen := classify instant holder protectCommunication.country noCommunicationInterference.citizen
                prohibition.activeStatus (scope, citizen, actorIs instant actor,
                  load instant event actor holder message)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CommunicationsProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.CommunicationsProtection

/-- The callback-based facts are gathered for one actor, act, communication, and instant. -/
private structure CommunicationCase where
  inScope : FactStatus
  citizen : FactStatus
  actorIs : ObjectId → FactStatus
  infringes : ObjectId → FactStatus
  constitutes : ObjectId → ObjectId → FactStatus
  necessaryFor : ObjectId → Option ObjectId → FactStatus
  byOrgan : OrgType → FactStatus
  follows : ObjectId → ObjectId → ObjectId → FactStatus

/-- The queried event and its parties do not vary between applicability and exception. -/
private structure CommunicationKey (Time : Type) where
  instant : Time
  event : ObjectId
  actor : ObjectId
  rightHolder : ObjectId
  communication : ObjectId
  deriving DecidableEq

private def sentences := article40.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_94.rules
private def rights := protectCommunication.model.expected.protection
private def ban := noCommunicationInterference.model.expected.prohibition

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def independentWritten : List String :=
  national.map fun entry =>
    if entry.kind == .prohibition then "除" ++ String.intercalate "，" entry.exc ++ "外，" ++ entry.quote
    else entry.quote
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun text =>
  (sentences.filter (·.source.quotation == text)).length == 6)
#guard national.map (·.kind) == [rights.effect.1, ban.effect]
#guard rights.effect.2.length == 2
#guard rights.effect.2.eraseDups.length == 2
#guard rights.effect.2.all (fun right =>
  protectCommunication.protectionFor right .established (fun key =>
    if key == protectCommunication.citizen then .established else .negated) == .established)
#guard noCommunicationInterference.termEntries.any (fun row => !row.declaresTerm && row.spelling == "通信自由")
#guard noCommunicationInterference.termEntries.any (fun row => !row.declaresTerm && row.spelling == "通信秘密")
private def CommunicationCase.evidence (f : CommunicationCase) :=
  ((fun object right => if object == protectCommunication.communication then f.infringes right
    else .undetermined), f.constitutes, f.necessaryFor, f.byOrgan, f.follows)
private def CommunicationCase.inputs (f : CommunicationCase) :=
  (f.inScope, f.citizen, f.actorIs, f.evidence)
private def active40 (f : CommunicationCase) := ban.activeStatus f.inputs
private def blocked40 (f : CommunicationCase) := ban.blocked f.inputs

private def base : CommunicationCase :=
  { inScope := .established
    citizen := .established
    actorIs := fun k => if k == noCommunicationInterference.individual then .established else .negated
    infringes := fun k => if k == noCommunicationInterference.secrecy then .established else .negated
    constitutes := fun act object =>
      if act == noCommunicationInterference.inspection &&
        object == noCommunicationInterference.inspectedObject then .established else .negated
    necessaryFor := fun ground detail =>
      if ground == noCommunicationInterference.nationalSecurity && detail.isNone
      then .established else .negated
    byOrgan := fun kind => if kind == noCommunicationInterference.police then .established else .negated
    follows := fun law prescription procedure =>
      if law == noCommunicationInterference.procedureSource &&
        prescription == noCommunicationInterference.prescription &&
        procedure == noCommunicationInterference.procedure then .established else .negated }

#guard blocked40 base == .established
#guard active40 base == .negated
#guard blocked40 {base with
  necessaryFor := fun ground detail =>
    if ground == noCommunicationInterference.investigation &&
      detail == some noCommunicationInterference.criminalMatter then .established else .negated
  byOrgan := fun kind => if kind == noCommunicationInterference.procuratorate then .established else .negated
  } == .established
#guard active40 {base with follows := fun _ _ _ => .undetermined} == .undetermined
#guard active40 {base with byOrgan := fun _ => .undetermined} == .undetermined
#guard active40 {base with necessaryFor := fun _ _ => .undetermined} == .undetermined
#guard active40 {base with constitutes := fun _ _ => .undetermined} == .undetermined
#guard active40 {base with follows := fun _ _ _ => .negated} == .established
#guard active40 {base with byOrgan := fun _ => .negated} == .established
#guard active40 {base with necessaryFor := fun _ _ => .negated} == .established
#guard active40 {base with constitutes := fun _ _ => .negated} == .established
#guard active40 {base with citizen := .undetermined, follows := fun _ _ _ => .negated} == .undetermined
#guard active40 {base with
  infringes := fun k => if k == noCommunicationInterference.freedom then .established else .negated
  follows := fun _ _ _ => .negated } == .established
#guard active40 {base with
  infringes := fun _ => .negated
  follows := fun _ _ _ => .negated } == .negated

private def key : CommunicationKey Nat := ⟨1, ⟨"event"⟩, ⟨"actor"⟩, ⟨"holder"⟩, ⟨"message"⟩⟩
private def query (k : CommunicationKey Nat) : FactStatus :=
  noCommunicationInterference.prohibitionAt Nat k.instant k.event k.actor k.rightHolder k.communication
    base.inScope (fun _ _ _ _ => base.citizen) (fun _ _ => base.actorIs)
    (fun t e a h m =>
      let current : CommunicationKey Nat := ⟨t, e, a, h, m⟩
      let f := {base with follows := fun law prescription procedure =>
        if current == key then base.follows law prescription procedure else .undetermined}
      f.evidence)
#guard query key == .negated
#guard query { key with event := ⟨"another-action"⟩ } == .undetermined
#guard query { key with actor := ⟨"another-actor"⟩ } == .undetermined
#guard query { key with rightHolder := ⟨"another-holder"⟩ } == .undetermined
#guard query { key with communication := ⟨"another-message"⟩ } == .undetermined
#guard query { key with instant := 2 } == .undetermined
#print axioms noCommunicationInterference.prohibitionAt

#guard noCommunicationInterference.termEntries.any (fun row =>
  row.declaresTerm && row.spelling == "国家安全" && row.source.provision.edition == "1982-12-04")

open Lean Elab Command in
run_cmd do
  let termKey := CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm.declaration
  -- findModuleOf? checks existence first. Only a declaration in this live
  -- document has no import index; the expected owner remains the same.
  let owner := (← findModuleOf? termKey).getD (← getEnv).mainModule
  unless owner ==
      `CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection» do
    throwError "wrong module for the retained public term identifier"

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.quotation.startsWith "除")).all fun row =>
  row.tree.constituentSpans.any fun exception =>
    (spanText row exception.span).startsWith "除因" &&
    (spanText row exception.span).endsWith "进行检查外" &&
    row.tree.constituentSpans.any (fun main =>
      (spanText row main.span).startsWith "不得以任何理由" && main.parent == exception.parent)

open CnLaw.Semantics.Constitution
open noCommunicationInterference
#guard sentences.all fun row =>
  let same := sentences.filter (·.source.provision.edition == row.source.provision.edition)
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  row.source.provision.paragraph == "1" && same.map (·.source.quotation) == independentWritten &&
    groups.contains ["通信自由", "和", "通信秘密"] &&
    (if row.source.quotation.startsWith "除" then
      groups.contains ["国家安全或者追查刑事犯罪的", "需要"] &&
      groups.contains ["国家安全", "或者", "追查刑事犯罪"] &&
      groups.contains ["追查", "刑事犯罪"] && groups.contains ["公安机关", "或者", "检察机关"] &&
      groups.contains ["依照", "法律规定的程序"] && groups.contains ["法律规定的", "程序"] && groups.contains ["对通信", "进行", "检查"] &&
      groups.contains ["任何", "组织或者个人"] && groups.contains ["以", "任何理由"] &&
      groups.contains ["公民的", "通信自由和通信秘密"]
    else groups.contains ["中华人民共和国公民的", "通信自由和通信秘密"] &&
      groups.contains ["受", "法律的", "保护"])

private def states40 : List FactStatus := [.established, .negated, .undetermined]
#guard protectCommunication.rights == noCommunicationInterference.rights
#guard protectCommunication.rights == [(protectCommunication.communication, ⟨"cn.constitution.art40.freedom"⟩),
  (protectCommunication.communication, ⟨"cn.constitution.art40.secrecy"⟩)]
#guard actors == [⟨"cn.constitution.art40.organization"⟩, ⟨"cn.constitution.art40.individual"⟩]
#guard organs == [CnLaw.Semantics.OrganizationAuthority.publicSecurityType,
  CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType]
#guard securityCountry == protectCommunication.country
#guard procedureSource == RuleOfLaw.constitutionalSupremacy.nationalLaw
#guard nationalSecurity == ⟨"cn.constitution.art28.nationalSecurity"⟩
#guard allActors == .universal && allReasons == .universal

-- 机关身份、程序和检查事实各自独立。单有事由不能排除一般禁止。
#guard states40.all fun security => states40.all fun criminal =>
  states40.all fun policeStatus => states40.all fun procuratorStatus =>
  states40.all fun inspected => states40.all fun lawfulProcedure =>
    let f := { base with
      necessaryFor := fun ground detail =>
        if ground == nationalSecurity && detail.isNone then security
        else if ground == investigation && detail == some criminalMatter then criminal else .undetermined
      byOrgan := fun kind =>
        if kind == CnLaw.Semantics.OrganizationAuthority.publicSecurityType then policeStatus
        else if kind == CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType then procuratorStatus
        else .undetermined
      constitutes := fun act obj =>
        if act == inspection && obj == protectCommunication.communication then inspected else .undetermined
      follows := fun law rule process =>
        if law == protectCommunication.law && rule == prescription && process == procedure then lawfulProcedure
        else .undetermined }
    let exception := ((security.or criminal).and (policeStatus.or procuratorStatus)).and
      (lawfulProcedure.and inspected)
    blocked40 f == exception && active40 f == exception.not

#guard states40.all fun scope => states40.all fun holder =>
  states40.all fun org => states40.all fun person =>
  states40.all fun free => states40.all fun secret =>
    let f := { base with
               inScope := scope, citizen := holder
               actorIs := fun kind => if kind == organization then org else if kind == individual then person else .undetermined
               infringes := fun target => if target == freedom then free else if target == secrecy then secret else .undetermined
               constitutes := fun _ _ => .negated }
    active40 f == (scope.and holder).and ((org.or person).and (free.or secret))

private def classify40 (day : Nat) (who : ObjectId) (state : OrgId) (kind : ObjectId) : FactStatus :=
  if day == key.instant && who == key.rightHolder && state == GeneralPrinciple.stateNature.subject.id &&
      kind == PrivateProperty.protectListedOwnership.citizen then .established else .undetermined
#guard [freedom, secrecy].all fun right =>
  protectCommunication.protectedAt Nat 1 key.rightHolder right .established classify40 == .established &&
  protectCommunication.protectedAt Nat 1 key.actor right .established classify40 == .undetermined
#guard protectCommunication.protectedAt Nat 1 key.rightHolder inspection .established classify40 == .negated

private def observed40 (k : CommunicationKey Nat) (act : FactStatus) :=
  prohibitionAt Nat k.instant k.event k.actor k.rightHolder k.communication .established classify40
    (fun day actor kind => if day == 1 && actor == key.actor then base.actorIs kind else .undetermined)
    (fun day event actor holder message =>
      let same := (⟨day, event, actor, holder, message⟩ : CommunicationKey Nat) == key
      let f := {base with constitutes := fun action obj =>
          if same && action == inspection && obj == inspectedObject then act else .undetermined}
      f.evidence)
#guard states40.all fun act => observed40 key act == act.not &&
  observed40 {key with communication := key.event} act == .undetermined
#guard states40.all fun status =>
  let f := {base with necessaryFor := (fun ground detail =>
    if ground == investigation && detail == some reasons then .established else status)}
  blocked40 f == status

-- 同文改挂也须被识别，事由、机关和程序直接限定检查例外。
#guard (sentences.filter (·.source.quotation.startsWith "除")).all fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (String.join ∘ Tree.tokens) ==
      ["除", "因国家安全或者追查刑事犯罪的需要", "，", "由公安机关或者检察机关",
        "依照法律规定的程序", "对通信进行检查", "外"] &&
      (node.children.filter (fun child => match child.value with | .phrase _ .adjunction => true | _ => false)).map (String.join ∘ Tree.tokens) ==
        ["因国家安全或者追查刑事犯罪的需要", "由公安机关或者检察机关", "依照法律规定的程序"]
CNLAW-END-TESTS -/
