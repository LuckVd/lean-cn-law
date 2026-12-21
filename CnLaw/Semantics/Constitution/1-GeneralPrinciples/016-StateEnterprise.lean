import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：国有企业经营自主与民主管理

1993 年两款均由「国营企业」改为「国有企业」，首款不再列原有的两项前提。
不据这处改文断言跨法等义，也不把第二款保障民主管理的方式清单读成封闭列举。
-/
namespace CnLaw.Semantics.Constitution.StateEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article16
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国营企业在服从国家的统一领导和全面完成国家计划的前提下，在法律规定的范围内，有经营管理的自主权。
  | S operateAutonomously source 16 "1"
      ({ conclusion := "在法定范围内，旧版规定附前提的经营管理自主权，1993 年起明定自主经营权。",
         scopeNote := "1993 年删除服从统一领导和全面完成国家计划这两项列明前提，不代表其他法律不设约束。",
         value := operatingAssessment earlier later conditions })
    -- AI 层级原文：名词短语｜国营企业
    | NOUN through .amended1988 bind_selected earlier := (runEnterprise, stateRun)
      | NOUN "国营" =>
          model stateRun : ObjectId := ⟨"cn.constitution.art16.stateRunEnterprise"⟩ =>
              { explanation := "该版适用的企业类别；具体企业身份须查证。"
                value := .term stateRun }
      | NOUN "企业" =>
          model runEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ =>
            { explanation := "旧版的主体仍是企业，须按国营性质核对。", value := .term runEnterprise }
      , { formalization := fun node => export_term stateRunTerm => node }
    -- AI 层级原文：名词短语｜国有企业
    | NOUN retained_from .amended1993 bind_selected later := (ownedEnterprise, stateOwned)
      | NOUN "国有" =>
          model stateOwned : ObjectId := ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ =>
              { explanation := "该版适用的企业类别；具体企业身份须查证。"
                value := .term stateOwned }
      | NOUN "企业" =>
          model ownedEnterprise : ObjectId := operateAutonomously.runEnterprise =>
            { explanation := "新版的主体仍是企业，不能以国有资产代替。", value := .term ownedEnterprise }
      , { formalization := fun node => export_term stateOwnedTerm => node }
    -- AI 层级原文：介词短语·修饰｜在服从国家的统一领导和全面完成国家计划的前提下，
    | ADP .adjunction through .amended1988 bind_selected conditions :=
        ((follow, leadership, leader), (fulfill, plan, planIssuer), unity, precondition, legacyConditions)
      | ADP "在",
          { explanation := "引出同句旧版列明的两项共同前提。", value := .term operateAutonomously.legacyConditions }
      -- AI 层级原文：名词短语｜服从国家的统一领导和全面完成国家计划的前提
      | NOUN
        -- AI 层级原文：动词短语·修饰｜服从国家的统一领导和全面完成国家计划的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜服从国家的统一领导
          | VERB
            | VERB "服从" =>
                model follow : ObjectId := ⟨"cn.constitution.art16.followUnifiedStateLeadership"⟩ =>
                    { explanation := "服从国家统一领导是旧版独立条件。", value := .term follow }
            -- AI 层级原文：名词短语｜国家的统一领导
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国家的
              | NOUN .adjunction
                | NOUN "国家" =>
                    model leader : ObjectId := stateNature.subject.id =>
                      { explanation := "旧版服从的是国家的统一领导。", value := .term leader }
                | PART "的" []
              | ADJ "统一" =>
                  model unity : ObjectId := ⟨"cn.constitution.art16.unifiedLeadership"⟩ =>
                    { explanation := "限定被服从的领导的统一性。", value := .term unity }
              | NOUN "领导" =>
                  model leadership : ObjectId := ⟨"cn.constitution.art16.stateLeadership"⟩ =>
                    { explanation := "旧版第一项前提的客体。", value := .term leadership }
          | CCONJ "和" =>
              model listedForms : (FactStatus → FactStatus → FactStatus × FactStatus) :=
                (fun congress other => (congress, other)) =>
                  { explanation := "保留两支各自证据，核某种方式时不要求两者同时采用。", value := .term listedForms }
          -- AI 层级原文：动词短语｜全面完成国家计划
          | VERB .conj
            | ADV "全面" =>
                model completePlan : ObjectId := ⟨"cn.constitution.art16.fulfillStatePlanCompletely"⟩ =>
                  { explanation := "限定所需完成国家计划的程度，不能以部分完成替代。", value := .term completePlan }
            | VERB "完成" =>
                model fulfill := operateAutonomously.completePlan =>
                    { explanation := "全面完成国家计划是另一项旧版条件。", value := .term fulfill }
            -- AI 层级原文：名词短语｜国家计划
            | NOUN
              | NOUN "国家" =>
                  model planIssuer : ObjectId := stateNature.subject.id =>
                    { explanation := "限定计划所属的主体，而非完成计划的企业。", value := .term planIssuer }
              | NOUN "计划" =>
                  model plan : ObjectId := ⟨"cn.constitution.art16.statePlan"⟩ =>
                    { explanation := "另一旧版前提要求全面完成国家计划。", value := .term plan }
          | PART "的" []
        | NOUN "前提" =>
            model precondition : ObjectId := ⟨"cn.constitution.art16.historicalPreconditions"⟩ =>
              { explanation := "旧版并列的两个前提，不能只查其一。", value := .term precondition }
      | ADP "下" =>
          model legacyConditions : Bool := true =>
            { explanation := "旧版明确要求两项共同成立；此处不引用别条同形的「领导」解释。",
              value := .term legacyConditions }
      | PUNCT "，"
    -- AI 层级原文：动词短语｜在法律规定的范围内，有经营管理的自主权
    | VERB bind_selected operatingAssessment :=
        (fun (earlier later : Option (ObjectId × ObjectId)) (conditions : Option
          ((ObjectId × ObjectId × ObjectId) × (ObjectId × ObjectId × ObjectId) × ObjectId × ObjectId × Bool)) => do
           let [(kind, enterprise)] := [earlier, later].reduceOption | none
           guard (earlier.isSome == conditions.isSome && earlier.isSome == original.isSome &&
             later.isSome == revised.isSome)
           let modality ← match original, revised with
             | some (holding, operation, management, modality), none => do
               guard (holding == operateAutonomously.holding && operation != management)
               pure modality
             | none, some claim => do
               guard (claim.subject == operateAutonomously.oldOperation)
               pure claim.property
             | _, _ => none
           let validConditions : Bool := match conditions with
             | some (_, _, uniform, premise, required) =>
               uniform == operateAutonomously.unity && premise == operateAutonomously.precondition && required
             | none => true
           guard validConditions
           let rule := { (right conditions.isSome) with effect := modality }
           some (enterprise, rule, fun (inScope : FactStatus)
               (category : ObjectId → ObjectId → FactStatus)
               (legal : ObjectId → ObjectId → ObjectId → FactStatus)
               (fulfills : ObjectId → ObjectId → ObjectId → FactStatus) =>
             let (follows, meetsPlan) := match conditions with
               | some ((act, target, leader), (complete, plan, issuer), _, _, _) =>
                 (fulfills act target leader, fulfills complete plan issuer)
               | none => (.established, .established)
             rule.activeStatus (inScope, category kind enterprise,
               withinStatute (prescribedBy statute prescription) legalScope legal, follows, meetsPlan)))
      -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
      | ADP .adjunction
        | ADP "在" =>
            model withinStatute :
              (PropertyAttribution ObjectId ObjectId → ObjectId →
               (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun norm extent evidence => evidence norm.subject norm.property extent) =>
                { explanation := "在与内合读，适用范围须由该法律规定支持。", value := .term withinStatute }
        -- AI 层级原文：名词短语｜法律规定的范围
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律规定的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律" =>
                  model statute : ObjectId := ⟨"cn.constitution.art16.managementStatute"⟩ =>
                    { explanation := "法定范围来自适用的法律。", value := .term statute }
              | NOUN "规定" =>
                  model prescription : ObjectId := ⟨"cn.constitution.art16.managementPrescription"⟩ =>
                    { explanation := "须有适用于经营的规定。", value := .term prescription }
            | PART "的" =>
                model prescribedBy : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  (fun law provision => ⟨law, provision⟩) =>
                    { explanation := "将范围限定在该法所作规定之内。", value := .term prescribedBy }
          | NOUN "范围" =>
              model legalScope : ObjectId := ⟨"cn.constitution.art16.statutoryManagementScope"⟩ =>
                  { explanation := "新版仍须在法律规定的范围内。", value := .term legalScope }
        | ADP "内" =>
            model right :
              (Bool → CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              (fun hasLegacy =>
                { applies := fun (inScope, enterprise, withinLaw, follows, fulfills) =>
                    let legacy := if hasLegacy then follows.and fulfills else .established
                    inScope.and ((enterprise.and withinLaw).and legacy)
                  blocked := fun _ => .negated
                  effect := .right }) =>
                { explanation := "各版均保留法律范围条件；旧版另要求服从统一领导并全面完成国家计划。",
                  value := .term right }
      -- AI 层级原文：动词短语｜，有经营管理的自主权
      | VERB through .amended1988 bind_selected original :=
          (holding, oldOperation, oldManagement, oldRight)
        | PUNCT "，"
        | VERB "有" =>
            model holding : ObjectId := ⟨"cn.constitution.art16.holdsAutonomy"⟩ =>
              { explanation := "动词指向旧版的自主权。", value := .term holding }
        -- AI 层级原文：名词短语｜经营管理的自主权
        | NOUN
          -- AI 层级原文：动词短语·修饰｜经营管理的
          | VERB .adjunction
            | VERB "经营" =>
                model oldOperation : ObjectId := ⟨"cn.constitution.art16.enterpriseOperation"⟩ =>
                  { explanation := "旧版自主权的经营方面。", value := .term oldOperation }
            | VERB "管理" =>
                model oldManagement : ObjectId := ⟨"cn.constitution.art16.enterpriseManagement"⟩ =>
                  { explanation := "旧版自主权的管理方面。", value := .term oldManagement }
            | PART "的" []
          | NOUN "自主权" =>
              model oldRight : NKind := .right =>
                { explanation := "旧版以名词「自主权」明示权利；条件仍由原文限定。"
                  value := .term oldRight }
      -- AI 层级原文：动词短语｜有权自主经营
      | VERB retained_from .amended1993 bind_selected revised := (autonomous operation newRight)
        | AUX "有权" =>
            model newRight : NKind := .right =>
              { explanation := "新版在法定范围内有自主经营的权利。", value := .term newRight }
        | ADV "自主" =>
            model autonomous : (ObjectId → NKind → PropertyAttribution ObjectId NKind) :=
              (fun action modality => ⟨action, modality⟩) =>
                { explanation := "自主限定经营，权利不因此扩张到所有管理事项。", value := .term autonomous }
        | VERB "经营" =>
            model operation : ObjectId := operateAutonomously.oldOperation =>
              { explanation := "新版明确的是在法定范围内自主经营。", value := .term operation }
    | PUNCT "。"

  -- AI 层级原文：句子｜国营企业依照法律规定，通过职工代表大会和其他形式，实行民主管理。
  | S democraticManagement source 16 "2"
      ({ conclusion := "当版所指企业通过职工代表大会和其他形式依法实行民主管理。",
         scopeNote := "方式开放。这里只核某项方式是否适用，不由一项成立推得企业已全面履行职责。",
         value := match earlier, later with
           | some (kind, enterprise), none | none, some (kind, enterprise) =>
             some (managementAssessment kind enterprise)
           | _, _ => none })
    -- AI 层级原文：名词短语｜国营企业
    | NOUN through .amended1988 bind_selected earlier := (runEnterprise, stateRun)
      | NOUN "国营" =>
          model stateRun : ObjectId := operateAutonomously.stateRun =>
              { explanation := "该版适用的企业类别；具体企业身份须查证。"
                value := .term stateRun }
      | NOUN "企业" =>
          model runEnterprise : ObjectId := operateAutonomously.runEnterprise =>
            { explanation := "第二款区分旧版国营企业和新版国有企业。", value := .term runEnterprise }
      , { formalization := fun node => use_term operateAutonomously.stateRunTerm => node }
    -- AI 层级原文：名词短语｜国有企业
    | NOUN retained_from .amended1993 bind_selected later := (ownedEnterprise, stateOwned)
      | NOUN "国有" =>
          model stateOwned : ObjectId := operateAutonomously.stateOwned =>
              { explanation := "该版适用的企业类别；具体企业身份须查证。"
                value := .term stateOwned }
      | NOUN "企业" =>
          model ownedEnterprise : ObjectId := operateAutonomously.runEnterprise =>
            { explanation := "仍须核对具体企业身份。", value := .term ownedEnterprise }
      , { formalization := fun node => use_term operateAutonomously.stateOwnedTerm => node }
    | VERB bind_selected managementAssessment := (fun kind enterprise =>
           (enterprise, democracy, methods, fun (scope : FactStatus)
               (classify legal modes : ObjectId → ObjectId → FactStatus) =>
             let covered := classify kind enterprise
             let represented := (modes congress workers).and (modes congress representation)
             let democratic := via modes democraticCharacter
             let (meeting, other) := listedForms ((democratic congress).and represented)
               ((democratic others).and (modes others openForm))
             (democracy.activeStatus (scope, covered),
               methods (scope.and (covered.and (accordingTo statute law legal)),
                 meeting, other))))
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model accordingTo : (ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun statute provision evidence => evidence statute provision) =>
                { explanation := "所选方式须符合法律规定。", value := .term accordingTo }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model statute : ObjectId := ⟨"cn.constitution.art16.democraticManagementStatute"⟩ =>
                { explanation := "此法源约束实际管理方式。", value := .term statute }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art16.democraticManagementLegalBasis"⟩ =>
                  { explanation := "具体方式合法所依据的规定，区别于实行民主管理的职责。"
                    value := .term law }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜通过职工代表大会和其他形式
      | ADP .adjunction
        | ADP "通过" =>
            model via : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence character form => evidence form character) =>
                { explanation := "实际方式必须具有民主管理性质。", value := .term via }
        -- AI 层级原文：名词短语｜职工代表大会和其他形式
        | NOUN
          -- AI 层级原文：名词短语｜职工代表大会
          | NOUN export_term workersCongressTerm
            | NOUN "职工" =>
                model workers : ObjectId := ⟨"cn.constitution.art16.congressWorkers"⟩ =>
                  { explanation := "大会所代表的职工群体。", value := .term workers }
            | NOUN "代表" =>
                model representation : ObjectId := ⟨"cn.constitution.art16.congressRepresentation"⟩ =>
                  { explanation := "大会须具有职工代表关系，而非任意会议。", value := .term representation }
            | NOUN "大会" =>
                model congress : ObjectId := ⟨"cn.constitution.art16.workersCongress"⟩ =>
                    { explanation := "职工代表大会是明列方式，不是唯一方式。", value := .term congress }
          | CCONJ "和" =>
              model listedForms : (FactStatus → FactStatus → FactStatus × FactStatus) :=
                (fun congress other => (congress, other)) =>
                  { explanation := "保留两支各自证据，核某种方式时不要求两者同时采用。", value := .term listedForms }
          -- AI 层级原文：名词短语｜其他形式
          | NOUN .conj
            | ADJ "其他" =>
                model openForm : ObjectId := ⟨"cn.constitution.art16.openManagementMethod"⟩ =>
                  { explanation := "方式开放，但具体其他方式仍须核证。", value := .term openForm }
            | NOUN "形式" =>
                model others : ObjectId := ⟨"cn.constitution.art16.otherDemocraticManagementMethod"⟩ =>
                    { explanation := "是否存在并依法适用其他方式须取证，不列封闭清单。"
                      value := .term others }
        , { description := "职工代表大会是明列方式；其他方式开放但仍须合法。" }
      | PUNCT "，"
      | VERB "实行" =>
          model democracy :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
            { applies := fun (inScope, enterprise) => inScope.and enterprise
              blocked := fun _ => .negated
              effect := .duty } =>
              { explanation := "实行民主管理是一项职责，不以某次选择何种方式作为职责是否存在的前提。",
                value := .term democracy }
      -- AI 层级原文：名词短语｜民主管理
      | NOUN export_term democraticManagementTerm
        | ADJ "民主" =>
            model democraticCharacter : ObjectId := ⟨"cn.constitution.art16.democraticManagementCharacter"⟩ =>
              { explanation := "限定管理方式；不是企业权属。", value := .term democraticCharacter }
        | NOUN "管理" =>
            model methods : (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (withinLaw, congress, other) => withinLaw.and (congress.or other)) =>
                { explanation := "区分职责本身与具体方式的合法适用；未知的其他方式不能视为被否定。",
                  value := .term methods }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateEnterprise

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article16.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard operateAutonomously.stateRun != operateAutonomously.stateOwned

#guard (operateAutonomously.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .established, .negated) == .negated)
#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .established)
    == .undetermined)
#guard (operateAutonomously.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .negated) == .established)
#guard (operateAutonomously.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established, .established)
    == .undetermined)

#guard (democraticManagement.modelAt .enacted1982).any (fun m => m.expected.1 == operateAutonomously.stateRun)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.1 == operateAutonomously.stateOwned && m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.1 (.negated, .established, .negated) == .negated)

private def autonomy (e : Edition) (law leads plan : FactStatus) :=
  (operateAutonomously.modelAt e).map fun m =>
    m.expected.2.2 .established
      (fun kind id => if kind == operateAutonomously.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute prescription id => if id == operateAutonomously.legalScope && statute == operateAutonomously.statute &&
        prescription == operateAutonomously.prescription then law else .negated)
      (fun id object who =>
        if id == operateAutonomously.follow && object == operateAutonomously.leadership &&
          who == operateAutonomously.leader then leads
        else if id == operateAutonomously.fulfill && object == operateAutonomously.plan &&
          who == operateAutonomously.planIssuer then plan else .negated)

#guard autonomy .amended1988 .established .negated .established == some .negated
#guard autonomy .amended1988 .established .established .undetermined == some .undetermined
#guard autonomy .amended1993 .established .negated .undetermined == some .established
#guard autonomy .amended2018 .undetermined .established .established == some .undetermined

private def management (e : Edition) (law congress other : FactStatus) :=
  (democraticManagement.modelAt e).map fun m =>
    m.expected.2.2.2 .established
      (fun kind id => if kind == democraticManagement.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute id => if id == democraticManagement.law && statute == democraticManagement.statute
        then law else .negated)
      (fun id facet => if id == democraticManagement.congress &&
          [democraticManagement.workers, democraticManagement.representation, democraticManagement.democraticCharacter].contains facet
        then congress
        else if id == democraticManagement.others &&
          [democraticManagement.openForm, democraticManagement.democraticCharacter].contains facet then other else .negated)

#guard management .amended2018 .established .negated .established == some (.established, .established)
#guard management .amended2018 .undetermined .established .negated == some (.established, .undetermined)
#guard management .enacted1982 .established .established .negated == some (.established, .established)
#guard management .amended1993 .negated .established .established == some (.established, .negated)

#guard (operateAutonomously.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "国营企业"
#guard (operateAutonomously.termOccurrencesAt .amended1993).any fun e =>
  e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .amended2018).any fun e =>
  !e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "民主管理"

private def removeBound (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == slot) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node result children

#guard [`follow, `fulfill, `oldRight].all fun slot =>
  ((operateAutonomously.retainedSyntax .enacted1982).join).any fun real =>
    let bad := removeBound slot real
    (real.components.map (·.text)) == (bad.components.map (·.text)) &&
    (operateAutonomously.retainedSource.evaluate .enacted1982 bad).isNone
#guard ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
  let bad := removeBound `others real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticManagement.retainedSource.evaluate .amended2018 bad).isNone


#guard ((operateAutonomously.retainedSyntax .amended1993).join).any fun real =>
  let bad := removeBound `newRight real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1993 bad).isNone

#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.2 .established (fun _ _ => .established) (fun _ _ _ => .established)
    (fun act target _ =>
      if act == operateAutonomously.follow && target == operateAutonomously.plan then .established
      else if act == operateAutonomously.fulfill && target == operateAutonomously.plan then .established
      else .negated) == .negated)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.2.2.2 .established (fun _ _ => .established) (fun _ _ => .established)
    (fun mode facet =>
      if mode == democraticManagement.congress then
        if facet == democraticManagement.representation then .undetermined else .established
      else .negated) == (.established, .undetermined))
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
  let bad := removeBound `plan real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1988 bad).isNone

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun old =>
  (operateAutonomously.retainedSource.evaluate .amended1993 old).isNone
#guard ((democraticManagement.retainedSyntax .amended1993).join).any fun newer =>
  (democraticManagement.retainedSource.evaluate .amended1988 newer).isNone

-- 保持词序不变，错误地把法定范围从经营谓语中提到主语一层。
#guard ((operateAutonomously.retainedSyntax .amended2018).join).any fun tree => Id.run do
  let .node root [owner, .node verb (scope :: rest), stop] := tree | return false
  let bad := PhraseStructure.Tree.node root [owner, scope, .node verb rest, stop]
  return (tree.components.map (·.text)) == (ClauseTree.components bad).map (·.text) &&
    (operateAutonomously.retainedSource.evaluate .amended2018 bad).isNone

-- 以独立版次分界核对两款主体。旧版任一前提缺证不能按新版省去。
private def checkEnterprise (e : Edition) (early : Bool) : Bool := Id.run do
  let some first := operateAutonomously.modelAt e | return false
  let some second := democraticManagement.modelAt e | return false
  let owner := if early then operateAutonomously.stateRun else operateAutonomously.stateOwned
  let other := if early then operateAutonomously.stateOwned else operateAutonomously.stateRun
  let classify := fun (key value : ObjectId) =>
    if key == operateAutonomously.runEnterprise && value == other then FactStatus.established else .negated
  return first.expected.1 == owner && second.expected.1 == owner &&
    first.expected.2.1.effect == .right && second.expected.2.1.effect == .duty &&
    first.expected.2.2 .established classify (fun _ _ _ => .established)
      (fun _ _ _ => .established) == .negated &&
    second.expected.2.2.2 .established classify (fun _ _ => .established)
      (fun _ _ => .established) == (.negated, .negated) &&
    autonomy e .established .undetermined .established == some (if early then .undetermined else .established) &&
    autonomy e .established .established .negated == some (if early then .negated else .established) &&
    autonomy e .negated .established .established == some .negated &&
    management e .established .negated .undetermined == some (.established, .undetermined) &&
    management e .established .established .undetermined == some (.established, .established) &&
    management e .negated .established .established == some (.established, .negated)

#guard [.enacted1982, .amended1988].all (fun e => checkEnterprise e true)
#guard [.amended1993, .amended1999, .amended2004, .amended2018].all (fun e => checkEnterprise e false)

#guard [`unity, `precondition, `legacyConditions, `oldManagement].all fun slot =>
  ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
    (operateAutonomously.retainedSource.evaluate .amended1988 (removeBound slot real)).isNone
#guard [`accordingTo, `via, `listedForms, `representation].all fun slot =>
  ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
    (democraticManagement.retainedSource.evaluate .amended2018 (removeBound slot real)).isNone
CNLAW-END-TESTS -/
