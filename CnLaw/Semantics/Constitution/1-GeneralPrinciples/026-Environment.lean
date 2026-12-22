import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：环境保护与绿化

保护和改善共用两类环境对象；防治覆盖污染及其他公害。
组织、鼓励植树造林与保护林木并列，不由本条直接设立责任追究或采伐许可。
-/
namespace CnLaw.Semantics.Constitution.Environment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article26
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家保护和改善生活环境和生态环境，防治污染和其他公害。
  | S protectEnvironment source 26 "1"
    | NOUN "国家" =>
        model root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "环境职责的共同国家主体，不直接指定调查、管理或执法机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境，防治污染和其他公害
    | VERB
      -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境
      | VERB
        -- AI 层级原文：动词短语｜保护和改善
        | VERB collect actions
          | VERB "保护" =>
              model protect : ObjectId := ⟨"cn.constitution.art26.protect"⟩ =>
                { explanation := "保护两类环境。", value := .term protect }
          | CCONJ "和" []
          | VERB "改善" .conj =>
              model improve : ObjectId := ⟨"cn.constitution.art26.improve"⟩ =>
                { explanation := "改善两类环境，不必与保护同时为一个行动。", value := .term improve }
        -- AI 层级原文：名词短语｜生活环境和生态环境
        | NOUN collect environments
          -- AI 层级原文：名词短语｜生活环境
          | NOUN export_term livingEnvironmentTerm
            | NOUN "生活" =>
                model livingScope : ObjectId := ⟨"cn.constitution.art26.livingScope"⟩ =>
                  { explanation := "限定生活环境，不当作生态环境的同义词。", value := .term livingScope }
            | NOUN "环境" =>
                model livingEnvironment : ObjectId := ⟨"cn.constitution.art26.livingEnvironment"⟩ =>
                  { explanation := "保护及改善的生活环境对象。", value := .term livingEnvironment }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜生态环境
          | NOUN .conj export_term ecologicalEnvironmentTerm
            | NOUN "生态" =>
                model ecologicalScope : ObjectId := ⟨"cn.constitution.art26.ecologicalScope"⟩ =>
                  { explanation := "生态环境的限定，与生活环境并列。", value := .term ecologicalScope }
            | NOUN "环境" =>
                model ecologicalEnvironment : ObjectId := ⟨"cn.constitution.art26.ecologicalEnvironment"⟩ =>
                  { explanation := "保护及改善的生态环境对象。", value := .term ecologicalEnvironment }
        , { description := "保护、改善均作用于两类环境；查询某项职责无需同时证明两种动作或两种环境。",
            formalization := fun node =>
              model root_field protection :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, protects, improves, living, ecological) =>
                    inScope.and ((protects.or improves).and (living.or ecological))
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜防治污染和其他公害
      | VERB .conj
        -- AI 层级原文：动词短语｜防治
        | VERB collect abatementActions
          | VERB "防" =>
              model prevent : ObjectId := ⟨"cn.constitution.art26.prevent"⟩ =>
                { explanation := "防治中的预防行动。", value := .term prevent }
          | VERB "治" .conj =>
              model remedy : ObjectId := ⟨"cn.constitution.art26.remedy"⟩ =>
                { explanation := "防治中的治理行动。", value := .term remedy }
        -- AI 层级原文：名词短语｜污染和其他公害
        | NOUN collect hazardScope
          | NOUN "污染" export_term pollutionTerm =>
              model pollution : ObjectId := ⟨"cn.constitution.art26.pollution"⟩ =>
                { explanation := "防治对象之一。", value := .term pollution }
          | CCONJ "和",
              { explanation := "两项均受防治支配，其他只限定公害。",
                value := .term protectEnvironment.hazards }
          -- AI 层级原文：名词短语｜其他公害
          | NOUN .conj
            | ADJ "其他" =>
                model openHazard : ObjectId := ⟨"cn.constitution.art26.openHazard"⟩ =>
                  { explanation := "污染之外另列一个开放公害类。", value := .term openHazard }
            | NOUN "公害" =>
                model otherHazard : ObjectId := ⟨"cn.constitution.art26.otherHazard"⟩ =>
                  { explanation := "其他公害的开放类别，须逐案核证。", value := .term otherHazard }
          , { formalization := fun node =>
                model root_field hazards : List ObjectId :=
                  (protectEnvironment.hazardScope.map Prod.fst) => node }
        , { description := "预防和治理均涵盖污染与其他经核证的公害；不得把缺证的事项记成未发生。",
            formalization := fun node =>
              model root_field abatement :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, prevention, remedy, pollution, otherHazard) =>
                    inScope.and ((prevention.or remedy).and (pollution.or otherHazard))
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      , { description := "两组职责的动作和对象分别组合；不推断某项法定许可、处罚或治理结果。"
          formalization := fun node =>
            model root_field inquiries :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun scope actor classify act =>
                let active := if actor == protectEnvironment.state then scope else .negated
                let relate := fun (actions targets : List ObjectId) => actions.flatMap fun action => targets.map fun target =>
                  (NKind.duty, action, target, active.and ((classify target).and (act action target)))
                relate protectEnvironment.actions (protectEnvironment.environments.map Prod.snd) ++
                relate protectEnvironment.abatementActions protectEnvironment.hazards) =>
            model inquiryForObject :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun scope who target classify action qualifier =>
                let qualifies := fun category =>
                  let nature := match protectEnvironment.environments.find? (·.2 == category) with
                    | some (facet, _) => qualifier target category facet
                    | none => match (protectEnvironment.hazardScope.lookup category).join with
                      | some facet => qualifier target category facet
                      | none => .established
                  (classify target category).and nature
                inquiries scope who qualifies (fun a category => action target a category)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家组织和鼓励植树造林，保护林木。
  | S forests source 26 "2"
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "组织、鼓励与保护的共同国家主体。", value := .term state }
    -- AI 层级原文：动词短语｜组织和鼓励植树造林，保护林木
    | VERB
      -- AI 层级原文：动词短语｜组织和鼓励植树造林
      | VERB
        -- AI 层级原文：动词短语｜组织和鼓励
        | VERB collect plantingActions
          | VERB "组织" =>
              model organizePlanting : ObjectId := ⟨"cn.constitution.art26.organizePlanting"⟩ =>
                { explanation := "组织植树造林，与鼓励分开。", value := .term organizePlanting }
          | CCONJ "和" []
          | VERB "鼓励" .conj =>
              model encouragePlanting : ObjectId := ⟨"cn.constitution.art26.encouragePlanting"⟩ =>
                { explanation := "鼓励不等于授予个案补贴。", value := .term encouragePlanting }
        -- AI 层级原文：动词短语｜植树造林
        | VERB
          -- AI 层级原文：动词短语｜植树
          | VERB
            | VERB "植" =>
                model plant : ObjectId := ⟨"cn.constitution.art26.plant"⟩ =>
                  { explanation := "具体植树活动，不把树已经成林当成先决条件。", value := .term plant }
            | NOUN "树" =>
                model plantedTree : ObjectId := ⟨"cn.constitution.art26.plantedTree"⟩ =>
                  { explanation := "植的直接对象，和后项成林目标分开。", value := .term plantedTree }
          -- AI 层级原文：动词短语｜造林
          | VERB .conj
            | VERB "造" =>
                model afforest : ObjectId := ⟨"cn.constitution.art26.afforest"⟩ =>
                  { explanation := "指造林活动，不要求先后顺序，不与保育现有林木等同。", value := .term afforest }
            | NOUN "林" =>
                model plantingTrees : ObjectId := ⟨"cn.constitution.art26.plantingTrees"⟩ =>
                  { explanation := "组织或鼓励的完整植树造林活动。", value := .term plantingTrees }
        , { description := "组织和鼓励共同作用于植树造林，不在这里设定实际批准或给付。",
            formalization := fun node =>
              model root_field planting :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, organize, encourage, plantingTrees) =>
                    inScope.and ((organize.or encourage).and plantingTrees)
                  blocked := fun _ => .negated
                  effect := .duty } =>
              model plantingStages : (ObjectId × ObjectId × ObjectId × ObjectId) :=
                (forests.plant, forests.plantedTree, forests.afforest, forests.plantingTrees) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护林木
      | VERB .conj
        | VERB "保护" =>
            model protectTrees : ObjectId := ⟨"cn.constitution.art26.protectTrees"⟩ =>
              { explanation := "保护林木与植树造林各为一道规范。", value := .term protectTrees }
        | NOUN "林木" =>
            model trees : ObjectId := ⟨"cn.constitution.art26.trees"⟩ =>
              { explanation := "保育的特定对象；不推断个案采伐权。", value := .term trees }
        , { description := "保护林木另为一项职责，不以已开展植树造林为前提。",
            formalization := fun node =>
              model root_field conservation :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, forests) => inScope.and forests
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      , { description := "保护林木不以前两项植树造林的证据为前提。"
          formalization := fun node =>
            model root_field duties :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun scope actor classify act =>
                let active := if actor == forests.state then scope else .negated
                ((forests.plantingActions.map fun action => (action, forests.plantingTrees)) ++
                  [(forests.protectTrees, forests.trees)]).map fun (action, target) =>
                  (NKind.duty, action, target, active.and ((classify target).and (act action target)))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Environment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.Environment

private def sentences := article26.reviewProjection.sentences
#guard protectEnvironment.hazardScope ==
  [(protectEnvironment.pollution, none),
   (protectEnvironment.otherHazard, some protectEnvironment.openHazard)]
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def environment := protectEnvironment.model.expected
#guard environment.protection.effect == .duty
#guard environment.protection.activeStatus (.established, .negated, .established, .established, .negated)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .established)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard environment.abatement.effect == .duty
#guard environment.abatement.activeStatus (.established, .negated, .established, .negated, .established)
  == .established
#guard environment.abatement.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined

private def forestry := forests.model.expected
#guard forestry.planting.effect == .duty
#guard forestry.planting.activeStatus (.established, .negated, .established, .established) == .established
#guard forestry.planting.activeStatus (.established, .established, .negated, .negated) == .negated
#guard forestry.conservation.effect == .duty
#guard forestry.conservation.activeStatus (.established, .established) == .established

private def eligibleRows (action target : ObjectId) (status : FactStatus) :=
  let rows := environment.inquiries .established protectEnvironment.state
    (fun id => if id == target then .established else .negated)
    (fun function object => if function == action && object == target then status else .negated)
  rows.filter (fun row => row.2.2.2 != .negated)

#guard [protectEnvironment.protect, protectEnvironment.improve].all fun action =>
  [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment].all fun target =>
    eligibleRows action target .established == [(.duty, action, target, .established)]
#guard [protectEnvironment.prevent, protectEnvironment.remedy].all fun action =>
  [protectEnvironment.pollution, protectEnvironment.otherHazard].all fun target =>
    eligibleRows action target .undetermined == [(.duty, action, target, .undetermined)]
#guard (eligibleRows protectEnvironment.remedy protectEnvironment.livingEnvironment .established).isEmpty

#guard (forestry.duties .established forests.state (fun _ => .established) (fun action _ =>
  if action == forests.protectTrees then .established else .negated)) ==
  [(.duty, forests.organizePlanting, forests.plantingTrees, .negated),
   (.duty, forests.encouragePlanting, forests.plantingTrees, .negated),
   (.duty, forests.protectTrees, forests.trees, .established)]
#guard ["生活环境", "生态环境", "污染"].all fun word =>
  protectEnvironment.termEntries.any (fun e => e.declaresTerm && e.spelling == word)

private def testedEnvironment : ObjectId := ⟨"case.environment"⟩
private def inquiryOn (entity : ObjectId) (knownNature : FactStatus) :=
  protectEnvironment.inquiryForObject .established protectEnvironment.state testedEnvironment
    (fun id category => if id == entity && category == protectEnvironment.ecologicalEnvironment
      then .established else .negated)
    (fun id action category => if id == testedEnvironment && action == protectEnvironment.improve &&
      category == protectEnvironment.ecologicalEnvironment then .established else .negated)
    (fun id category facet => if id == entity && category == protectEnvironment.ecologicalEnvironment &&
      facet == protectEnvironment.ecologicalScope then knownNature else .negated)

#guard (inquiryOn testedEnvironment .established).filter (·.2.2.2 == .established)
  == [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .established)]
#guard (inquiryOn testedEnvironment .undetermined).filter (·.2.2.2 == .undetermined)
  == [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .undetermined)]
#guard (inquiryOn forests.plantedTree .established).all (·.2.2.2 == .negated)
#guard forests.plantingStages.2.2.2 == forests.plantingTrees

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun node =>
    node.children.map fun child => String.join (Tree.tokens child)
  String.join (Tree.tokens row.tree) == row.source.quotation &&
    (if row.source.provision.paragraph == "1" then
      groups.contains ["保护和改善", "生活环境和生态环境"] &&
      groups.contains ["防治", "污染和其他公害"] &&
      groups.contains ["污染", "和", "其他公害"]
    else
      groups.contains ["组织和鼓励植树造林", "，", "保护林木"] &&
      groups.contains ["组织和鼓励", "植树造林"] &&
      groups.contains ["植树", "造林"] && groups.contains ["保护", "林木"])

open protectEnvironment in
#guard environments == [(livingScope, livingEnvironment), (ecologicalScope, ecologicalEnvironment)] &&
  abatementActions == [prevent, remedy] &&
  actions == [protect, improve] && hazards == [pollution, otherHazard] &&
  (inquiries .established ⟨"other"⟩ (fun _ => .established)
    (fun _ _ => .established)).all (·.2.2.2 == .negated)

open protectEnvironment in
#guard
  let rows := inquiryForObject .established state testedEnvironment
    (fun _ _ => .established)
    (fun _ act category => if act == prevent && category == otherHazard then .established else .negated)
    (fun _ category facet => if category == otherHazard && facet == openHazard then
      .undetermined else .established)
  rows.filter (·.2.2.2 != .negated) == [(.duty, prevent, otherHazard, .undetermined)]

open protectEnvironment in
#guard
  let rows := inquiryForObject .established state testedEnvironment
    (fun _ _ => .established)
    (fun _ act _ => if act == prevent then .established else .negated)
    (fun _ _ _ => .undetermined)
  rows.filter (·.2.2.2 != .negated) ==
    [(.duty, prevent, pollution, .established), (.duty, prevent, otherHazard, .undetermined)]

open forests in
#guard
  let rows := duties .established state (fun _ => .established) (fun act target =>
    if act == organizePlanting && target == plantingTrees then .established
    else if act == encouragePlanting && target == plantingTrees then .undetermined
    else if act == protectTrees && target == plantingTrees then .established else .negated)
  rows == [(.duty, organizePlanting, plantingTrees, .established),
           (.duty, encouragePlanting, plantingTrees, .undetermined),
           (.duty, protectTrees, trees, .negated)] &&
    (duties .established ⟨"other"⟩ (fun _ => .established)
      (fun _ _ => .established)).all (·.2.2.2 == .negated)
CNLAW-END-TESTS -/
