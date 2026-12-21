import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：人口政策及其发展目标

本条陈述国家的人口政策及其协调目标，不设定个人生育数量、行政手段、给付资格或处罚。
-/
namespace CnLaw.Semantics.Constitution.PopulationPolicy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article25
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家推行计划生育，使人口的增长同经济和社会发展计划相适应。
  | S populationPolicy source 25 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "政策的国家主体，不能据此指定具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜推行计划生育，使人口的增长同经济和社会发展计划相适应
    | VERB
      -- AI 层级原文：动词短语｜推行计划生育
      | VERB
        | VERB "推行" =>
            model_word promote : ObjectId := ⟨"cn.constitution.art25.implementPolicy"⟩ =>
              { explanation := "国家推行政策的行动，与政策目标是否已经实现分别核对。"
                value := .term promote }
        -- AI 层级原文：名词短语｜计划生育
        | NOUN export_term familyPlanningTerm
          | NOUN "计划" =>
              model_word birthPlanning : ObjectId := ⟨"cn.constitution.art25.plannedBirthPolicyCharacter"⟩ =>
                { explanation := "限定生育政策，不是经济社会发展计划。", value := .term birthPlanning }
          | VERB "生育" =>
              model_word policy : ObjectId := ⟨"cn.constitution.art25.familyPlanning"⟩ =>
                { explanation := "本句推行的政策；不从中推断某一时期的具体生育数量规定。",
                  value := .term policy }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜使人口的增长同经济和社会发展计划相适应
      | VERB .conj
        | VERB "使" =>
            model_word goal : ObjectId := ⟨"cn.constitution.art25.populationAlignmentGoal"⟩ =>
              { explanation := "引出实施政策的目的，不证明目的达成。", value := .term goal }
        -- AI 层级原文：从句｜人口的增长同经济和社会发展计划相适应
        | S
          -- AI 层级原文：名词短语｜人口的增长
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人口的
            | NOUN .adjunction
              | NOUN "人口" =>
                  model_word population : ObjectId := ⟨"cn.constitution.art25.population"⟩ =>
                    { explanation := "增长所指为人口，不是某个个人或户。", value := .term population }
              | PART "的",
                { explanation := "限定增长的主体为人口。", value := .term populationPolicy.population }
            | NOUN "增长" =>
                model_word populationGrowth : ObjectId := ⟨"cn.constitution.art25.populationGrowth"⟩ =>
                  { explanation := "协调关系的一方，不是已经测得的增长率或个案事实。",
                    value := .term populationGrowth }
          -- AI 层级原文：动词短语｜同经济和社会发展计划相适应
          | VERB
            -- AI 层级原文：介词短语·修饰｜同经济和社会发展计划
            | ADP .adjunction
              | ADP "同",
                { explanation := "引入适应关系的比较项。", value := .term populationPolicy.developmentPlan }
              -- AI 层级原文：名词短语｜经济和社会发展计划
              | NOUN export_term developmentPlanTerm
                -- AI 层级原文：名词短语·修饰｜经济和社会
                | NOUN .adjunction collect_selected dimensions
                  | NOUN "经济" =>
                      model_word economicScope : ObjectId := publicOwnershipFoundation.economicDomain =>
                        { explanation := "发展计划的经济维度之一。", value := .term economicScope }
                  | CCONJ "和" []
                  | NOUN "社会" .conj =>
                      model_word socialScope : ObjectId := ⟨"cn.constitution.art25.socialDevelopmentDomain"⟩ =>
                        { explanation := "发展计划的社会维度，不能由经济维度代替。", value := .term socialScope }
                | NOUN "发展" =>
                    model_word development : ObjectId := ⟨"cn.constitution.art25.developmentInPlan"⟩ =>
                      { explanation := "同一个发展计划含经济与社会两方面。", value := .term development }
                | NOUN "计划" =>
                    model_word developmentPlan : ObjectId :=
                      ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩ =>
                        { explanation := "经济和社会共享「发展计划」，未指定具体计划、年份或指标。",
                          value := .term developmentPlan }
            | ADV "相",
              { explanation := "修饰适应，要求两端相符。", value := .term populationPolicy.compatibility }
            | VERB "适应" =>
                model_word compatibility : ObjectId := ⟨"cn.constitution.art25.growthPlanCompatibility"⟩ =>
                  { explanation := "关系的一端是人口增长，另一端是经济社会发展计划；须核二者是否相符。"
                    value := .term compatibility }
            , { description := "适应关系需要已知的增长、发展计划以及二者相符的独立证据，不从推行政策推出已成事实。",
                formalization := fun node =>
                  model_phrase root_field alignment :
                    (FactStatus × FactStatus × FactStatus → FactStatus) :=
                    (fun (growth, plan, compatible) => growth.and (plan.and compatible)) => node }
      , { description := "「使」引出推行政策所要达到的目的，不陈述已经达到的事实。"
          formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase purposeScope :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨populationPolicy.goal, (populationPolicy.policy,
                populationPolicy.populationGrowth, populationPolicy.developmentPlan)⟩ =>
            model_phrase assessPopulationPolicy :
              (ClauseTree CnLaw.LegalModel.ReviewTypeBinding → ObjectId → (ObjectId → FactStatus) →
               (ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
               Option (FactStatus × FactStatus)) :=
              (fun tree actor present implementation relation => do
                let [_, predicate, _] := tree.children | none
                guard (predicate.value.cat.link == some (.purpose, some 2, some 0))
                let [action, _, purpose] := predicate.children | none
                let [_, policy] := action.children | none
                let [_, clause] := purpose.children | none
                let [growth, comparison] := clause.children | none
                let [reference, _, _] := comparison.children | none
                let [_, plan] := reference.children | none
                let [_, _] := policy.children | none
                let [_, _] := growth.children | none
                let [domains, _, _] := plan.children | none
                let [_, _, _] := domains.children | none
                let (policyKey, growthKey, planKey) := purposeScope.property
                let scope := if actor == populationPolicy.state then FactStatus.established else .negated
                return (scope.and (implementation populationPolicy.promote policyKey),
                  scope.and (populationPolicy.alignment
                    (present growthKey, present planKey,
                     relation populationPolicy.compatibility growthKey planKey)))) =>
            model_phrase assessAlignmentWithEvidence :
              (ClauseTree CnLaw.LegalModel.ReviewTypeBinding → ObjectId →
               (ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
               (ObjectId → ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
               Option (FactStatus × FactStatus)) :=
              (fun tree actor observes planIncludes implements comparable =>
                assessPopulationPolicy tree actor
                  (fun target => if target == populationPolicy.populationGrowth then
                    observes populationPolicy.population target
                  else if target == populationPolicy.developmentPlan then
                    populationPolicy.dimensions.foldl (fun status dim =>
                      status.and (planIncludes target populationPolicy.development dim)) .established
                  else .negated)
                  (fun act policy => implements act policy populationPolicy.birthPlanning)
                  comparable) =>
              node.withClauseLink .purpose (some 2) (some 0) }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PopulationPolicy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PopulationPolicy
open populationPolicy

private def sentences := article25.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := populationPolicy.model.expected
#guard model.modality == .purpose
#guard populationPolicy.populationGrowth != populationPolicy.developmentPlan
#guard populationPolicy.policy != populationPolicy.developmentPlan
#guard model.alignment (.established, .established, .established) == .established
#guard model.alignment (.established, .established, .undetermined) == .undetermined
#guard model.alignment (.established, .undetermined, .established) == .undetermined
#guard model.alignment (.established, .established, .negated) == .negated

private def assess (implementation fit : FactStatus) :=
  assessPopulationPolicy populationPolicy.syntax populationPolicy.state
    (fun key => if key == populationPolicy.populationGrowth || key == populationPolicy.developmentPlan
      then .established else .negated)
    (fun action policy => if action == populationPolicy.promote && policy == populationPolicy.policy
      then implementation else .negated)
    (fun relation growth plan => if relation == populationPolicy.compatibility &&
      growth == populationPolicy.populationGrowth && plan == populationPolicy.developmentPlan
      then fit else .negated)

#guard assess .established .undetermined == some (.established, .undetermined)
#guard assess .established .negated == some (.established, .negated)
#guard assess .undetermined .established == some (.undetermined, .established)

private def reversePurpose (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .phrase category kind =>
        if category.link == some (.purpose, some 2, some 0) then
          .phrase { category with link := some (.purpose, some 0, some 2) } kind else label
      | _ => label
    RoseTree.node result children
#guard
  let wrong := reversePurpose populationPolicy.syntax
  (wrong.components.map (·.text)) == (populationPolicy.syntax.components.map (·.text)) &&
  (assessPopulationPolicy wrong populationPolicy.state (fun _ => .established)
     (fun _ _ => .established) (fun _ _ _ => .established)).isNone
#guard ["计划生育", "经济和社会发展计划"].all fun text =>
  populationPolicy.termEntries.any (fun occ => occ.declaresTerm && occ.spelling == text)

private def typedAlignment (social : FactStatus) :=
  assessAlignmentWithEvidence populationPolicy.syntax populationPolicy.state
    (fun subject target => if subject == populationPolicy.population &&
      target == populationPolicy.populationGrowth then .established else .negated)
    (fun plan development dim =>
      if plan == populationPolicy.developmentPlan && development == populationPolicy.development then
        if dim == populationPolicy.economicScope then .established
        else if dim == populationPolicy.socialScope then social else .negated
      else .negated)
    (fun act policy kind => if act == populationPolicy.promote && policy == populationPolicy.policy &&
      kind == populationPolicy.birthPlanning then .established else .negated)
    (fun rel growth plan => if rel == populationPolicy.compatibility &&
      growth == populationPolicy.populationGrowth && plan == populationPolicy.developmentPlan
      then .established else .negated)
#guard typedAlignment .established == some (.established, .established)
#guard typedAlignment .undetermined == some (.established, .undetermined)
#guard typedAlignment .negated == some (.established, .negated)

#guard dimensions == [economicScope, socialScope]
#guard assessPopulationPolicy populationPolicy.syntax ⟨"individual"⟩ (fun _ => .established)
  (fun _ _ => .established) (fun _ _ _ => .established) == some (.negated, .negated)
#guard assessAlignmentWithEvidence populationPolicy.syntax state
  (fun _ _ => .established) (fun _ _ _ => .established)
  (fun _ _ kind => if kind == developmentPlan then .established else .undetermined)
  (fun _ _ _ => .established) == some (.undetermined, .established)
CNLAW-END-TESTS -/
