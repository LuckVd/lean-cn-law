import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：武装力量的归属、任务与国家职责

归属原则、第一款的任务列举、第二款的建设职责分别表达。
本条的任务和职责不直接赋予某个机关具体命令权，也不确认某项执行行动。
-/
namespace CnLaw.Semantics.Constitution.NationalDefense

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article29
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的武装力量属于人民。
  | S armedForcesBelong source 29 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的武装力量
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的
      | NOUN .adjunction
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word root_field state : ObjectId := stateNature.subject.id =>
                { explanation := "复用第一条的国家组织身份。", value := .term state }
        | PART "的",
          { explanation := "限定武装力量的国家归属。", value := .term armedForcesBelong.state }
      -- AI 层级原文：名词短语｜武装力量
      | NOUN
        | ADJ "武装" =>
            model_word root_field armed : ObjectId := ⟨"cn.constitution.art29.armedForcesCharacter"⟩ =>
              { explanation := "用于区分法律所指机构类别，不描述装备或活动实施。", value := .term armed }
        | NOUN "力量" =>
            model_word root_field forces : ObjectId := complianceDuty.armedForces =>
              { explanation := "本款所指武装力量整体，不能由类别名称推出具体机关或指挥关系。",
                value := .term forces }
        , { formalization := fun node => use_term complianceDuty.armedForcesTerm => node }
    -- AI 层级原文：动词短语｜属于人民
    | VERB
      | VERB "属于" =>
          model_word institutionalBelonging : ObjectId := ⟨"cn.constitution.art29.constitutionalBelonging"⟩ =>
            { explanation := "连接整体与人民；不是个体物权、指挥权限或行动许可。", value := .term institutionalBelonging }
      | NOUN "人民" =>
          use_term popularSovereignty.peopleTerm =>
            model_word holder : ObjectId := popularSovereignty.holder =>
              { explanation := "以人民为整体确认制度归属，不是个人对特定资产的私有权。",
                value := .term holder }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase root_field belonging : (ObjectId × ObjectId) :=
              (armedForcesBelong.forces, armedForcesBelong.holder) =>
            model_phrase owningPrinciple :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨armedForcesBelong.forces, (armedForcesBelong.institutionalBelonging,
                armedForcesBelong.holder, armedForcesBelong.armed)⟩ => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜它的任务是巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务。
  | S constitutionalMissions source 29 "1"
    -- AI 层级原文：名词短语｜它的任务
    | NOUN
      -- AI 层级原文：名词短语·修饰｜它的
      | NOUN .adjunction
        | PRON "它" =>
            model_word root_field forces : ObjectId := armedForcesBelong.forces =>
              { explanation := "直接回指同款上一句的武装力量，不回指人民或国家机关。",
                value := .term forces }
        | PART "的",
          { explanation := "任务归于前句武装力量。", value := .term constitutionalMissions.forces }
      | NOUN "任务" =>
          model_word mandate : ObjectId := ⟨"cn.constitution.art29.institutionalMission"⟩ =>
            { explanation := "列举任务，不是某一机构命令的授权书。", value := .term mandate }
    | AUX "是",
      { explanation := "引出六项并列任务。", value := .term constitutionalMissions.mandate }
    -- AI 层级原文：动词短语｜巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务
    | VERB
      -- AI 层级原文：动词短语｜巩固国防
      | VERB
        | VERB "巩固" =>
            model_word consolidation : ObjectId := ⟨"cn.constitution.art29.constitutionalConsolidation"⟩ =>
              { explanation := "条文中的一项法定任务的行为。", value := .term consolidation }
        | NOUN "国防" =>
            model_word consolidate : ObjectId := ⟨"cn.constitution.art29.consolidateDefense"⟩ =>
              { explanation := "按条文记录任务种类，不规定操作方案。", value := .term consolidate }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜抵抗侵略
      | VERB .conj
        | VERB "抵抗" =>
            model_word resistance : ObjectId := ⟨"cn.constitution.art29.constitutionalResistance"⟩ =>
              { explanation := "记录制度上的防御任务，不说明行动具体方式。", value := .term resistance }
        | NOUN "侵略" =>
            model_word resist : ObjectId := ⟨"cn.constitution.art29.resistAggression"⟩ =>
              { explanation := "按条文记录防御性任务，不确认个案发生或谁能行动。",
                value := .term resist }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保卫祖国
      | VERB .conj
        | VERB "保卫" =>
            model_word protectCountry : ObjectId := ⟨"cn.constitution.art29.protectCountryAction"⟩ =>
              { explanation := "与祖国这一任务对象相连。", value := .term protectCountry }
        | NOUN "祖国" =>
            model_word homeland : ObjectId := ⟨"cn.constitution.art29.protectHomeland"⟩ =>
              { explanation := "祖国是这一项的保护对象。", value := .term homeland }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保卫人民的和平劳动
      | VERB .conj
        | VERB "保卫" =>
            model_word protectWork : ObjectId := ⟨"cn.constitution.art29.protectPeacefulWorkAction"⟩ =>
              { explanation := "与和平劳动这一任务对象相连。", value := .term protectWork }
        -- AI 层级原文：名词短语｜人民的和平劳动
        | NOUN
          -- AI 层级原文：名词短语·修饰｜人民的
          | NOUN .adjunction
            | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word workers : ObjectId := popularSovereignty.holder =>
                  { explanation := "和平劳动的主体。", value := .term workers }
            | PART "的",
              { explanation := "人民限定和平劳动。", value := .term constitutionalMissions.workers }
          | ADJ "和平" =>
              model_word peacefulCharacter : ObjectId := ⟨"cn.constitution.art29.peacefulCharacter"⟩ =>
                { explanation := "限定人民劳动对象的性质，不关连其他任务。", value := .term peacefulCharacter }
          | NOUN "劳动" =>
              model_word peacefulLabor : ObjectId := ⟨"cn.constitution.art29.peacefulLabor"⟩ =>
                { explanation := "此项明确保护人民的和平劳动，与前一项对象不同。",
                  value := .term peacefulLabor }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜参加国家建设事业
      | VERB .conj
        | VERB "参加" =>
            model_word participation : ObjectId := ⟨"cn.constitution.art29.participateNationalBuilding"⟩ =>
              { explanation := "描述参与国家建设的任务。", value := .term participation }
        -- AI 层级原文：名词短语｜国家建设事业
        | NOUN
          | NOUN "国家" =>
              model_word nationalState : ObjectId := stateNature.subject.id =>
                { explanation := "限定建设事业属于国家范围。", value := .term nationalState }
          | NOUN "建设" =>
              model_word buildingAction : ObjectId := ⟨"cn.constitution.art29.nationBuildingAction"⟩ =>
                { explanation := "为参与对象的事业活动，不与第二款武装力量建设混同。", value := .term buildingAction }
          | NOUN "事业" =>
              model_word nationBuilding : ObjectId := ⟨"cn.constitution.art29.nationBuilding"⟩ =>
                { explanation := "另列参加国家建设的任务，不是具体项目的授权。",
                  value := .term nationBuilding }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜努力为人民服务
      | VERB .conj
        | ADV "努力" =>
            model_word effort : ObjectId := ⟨"cn.constitution.art29.effortToServe"⟩ =>
              { explanation := "只支配为人民服务，不修饰全部任务。", value := .term effort }
        -- AI 层级原文：介词短语·修饰｜为人民
        | ADP .adjunction
          | ADP "为",
            { explanation := "引出服务对象。", value := .term constitutionalMissions.beneficiaries }
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word beneficiaries : ObjectId := popularSovereignty.holder =>
                  { explanation := "服务对象，区别于承担任务的武装力量。", value := .term beneficiaries }
        | VERB "服务" =>
            model_word publicService : ObjectId := ⟨"cn.constitution.art29.publicService"⟩ =>
              { explanation := "另列为人民服务；「努力」只限定这一项。",
                value := .term publicService }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase root_field scopeFor :
              (ObjectId → List (NKind × ObjectId × ObjectId × Option ObjectId)) :=
              (fun candidate => if candidate == constitutionalMissions.forces then
                [(NKind.purpose, constitutionalMissions.consolidation, constitutionalMissions.consolidate, none),
                 (NKind.purpose, constitutionalMissions.resistance, constitutionalMissions.resist, none),
                 (NKind.purpose, constitutionalMissions.protectCountry, constitutionalMissions.homeland, none),
                 (NKind.purpose, constitutionalMissions.protectWork, constitutionalMissions.peacefulLabor,
                   some constitutionalMissions.peacefulCharacter),
                 (NKind.purpose, constitutionalMissions.participation, constitutionalMissions.nationBuilding,
                   some constitutionalMissions.buildingAction),
                 (NKind.purpose, constitutionalMissions.publicService, constitutionalMissions.beneficiaries,
                   some constitutionalMissions.effort)] else []) =>
            model_phrase root_field missionsFor : (ObjectId → List (NKind × ObjectId)) :=
              (fun candidate => (constitutionalMissions.scopeFor candidate).map fun (kind, act, target, _) =>
                (kind, if act == constitutionalMissions.publicService then act else target)) =>
            model_phrase missionEvidence :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × ObjectId × FactStatus)) :=
              (fun actor performs qualifies national =>
                (constitutionalMissions.scopeFor actor).map fun (_, act, target, facet) =>
                  let extra := if act == constitutionalMissions.protectWork then
                      qualifies actor act target constitutionalMissions.workers
                    else if act == constitutionalMissions.participation then
                      national actor act target constitutionalMissions.nationalState
                    else .established
                  (act, target, (performs actor act target).and
                    (extra.and (facet.elim .established (qualifies actor act target))))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量。
  | S buildDefenseInstitutions source 29 "2"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "加强建设和增强国防力量的国家职责。", value := .term state }
    -- AI 层级原文：动词短语｜加强武装力量的革命化、现代化、正规化的建设，增强国防力量
    | VERB
      -- AI 层级原文：动词短语｜加强武装力量的革命化、现代化、正规化的建设
      | VERB
        | VERB "加强" =>
            model_word strengthen : ObjectId := ⟨"cn.constitution.art29.strengthenDefenseInstitutions"⟩ =>
              { explanation := "国家义务之一，修饰建设。", value := .term strengthen }
        -- AI 层级原文：名词短语｜武装力量的革命化、现代化、正规化的建设
        | NOUN
          -- AI 层级原文：名词短语·修饰｜武装力量的革命化、现代化、正规化的
          | NOUN .adjunction
            -- AI 层级原文：名词短语·修饰｜武装力量的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜武装力量
              | NOUN
                | ADJ "武装" =>
                    model_word root_field armed : ObjectId := armedForcesBelong.armed =>
                      { explanation := "复用同条第一款的机构类别限定。", value := .term armed }
                | NOUN "力量" =>
                    model_word root_field forces : ObjectId := armedForcesBelong.forces =>
                      { explanation := "复用第一款的对象；此处职责主体仍是国家。",
                        value := .term forces }
                , { formalization := fun node => use_term complianceDuty.armedForcesTerm => node }
              | PART "的",
                { explanation := "三个方向均为武装力量建设方向。", value := .term buildDefenseInstitutions.forces }
            -- AI 层级原文：名词短语｜革命化、现代化、正规化
            | NOUN collect_selected directions
              | NOUN "革命化" =>
                  model_word revolutionary : ObjectId := ⟨"cn.constitution.art29.revolutionary"⟩ =>
                    { explanation := "建设方向之一。", value := .term revolutionary }
              | PUNCT "、"
              | NOUN "现代化" .conj =>
                  model_word modernized : ObjectId := ⟨"cn.constitution.art29.modernized"⟩ =>
                    { explanation := "独立列举的现代化方向。", value := .term modernized }
              | PUNCT "、"
              | NOUN "正规化" .conj =>
                  model_word regularized : ObjectId := ⟨"cn.constitution.art29.regularized"⟩ =>
                    { explanation := "独立列举的正规化方向。", value := .term regularized }
            | PART "的",
              { explanation := "三个方向共享建设。", value := .term buildDefenseInstitutions.directions }
          | NOUN "建设" =>
              model_word building : ObjectId := ⟨"cn.constitution.art29.institutionalBuilding"⟩ =>
                { explanation := "三个方向共同限定建设，不承诺具体执行手段。", value := .term building }
        , { description := "三个方向共同限定建设，不能由方向名称推出具体措施。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜增强国防力量
      | VERB .conj
        | VERB "增强" =>
            model_word augment : ObjectId := ⟨"cn.constitution.art29.augmentDefenseCapacity"⟩ =>
              { explanation := "后项独立职责，不等同于前三个建设方向。", value := .term augment }
        -- AI 层级原文：名词短语｜国防力量
        | NOUN export_term defenseCapacityTerm
          | NOUN "国防" =>
              model_word defenseDomain : ObjectId := ⟨"cn.constitution.art29.defenseDomain"⟩ =>
                { explanation := "限定力量的国防领域。", value := .term defenseDomain }
          | NOUN "力量" =>
              model_word defenseCapacity : ObjectId := ⟨"cn.constitution.art29.defenseCapacity"⟩ =>
                { explanation := "第二项职责的国防力量，不和武装力量概念混同。", value := .term defenseCapacity }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field buildFor : (ObjectId → List (ObjectId × ObjectId) × Option ObjectId) :=
              (fun actor => if actor == buildDefenseInstitutions.state then
                  (buildDefenseInstitutions.directions.map (fun aspect => (buildDefenseInstitutions.forces, aspect)),
                  some buildDefenseInstitutions.defenseCapacity) else ([], none)) =>
            model_phrase dutiesWithContext :
              (ObjectId → List (ObjectId × ObjectId × Option ObjectId)) :=
              (fun actor => if actor == buildDefenseInstitutions.state then
                  buildDefenseInstitutions.directions.map (fun aspect =>
                    (buildDefenseInstitutions.strengthen, buildDefenseInstitutions.building, some aspect)) ++
                  [(buildDefenseInstitutions.augment, buildDefenseInstitutions.defenseCapacity,
                    some buildDefenseInstitutions.defenseDomain)]
                else []) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalDefense

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.NationalDefense
open CnLaw.Semantics.Constitution.GeneralPrinciple (popularSovereignty)

private def sentences := article29.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def missions := constitutionalMissions.model.expected
#guard armedForcesBelong.holder == popularSovereignty.holder
#guard armedForcesBelong.model.expected.modality == .purpose
#guard missions.forces == armedForcesBelong.model.expected.forces
#guard buildDefenseInstitutions.model.expected.forces == missions.forces
#guard missions.modality == .purpose
#guard buildDefenseInstitutions.model.expected.modality == .duty
#guard [constitutionalMissions.consolidate, constitutionalMissions.resist, constitutionalMissions.homeland, constitutionalMissions.peacefulLabor,
  constitutionalMissions.nationBuilding, constitutionalMissions.publicService].eraseDups.length == 6

#guard armedForcesBelong.model.expected.belonging == (complianceDuty.armedForces, popularSovereignty.holder)
#guard (missions.missionsFor complianceDuty.armedForces).length == 6
#guard (missions.missionsFor complianceDuty.armedForces).all (·.1 == .purpose)
#guard (missions.missionsFor popularSovereignty.holder).isEmpty

#guard buildDefenseInstitutions.model.expected.buildFor armedForcesBelong.state ==
  ([(complianceDuty.armedForces, buildDefenseInstitutions.revolutionary),
    (complianceDuty.armedForces, buildDefenseInstitutions.modernized),
    (complianceDuty.armedForces, buildDefenseInstitutions.regularized)],
   some buildDefenseInstitutions.defenseCapacity)
#guard (buildDefenseInstitutions.model.expected.buildFor ⟨"differentActor"⟩) == ([], none)
#guard armedForcesBelong.termEntries.any (fun entry => !entry.declaresTerm && entry.spelling == "武装力量")

#guard armedForcesBelong.owningPrinciple.subject == armedForcesBelong.forces
#guard armedForcesBelong.owningPrinciple.property.2.1 == armedForcesBelong.holder
#guard (constitutionalMissions.scopeFor constitutionalMissions.forces).filter
  (fun row => row.2.2.2 == some constitutionalMissions.effort) ==
  [(.purpose, constitutionalMissions.publicService, popularSovereignty.holder,
    some constitutionalMissions.effort)]
#guard (buildDefenseInstitutions.dutiesWithContext buildDefenseInstitutions.state).filter
  (fun row => row.1 == buildDefenseInstitutions.augment) ==
  [(buildDefenseInstitutions.augment, buildDefenseInstitutions.defenseCapacity,
    some buildDefenseInstitutions.defenseDomain)]

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
  if row.source.provision.paragraph == "2" then
    groups.contains ["武装力量的", "革命化、现代化、正规化", "的"] &&
      groups.contains ["增强", "国防力量"]
  else if row.source.quotation.startsWith "它" then
    groups.contains ["它的任务", "是", "巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务", "。"] &&
      groups.contains ["保卫", "祖国"] && groups.contains ["保卫", "人民的和平劳动"] &&
      groups.contains ["努力", "为人民", "服务"]
  else groups.contains ["中华人民共和国的武装力量", "属于人民", "。"]

open constitutionalMissions in
#guard
  let subject := complianceDuty.armedForces
  let people := popularSovereignty.holder
  let tasks := [(consolidation, consolidate), (resistance, resist), (protectCountry, homeland),
    (protectWork, peacefulLabor), (participation, nationBuilding), (publicService, people)]
  let run := fun who missing => missionEvidence who
    (fun actor act target =>
      if actor == subject && tasks.contains (act, target) then .established else .negated)
    (fun actor act target key =>
      if actor != subject || ![(protectWork, peacefulLabor, people), (protectWork, peacefulLabor, peacefulCharacter),
          (participation, nationBuilding, buildingAction), (publicService, people, effort)].contains (act, target, key)
      then .negated else if key == missing then .undetermined else .established)
    (fun actor act target state =>
      if actor == subject && act == participation && target == nationBuilding && state == armedForcesBelong.state
      then .established else .negated)
  (run people effort).isEmpty &&
    run subject mandate == tasks.map (fun (act, target) => (act, target, .established)) &&
    [people, peacefulCharacter].all (fun key =>
      (run subject key).filter (·.2.2 != .established) == [(protectWork, peacefulLabor, .undetermined)]) &&
    (run subject effort).filter (·.2.2 != .established) == [(publicService, people, .undetermined)]
CNLAW-END-TESTS -/
