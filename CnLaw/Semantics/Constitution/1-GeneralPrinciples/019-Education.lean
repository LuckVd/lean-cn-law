import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：教育事业、教育范围与普通话

区分国家发展教育的职责、教育对象及社会力量依法办教育的鼓励。
普及初等义务教育的规范不自动延伸到其他教育阶段；推广普通话不等于禁止其他语言。
-/
namespace CnLaw.Semantics.Constitution.Education

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article19
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展社会主义的教育事业，提高全国人民的科学文化水平。
  | S developEducation source 19 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "两项职责共用主体，不指派某个具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜发展社会主义的教育事业，提高全国人民的科学文化水平
    | VERB
      -- AI 层级原文：动词短语｜发展社会主义的教育事业
      | VERB
        | VERB "发展" =>
            model_word expansion : ObjectId := ⟨"cn.constitution.art19.educationDevelopment"⟩ =>
              { explanation := "以教育事业为对象的第一项国家职责。", value := .term expansion }
        -- AI 层级原文：名词短语｜社会主义的教育事业
        | NOUN
          -- AI 层级原文：名词短语·修饰｜社会主义的
          | NOUN .adjunction
            | NOUN "社会主义" =>
                model_word socialistEducationCharacter : ObjectId := stateNature.ideology =>
                  { explanation := "说明教育事业的限定方式。", value := .term socialistEducationCharacter }
            | PART "的",
                { explanation := "将社会主义这一性质限定于教育事业。", value := .term developEducation.socialistEducationCharacter }
          -- AI 层级原文：名词短语｜教育事业
          | NOUN
            | NOUN "教育" =>
                model_word educationDomain : ObjectId := ⟨"cn.constitution.art19.educationDomain"⟩ =>
                  { explanation := "中心概念限定为教育。", value := .term educationDomain }
            | NOUN "事业" =>
                model_word education : ObjectId := ⟨"cn.constitution.art19.socialistEducation"⟩ =>
                  { explanation := "本款规定发展这一教育事业；下款具体教育措施另列。",
                    value := .term education }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜提高全国人民的科学文化水平
      | VERB .conj
        | VERB "提高" =>
            model_word advanceLiteracy : ObjectId := ⟨"cn.constitution.art19.raiseLiteracy"⟩ =>
              { explanation := "以全国人民科学文化水平为对象的第二项职责。", value := .term advanceLiteracy }
        -- AI 层级原文：名词短语｜全国人民的科学文化水平
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全国人民的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全国人民
            | NOUN
              | NOUN "全国" =>
                  model_word countrywide : ObjectId := ⟨"cn.constitution.art19.countrywide"⟩ =>
                    { explanation := "限定所称人民为全国范围，不限于某个教育阶段。", value := .term countrywide }
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word people : ObjectId := popularSovereignty.holder =>
                      { explanation := "提高科学文化水平面向全国人民，不仅是下文受教育的劳动者。", value := .term people }
            | PART "的",
                { explanation := "科学文化水平的主体为全国人民。", value := .term (developEducation.people, developEducation.countrywide) }
          -- AI 层级原文：名词短语｜科学文化水平
          | NOUN
            | NOUN "科学" =>
                model_word scienceAspect : ObjectId := ⟨"cn.constitution.art19.scientificLiteracyAspect"⟩ =>
                  { explanation := "提高的是科学水平方面。", value := .term scienceAspect }
            | NOUN "文化" =>
                model_word cultureAspect : ObjectId := ⟨"cn.constitution.art19.culturalLiteracyAspect"⟩ =>
                  { explanation := "文化方面不由科学方面的证据代替。", value := .term cultureAspect }
            | NOUN "水平" =>
                model_word literacy : ObjectId := ⟨"cn.constitution.art19.scientificCulturalLiteracy"⟩ =>
                  { explanation := "全民科学文化水平是提高的对象，不是已完成的指标或一个学历条件。",
                    value := .term literacy }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (ObjectId → List (NKind × ObjectId × ObjectId)) :=
              (fun who => if who == developEducation.state then
                [(developEducation.modality, developEducation.expansion, developEducation.education),
                 (developEducation.modality, developEducation.advanceLiteracy, developEducation.literacy)] else []) =>
            model_phrase dutiesWithFacets :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun who evidence => (duties who).map fun (_, act, object) =>
                let aspects := if act == developEducation.expansion then
                  [developEducation.socialistEducationCharacter, developEducation.educationDomain]
                else [developEducation.people, developEducation.countrywide, developEducation.scienceAspect, developEducation.cultureAspect]
                (act, object, aspects.foldl
                  (fun status aspect => status.and (evidence act object aspect)) .established)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育。
  | S educationalStages source 19 "2"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "各教育阶段措施的共同主体。", value := .term state }
    -- AI 层级原文：动词短语｜举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育
    | VERB
      -- AI 层级原文：动词短语｜举办各种学校
      | VERB
        | VERB "举办" =>
            model_word runSchools : ObjectId := ⟨"cn.constitution.art19.runSchools"⟩ =>
              { explanation := "举办各种学校，无封闭的学校类型表。", value := .term runSchools }
        -- AI 层级原文：名词短语｜各种学校
        | NOUN
          | DET "各种" =>
              model_word schoolKinds : CnLaw.LegalModel.ScopeQuantifier :=
                .universal =>
                  { explanation := "对适用的学校种类逐项考察，不限于某一类，也不在这里列出封闭名单。", value := .term schoolKinds }
          | NOUN "学校" =>
              model_word schools : ObjectId := ⟨"cn.constitution.art19.schools"⟩ =>
                { explanation := "「各种」不设封闭的学校种类清单。", value := .term schools }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜普及初等义务教育
      | VERB .conj
        | VERB "普及" =>
            model_word universalize : ObjectId := ⟨"cn.constitution.art19.universalize"⟩ =>
              { explanation := "所普及者只有初等义务教育。", value := .term universalize }
        -- AI 层级原文：名词短语｜初等义务教育
        | NOUN export_term compulsoryPrimaryTerm
          | ADJ "初等" =>
              model_word primaryLevel : ObjectId := ⟨"cn.constitution.art19.primaryEducationalStage"⟩ =>
                { explanation := "限定普及所对应的阶段。", value := .term primaryLevel }
          | NOUN "义务" =>
              model_word compulsoryCharacter : ObjectId := ⟨"cn.constitution.art19.compulsoryCharacter"⟩ =>
                { explanation := "并非所有初等教育名称都当然满足本项。", value := .term compulsoryCharacter }
          | NOUN "教育" =>
              model_word compulsoryPrimary : ObjectId := ⟨"cn.constitution.art19.compulsoryPrimary"⟩ =>
                { explanation := "普及所指为初等义务教育，不能由此把以后各项都当作义务教育。",
                  value := .term compulsoryPrimary }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展中等教育、职业教育和高等教育
      | VERB .conj
        | VERB "发展" =>
            model_word expandFurtherEducation : ObjectId := ⟨"cn.constitution.art19.expandFurtherEducation"⟩ =>
              { explanation := "同时支配中等、职业、高等教育。", value := .term expandFurtherEducation }
        -- AI 层级原文：名词短语｜中等教育、职业教育和高等教育
        | NOUN collect_selected further
          -- AI 层级原文：名词短语｜中等教育
          | NOUN export_term secondaryEducationTerm
            | ADJ "中等" =>
                model_word secondaryLevel : ObjectId := ⟨"cn.constitution.art19.secondaryEducationalStage"⟩ =>
                  { explanation := "不同于初等或高等。", value := .term secondaryLevel }
            | NOUN "教育" =>
                model_word secondary : ObjectId := ⟨"cn.constitution.art19.secondaryEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：中等教育。", value := .term secondary }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜职业教育
          | NOUN .conj export_term vocationalEducationTerm
            | NOUN "职业" =>
                model_word vocationalNature : ObjectId := ⟨"cn.constitution.art19.vocationalEducationalKind"⟩ =>
                  { explanation := "这里按性质区分，不把职业教育强划到一个阶段。", value := .term vocationalNature }
            | NOUN "教育" =>
                model_word vocational : ObjectId := ⟨"cn.constitution.art19.vocationalEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：职业教育。", value := .term vocational }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜高等教育
          | NOUN .conj export_term higherEducationTerm
            | ADJ "高等" =>
                model_word higherLevel : ObjectId := ⟨"cn.constitution.art19.higherEducationalStage"⟩ =>
                  { explanation := "与中等、职业并列列为发展对象。", value := .term higherLevel }
            | NOUN "教育" =>
                model_word higher : ObjectId := ⟨"cn.constitution.art19.higherEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：高等教育。", value := .term higher }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜并且发展学前教育
      | VERB .conj
        | CCONJ "并且" =>
            model_word also : (List (ObjectId × ObjectId) → ObjectId → ObjectId → List (ObjectId × ObjectId)) :=
              (fun prior action target => prior ++ [(action, target)]) =>
                { explanation := "学前教育另由第二个发展支配，不能并入初等义务教育。", value := .term also }
        | VERB "发展" =>
            model_word expandPreschool : ObjectId := ⟨"cn.constitution.art19.expandPreschool"⟩ =>
              { explanation := "并且另列发展学前教育。", value := .term expandPreschool }
        -- AI 层级原文：名词短语｜学前教育
        | NOUN export_term preschoolEducationTerm
          | ADJ "学前" =>
              model_word preschoolLevel : ObjectId := ⟨"cn.constitution.art19.preschoolEducationalStage"⟩ =>
                { explanation := "单列学前，不能据此当作初等义务。", value := .term preschoolLevel }
          | NOUN "教育" =>
              model_word preschool : ObjectId := ⟨"cn.constitution.art19.preschoolEducation"⟩ =>
                { explanation := "学前教育是另外明列的发展职责，并非初等义务教育。",
                  value := .term preschool }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field priorities : (List (ObjectId × ObjectId)) :=
              (educationalStages.also
                ([(educationalStages.runSchools, educationalStages.schools),
                  (educationalStages.universalize, educationalStages.compulsoryPrimary)] ++
                 educationalStages.further.map (fun (_, target) => (educationalStages.expandFurtherEducation, target)))
                educationalStages.expandPreschool educationalStages.preschool) =>
            model_phrase stageEvidence :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun inScope who observe feature =>
                let scope := if who == educationalStages.state then inScope else .negated
                priorities.map fun (act, target) =>
                  let facets := if target == educationalStages.compulsoryPrimary then
                    [educationalStages.primaryLevel, educationalStages.compulsoryCharacter]
                  else if target == educationalStages.preschool then [educationalStages.preschoolLevel]
                  else educationalStages.further.filterMap fun (facet, stage) =>
                    if stage == target then some facet else none
                  let tested := facets.foldl (fun status aspect => status.and (feature act target aspect)) .established
                  (act, target, (scope.and (observe act target)).and tested)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才。
  | S widerEducation source 19 "3"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "四项政策的共同主体，不据此指定个案学校。", value := .term state }
    -- AI 层级原文：动词短语｜发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才
    | VERB
      -- AI 层级原文：动词短语｜发展各种教育设施
      | VERB
        | VERB "发展" =>
            model_word expandFacilities : ObjectId := ⟨"cn.constitution.art19.expandFacilities"⟩ =>
              { explanation := "制定发展教育设施的职责，不要求受教育者先属于所列劳动类别。", value := .term expandFacilities }
        -- AI 层级原文：名词短语｜各种教育设施
        | NOUN
          | DET "各种" =>
              model_word facilityKinds : CnLaw.LegalModel.ScopeQuantifier :=
                .universal =>
                  { explanation := "对适用的教育设施种类逐项考察，不限于某一类，也不在这里列出封闭名单。", value := .term facilityKinds }
          | NOUN "教育" =>
              model_word facilitiesPurpose : ObjectId := developEducation.educationDomain =>
                { explanation := "设施就是教育用途，非任意建筑。", value := .term facilitiesPurpose }
          | NOUN "设施" =>
              model_word facilities : ObjectId := ⟨"cn.constitution.art19.educationFacilities"⟩ =>
                { explanation := "教育设施发展是一项独立职责，不限于后段列举的劳动者。",
                  value := .term facilities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜扫除文盲
      | VERB .conj
        | VERB "扫除" =>
            model_word removeIlliteracy : ObjectId := ⟨"cn.constitution.art19.removeIlliteracy"⟩ =>
              { explanation := "扫除文盲是职责，不由条文认定个人或群体识字情况。",
                value := .term removeIlliteracy }
        | NOUN "文盲" =>
            model_word illiteracy : ObjectId := ⟨"cn.constitution.art19.illiteracy"⟩ =>
              { explanation := "指要减少的不识字状态，不是扫除具有该状态的人。", value := .term illiteracy }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对工人、农民、国家工作人员和其他劳动者
        | ADP .adjunction
          | ADP "对" =>
              model_word participants : (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (workers, peasants, stateStaff, otherWorkers) =>
                  workers.or (peasants.or (stateStaff.or otherWorkers))) =>
                { explanation := "限定受教对象，四类身份择一。", value := .term participants }
          -- AI 层级原文：名词短语｜工人、农民、国家工作人员和其他劳动者
          | NOUN
            | NOUN "工人" =>
                model_word workers : ObjectId := ⟨"cn.constitution.art19.workers"⟩ =>
                  { explanation := "受教对象之一；不等同所有具体工人都具备同一资格。", value := .term workers }
            | PUNCT "、"
            | NOUN "农民" .conj =>
                model_word farmers : ObjectId := ⟨"cn.constitution.art19.farmers"⟩ =>
                  { explanation := "与工人并列，不限于工农联盟成员。", value := .term farmers }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家工作人员
            | NOUN .conj export_term stateWorkerTerm
              | NOUN "国家" =>
                  model_word staffState : ObjectId := stateNature.subject.id =>
                    { explanation := "说明从属的国家工作，并非任意工作人员。", value := .term staffState }
              | NOUN "工作" =>
                  model_word publicWork : ObjectId := ⟨"cn.constitution.art19.publicWork"⟩ =>
                    { explanation := "限定工作人员所从事的工作。", value := .term publicWork }
              | NOUN "人员" =>
                  model_word stateStaff : ObjectId := ⟨"cn.constitution.art19.stateStaff"⟩ =>
                    { explanation := "这个完整短语指国家工作人员。", value := .term stateStaff }
            | CCONJ "和",
                { explanation := "四类受教对象择一，限定后面的教育。", value := .term widerEducation.participants }
            -- AI 层级原文：名词短语｜其他劳动者
            | NOUN .conj
              | ADJ "其他" =>
                  model_word otherEmployment : ObjectId := ⟨"cn.constitution.art19.openWorkerCategory"⟩ =>
                    { explanation := "列举不封闭；仍须证成劳动者身份。", value := .term otherEmployment }
              | NOUN "劳动者" =>
                  model_word otherWorkers : ObjectId := ⟨"cn.constitution.art19.otherWorkers"⟩ =>
                    { explanation := "此外的劳动者；不把四项当作同时成立。", value := .term otherWorkers }
          , { description := "四类对象仅限定「进行……的教育」；不要求同一人兼具各类身份。" }
        | VERB "进行" =>
            model_word provideInstruction : ObjectId := ⟨"cn.constitution.art19.provideInstruction"⟩ =>
              { explanation := "支配下层五类教育内容。", value := .term provideInstruction }
        -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜政治、文化、科学、技术、业务的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务
            | NOUN collect_selected subjects
              | NOUN "政治" =>
                  model_word politics : ObjectId := ⟨"cn.constitution.art19.politics"⟩ =>
                    { explanation := "五项教育内容均由进行教育统领。", value := .term politics }
              | PUNCT "、"
              | NOUN "文化" .conj =>
                  model_word culture : ObjectId := ⟨"cn.constitution.art19.culture"⟩ =>
                    { explanation := "这里只标教育内容，不判定具体课程。", value := .term culture }
              | PUNCT "、"
              | NOUN "科学" .conj =>
                  model_word science : ObjectId := ⟨"cn.constitution.art19.science"⟩ =>
                    { explanation := "科学教育内容。", value := .term science }
              | PUNCT "、"
              | NOUN "技术" .conj =>
                  model_word technology : ObjectId := ⟨"cn.constitution.art19.technology"⟩ =>
                    { explanation := "技术教育内容。", value := .term technology }
              | PUNCT "、"
              | NOUN "业务" .conj =>
                  model_word professionalSkills : ObjectId := ⟨"cn.constitution.art19.professionalSkills"⟩ =>
                    { explanation := "业务教育内容。", value := .term professionalSkills }
            | PART "的",
                { explanation := "前列五项共同修饰教育。", value := .term widerEducation.subjects }
          | NOUN "教育" =>
              model_word instruction : ObjectId := ⟨"cn.constitution.art19.instruction"⟩ =>
                { explanation := "此处是给予列明对象的教育，而非主持学校或发展设施。", value := .term instruction }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励自学成才
      | VERB .conj
        | VERB "鼓励" =>
            model_word encourageLearning : ObjectId := ⟨"cn.constitution.art19.encourageLearning"⟩ =>
              { explanation := "是鼓励，不规定每个人必须参与自学。", value := .term encourageLearning }
        -- AI 层级原文：动词短语｜自学成才
        | VERB
          | VERB "自学" =>
              model_word learningMode : ObjectId := ⟨"cn.constitution.art19.selfDirectedMeans"⟩ =>
                { explanation := "鼓励的方式是自学，不另设法定资格。", value := .term learningMode }
          | VERB "成才" =>
              model_word selfStudy : ObjectId := ⟨"cn.constitution.art19.selfDirectedStudy"⟩ =>
                { explanation := "鼓励自学成才另成一项，不被前一项的教育对象倒挂限制。",
                  value := .term selfStudy }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field programs :
              (FactStatus → (ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) :=
              (fun scope classify =>
                let participants := widerEducation.participants
                  (classify widerEducation.workers, classify widerEducation.farmers,
                   classify widerEducation.stateStaff, classify widerEducation.otherWorkers)
                ([(widerEducation.facilities, scope), (widerEducation.removeIlliteracy, scope),
                  (widerEducation.selfStudy, scope)],
                 widerEducation.subjects.map fun topic =>
                    (topic, scope.and participants))) =>
            model_phrase scopeByObject :
              (FactStatus → ObjectId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) :=
              (fun inScope who classify applies =>
                let scope := if who == widerEducation.state then inScope else .negated
                let (_, topics) := programs scope classify
                ([(widerEducation.facilities, scope.and (applies widerEducation.expandFacilities
                     widerEducation.facilities widerEducation.facilitiesPurpose)),
                  (widerEducation.removeIlliteracy, scope.and (applies widerEducation.removeIlliteracy
                     widerEducation.illiteracy widerEducation.illiteracy)),
                  (widerEducation.selfStudy, scope.and (applies widerEducation.encourageLearning
                     widerEducation.selfStudy widerEducation.learningMode))],
                 topics.map fun (topic, evidence) =>
                   (topic, evidence.and (applies widerEducation.provideInstruction widerEducation.instruction topic)))) =>
              node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业。
  | S encourageSocialEducation source 19 "4"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "本条的鼓励主体，不指定准入机关。", value := .term state }
    -- AI 层级原文：动词短语｜鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
    | VERB
      | VERB "鼓励" =>
          model_word encourage : ObjectId := ⟨"cn.constitution.art19.encourageLegalEducation"⟩ =>
            { explanation := "鼓励是政策规范效果，不能当作准入许可。", value := .term encourage }
      -- AI 层级原文：从句｜集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
      | S
        -- AI 层级原文：名词短语｜集体经济组织、国家企业事业组织和其他社会力量
        | NOUN
          -- AI 层级原文：名词短语｜集体经济组织
          | NOUN
            | ADJ "集体" =>
                model_word collectiveCharacter : ObjectId := economicAutonomy.collectiveCharacter =>
                  { explanation := "与第十七条同一集体性质。", value := .term collectiveCharacter }
            | NOUN "经济" =>
                model_word economicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限定该组织属于经济领域。", value := .term economicDomain }
            | NOUN "组织" =>
                model_word collectiveOrganization : ObjectId := economicAutonomy.organization =>
                  { explanation := "复用前条集体经济组织概念。", value := .term collectiveOrganization }
            , { formalization := fun node => use_term economicAutonomy.collectiveOrganizationTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜国家企业事业组织
          | NOUN .conj export_term stateEnterpriseInstitutionTerm
            -- AI 层级原文：名词短语·修饰｜国家
            | NOUN .adjunction
              | NOUN "国家" =>
                  model_word institutionalState : ObjectId := stateNature.subject.id =>
                    { explanation := "限定企业事业组织的国家关系，不等同于国家机关。", value := .term institutionalState }
            -- AI 层级原文：名词短语｜企业事业组织
            | NOUN
              -- AI 层级原文：名词短语·修饰｜企业事业
              | NOUN .adjunction collect_selected stateBodies
                | NOUN "企业" =>
                    model_word enterpriseBranch : ObjectId := ⟨"cn.constitution.art19.educationEnterpriseOrganizer"⟩ =>
                      { explanation := "国家企业和国家事业组织的一个方面，与下项分开。", value := .term enterpriseBranch }
                | NOUN "事业" .conj =>
                    model_word institutionBranch : ObjectId := ⟨"cn.constitution.art19.educationInstitutionOrganizer"⟩ =>
                      { explanation := "另一类国家事业组织。", value := .term institutionBranch }
              | NOUN "组织" =>
                  model_word stateInstitution : ObjectId := ⟨"cn.constitution.art19.stateInstitution"⟩ =>
                    { explanation := "国家企业事业组织是第二类办学主体。", value := .term stateInstitution }
          | CCONJ "和",
              { explanation := "举办者按类别分别认定，符合其中一类即可。", value := .term FactStatus.or }
          -- AI 层级原文：名词短语｜其他社会力量
          | NOUN .conj
            | ADJ "其他" =>
                model_word otherCategory : ObjectId := ⟨"cn.constitution.art19.otherSocialEducationProviders"⟩ =>
                  { explanation := "前列之外仍可在有法律依据时被鼓励。", value := .term otherCategory }
            | NOUN "社会" =>
                model_word socialScope : ObjectId := ⟨"cn.constitution.art19.socialScopeOfProviders"⟩ =>
                  { explanation := "限定其他办学力量的社会性。", value := .term socialScope }
            | NOUN "力量" =>
                model_word otherSocial : ObjectId := ⟨"cn.constitution.art19.otherSocial"⟩ =>
                  { explanation := "其他社会力量是开放类别，不凭本句认定办学资格。", value := .term otherSocial }
        -- AI 层级原文：动词短语｜依照法律规定举办各种教育事业
        | VERB
          -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP .adjunction
            | ADP "依照" =>
                model_word accordingTo : (ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
                  CnLaw.Semantics.Constitution.StateEnterprise.democraticManagement.accordingTo =>
                    { explanation := "按法律规定查举办行为。三类主体均在此范围之内。", value := .term accordingTo }
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律" =>
                  model_word statute : ObjectId := ⟨"cn.constitution.art19.educationProviderStatute"⟩ =>
                    { explanation := "鼓励指依法举办教育，不替代其他法律对准入的规定。", value := .term statute }
              | NOUN "规定" =>
                  model_word schoolLegalBasis : ObjectId := ⟨"cn.constitution.art19.schoolLegalBasis"⟩ =>
                    { explanation := "法定依据限定被鼓励的办学活动。", value := .term schoolLegalBasis }
          | VERB "举办" =>
              model_word operate : ObjectId := ⟨"cn.constitution.art19.operateEducationEnterprise"⟩ =>
                { explanation := "国家鼓励的是举办教育事业这一行为。", value := .term operate }
          -- AI 层级原文：名词短语｜各种教育事业
          | NOUN
            | DET "各种" =>
                model_word educationKinds : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                    { explanation := "对适用的教育事业种类逐项考察，不限于某一类，也不在这里列出封闭名单。", value := .term educationKinds }
            | NOUN "教育" =>
                model_word educationDomain : ObjectId := developEducation.educationDomain =>
                  { explanation := "举办事项是教育，不限于学校。", value := .term educationDomain }
            | NOUN "事业" =>
                model_word educationalEnterprise : ObjectId := ⟨"cn.constitution.art19.institutionalEducation"⟩ =>
                  { explanation := "教育事业作为行为客体，不与创办其他事业混同。", value := .term educationalEnterprise }
      , { description := "国家鼓励三类主体依法办教育；这不是某一学校已经依法取得准入的证明。",
          formalization := fun node =>
            model_phrase root_field support :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, collective, stateEnterpriseOrInstitution, otherSocial, legalBasis) =>
                  inScope.and ((collective.or (stateEnterpriseOrInstitution.or otherSocial)).and legalBasis)
                blocked := fun _ => .negated
                effect := .purpose } =>
            model_phrase root_field encourageFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun scope classify legal =>
                encourageSocialEducation.support.activeStatus
                  (scope, classify encourageSocialEducation.collectiveOrganization,
                   classify encourageSocialEducation.stateInstitution, classify encourageSocialEducation.otherSocial,
                   encourageSocialEducation.accordingTo encourageSocialEducation.statute
                     encourageSocialEducation.schoolLegalBasis (fun _ => legal))) =>
            model_phrase encouragementFor :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × NKind × ObjectId) :=
              (fun scope who organizer classify stateLink legal =>
                let inScope := if who == encourageSocialEducation.state then scope else .negated
                let collective := classify organizer encourageSocialEducation.collectiveOrganization
                let stateBodies :=
                  encourageSocialEducation.stateBodies.foldl (fun status branch =>
                    status.or (stateLink organizer branch encourageSocialEducation.institutionalState)) FactStatus.negated
                let other := (classify organizer encourageSocialEducation.otherSocial).and
                  ((classify organizer encourageSocialEducation.otherCategory).and
                    (classify organizer encourageSocialEducation.socialScope))
                let valid := encourageSocialEducation.accordingTo
                  encourageSocialEducation.statute encourageSocialEducation.schoolLegalBasis
                  (legal organizer encourageSocialEducation.operate encourageSocialEducation.educationalEnterprise)
                (encourageSocialEducation.support.activeStatus (inScope, collective, stateBodies, other, valid),
                  encourageSocialEducation.support.effect, encourageSocialEducation.encourage)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家推广全国通用的普通话。
  | S promotePutonghua source 19 "5"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "推广普通话的规范主体。", value := .term state }
    -- AI 层级原文：动词短语｜推广全国通用的普通话
    | VERB
      | VERB "推广" =>
          model_word promote : ObjectId := ⟨"cn.constitution.art19.promoteStandardMandarin"⟩ =>
            { explanation := "推广只规定积极行动，不能推出禁止语言或方言。", value := .term promote }
      -- AI 层级原文：名词短语｜全国通用的普通话
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国通用的
        | VERB .adjunction
          | NOUN "全国" =>
              model_word countrywide : ObjectId := developEducation.countrywide =>
                { explanation := "限定通用范围为全国，不推出只允许一种语言。", value := .term countrywide }
          | VERB "通用" =>
              model_word commonUsage : ObjectId := ⟨"cn.constitution.art19.commonUsage"⟩ =>
                { explanation := "修饰要推广的普通话，不是对其他语言的禁令。", value := .term commonUsage }
          | PART "的",
              { explanation := "全国通用限定普通话，不是对其他语言的禁止。", value := .term (promotePutonghua.commonUsage, promotePutonghua.countrywide) }
        | NOUN "普通话" export_term putonghuaTerm =>
            model_word putonghua : ObjectId := ⟨"cn.constitution.art19.putonghua"⟩ =>
              { explanation := "推广的对象；本款并未规定禁止使用其他语言或方言。",
                value := .term putonghua }
      , { formalization := fun node =>
            model_phrase root_field promotion : NKind := .duty =>
            model_phrase root_field policy :
              (ObjectId → Option (NKind × ObjectId × ObjectId)) :=
              (fun who => if who == promotePutonghua.state then
                some (promotePutonghua.promotion, promotePutonghua.promote, promotePutonghua.putonghua)
                else none) =>
            model_phrase linguisticScope :
              (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              ⟨promotePutonghua.putonghua, (promotePutonghua.commonUsage, promotePutonghua.countrywide)⟩ =>
            model_phrase evidenceForPromotion :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → Option (NKind × FactStatus)) :=
              (fun who evidence => (policy who).map fun (kind, _, id) =>
                (kind, evidence id promotePutonghua.commonUsage promotePutonghua.countrywide)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Education

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw.Semantics.Constitution.Education

private def sentences := article19.reviewProjection.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard [1, 2, 3, 4, 5].all fun p => (sentences.filter (·.source.provision.paragraph == toString p)).length == 6
#guard developEducation.model.expected.modality == .duty
#guard educationalStages.model.expected.modality == .duty

private def stages := educationalStages.model.expected
#guard (stages.priorities.map (·.2)).eraseDups.length == 6
#guard (stages.priorities.filterMap (fun (action, goal) =>
  if action == educationalStages.universalize then some goal else none))
  == [educationalStages.compulsoryPrimary]

private def participants := widerEducation.participants
#guard participants (.negated, .negated, .established, .negated) == .established
#guard participants (.negated, .negated, .negated, .undetermined) == .undetermined
#guard participants (.negated, .negated, .negated, .negated) == .negated

private def support := encourageSocialEducation.model.expected.support
#guard support.effect == .purpose
#guard support.activeStatus (.established, .negated, .established, .negated, .established) == .established
#guard support.activeStatus (.established, .negated, .negated, .established, .undetermined) == .undetermined
#guard support.activeStatus (.established, .established, .negated, .negated, .negated) == .negated
#guard promotePutonghua.model.expected.promotion == .duty

private def educationFor (eligible : ObjectId) (status : FactStatus) :=
  widerEducation.model.expected.programs .established
    (fun id => if id == eligible then status else .negated)

#guard [widerEducation.workers, widerEducation.farmers,
  widerEducation.stateStaff, widerEducation.otherWorkers].all fun eligible =>
  let results := educationFor eligible .established
  results.1.all (·.2 == .established) && results.2.length == 5 &&
  results.2.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .undetermined).2.all (·.2 == .undetermined)
#guard (educationFor widerEducation.farmers .negated).1.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .negated).2.all (·.2 == .negated)

#guard encourageSocialEducation.model.expected.encourageFor .established
   (fun id => if id == economicAutonomy.organization then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .undetermined else .negated)
  == .undetermined
#guard encourageSocialEducation.model.expected.encourageFor .established
   (fun id => if id == encourageSocialEducation.otherSocial then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .established else .negated)
  == .established
#guard promotePutonghua.termEntries.any (fun e => e.declaresTerm && e.spelling == "普通话")

#guard developEducation.model.expected.duties developEducation.state ==
  [(.duty, developEducation.expansion, developEducation.education),
   (.duty, developEducation.advanceLiteracy, developEducation.literacy)]
#guard promotePutonghua.model.expected.policy promotePutonghua.state ==
  some (.duty, promotePutonghua.promote, promotePutonghua.putonghua)
#guard (promotePutonghua.model.expected.policy ⟨"other"⟩).isNone

#guard (educationalStages.stageEvidence .established educationalStages.state (fun _ _ => .established)
    (fun action target facet =>
      if action == educationalStages.universalize && target == educationalStages.compulsoryPrimary &&
         facet == educationalStages.compulsoryCharacter then .undetermined else .established)).filter
      (fun entry => entry.2.2 == .undetermined) ==
  [(educationalStages.universalize, educationalStages.compulsoryPrimary, .undetermined)]
#guard (developEducation.dutiesWithFacets developEducation.state
    (fun _ _ aspect => if aspect == developEducation.cultureAspect then .undetermined else .established)).map
      (·.2.2) == [.established, .undetermined]
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).1.all (·.2 == .established)
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).2.all (·.2 == .negated)

private def schoolOrganizer : ObjectId := ⟨"facts.education-organizer"⟩

private def systemEncouragement (stateBody : ObjectId) (authorization : FactStatus) :=
  encourageSocialEducation.encouragementFor .established encourageSocialEducation.state schoolOrganizer
    (fun _ _ => .negated)
    (fun who body country =>
      if who == schoolOrganizer && body == stateBody && country == encourageSocialEducation.institutionalState
        then .established else .negated)
    (fun who act subject statute provision =>
      if who == schoolOrganizer && act == encourageSocialEducation.operate &&
        subject == encourageSocialEducation.educationalEnterprise && statute == encourageSocialEducation.statute &&
        provision == encourageSocialEducation.schoolLegalBasis then authorization else .negated)

#guard systemEncouragement encourageSocialEducation.institutionBranch .established
  == (.established, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.enterpriseBranch .undetermined
  == (.undetermined, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.otherSocial .established
  == (.negated, .purpose, encourageSocialEducation.encourage)

#guard promotePutonghua.evidenceForPromotion promotePutonghua.state
  (fun obj verb region => if obj == promotePutonghua.putonghua &&
      verb == promotePutonghua.commonUsage && region == promotePutonghua.countrywide
    then .established else .negated) == some (.duty, .established)

private def childrenFor (tree : Tree) (text : String) (expected : List String) : Bool :=
  tree.subtrees.any (fun phrase =>
    String.join (Tree.tokens phrase) == text &&
    phrase.children.map (fun child => String.join (Tree.tokens child)) == expected)

#guard (sentences.filter (·.legacyDeclarationKey == `encourageSocialEducation)).all (fun row =>
  childrenFor row.tree "国家企业事业组织" ["国家", "企业事业组织"] &&
  childrenFor row.tree "企业事业组织" ["企业事业", "组织"] &&
  childrenFor row.tree "企业事业" ["企业", "事业"])

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard (developEducation.dutiesWithFacets developEducation.state
  (fun _ _ aspect => if aspect == GeneralPrinciple.popularSovereignty.holder then .undetermined
                     else .established)).map (·.2.2) == [.established, .undetermined]

open educationalStages in
#guard further == [(secondaryLevel, secondary), (vocationalNature, vocational), (higherLevel, higher)]
open educationalStages in
#guard further.all fun (missing, stage) =>
  (stageEvidence .established state (fun _ _ => .established)
    (fun act target facet => if act == expandFurtherEducation && target == stage && facet == missing
      then .undetermined else .established)).filter (·.2.2 != .established) ==
      [(expandFurtherEducation, stage, .undetermined)]

open widerEducation in
#guard subjects == [politics, culture, science, technology, professionalSkills]
open widerEducation in
#guard subjects.all fun missing =>
  let (_, results) := scopeByObject .established state
    (fun who => if who == farmers then .established else .negated)
    (fun act target topic => if act != provideInstruction || target != instruction then .negated
                             else if topic == missing then .undetermined else .established)
  results.map (·.1) == subjects &&
  results.filter (·.2 != .established) == [(missing, .undetermined)]
#guard (widerEducation.scopeByObject .established ⟨"other"⟩ (fun _ => .established)
    (fun _ _ _ => .established)).2.all (·.2 == .negated)
#guard systemEncouragement encourageSocialEducation.enterpriseBranch .negated
  == (.negated, .purpose, encourageSocialEducation.encourage)
CNLAW-END-TESTS -/
