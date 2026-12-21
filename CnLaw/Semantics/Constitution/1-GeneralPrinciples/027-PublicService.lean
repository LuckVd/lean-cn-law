import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

/-!
# 宪法总纲：国家机关、人民监督和宪法宣誓

前两款涵盖机构运行、服务和监督；2018 年另增就职公开宣誓的宪法义务。
宣誓义务、依法适用的具体程序、履行事实和任职效力分别处理。
-/
namespace CnLaw.Semantics.Constitution.PublicService

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (popularSovereignty)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Education

formalized_article article27
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜一切国家机关实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义。
  | S accountableAdministration source 27 "1"
    -- AI 层级原文：名词短语｜一切国家机关
    | NOUN
      | DET "一切" =>
          model_word allOrgans : ScopeQuantifier := .universal =>
            { explanation := "各国家机关均适用，不把培训对象当作机构职责主体。"
              value := .term allOrgans }
      -- AI 层级原文：名词短语｜国家机关
      | NOUN
        | NOUN "国家" =>
            model_word organsState : ObjectId := complianceDuty.organState =>
              { explanation := "限定国家机关的归属。", value := .term organsState }
        | NOUN "机关" =>
            model_word stateOrgan : ObjectId := complianceDuty.stateOrgans =>
              { explanation := "复用第五条机关类型，不把工作人员当作机关。", value := .term stateOrgan }
        , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
    -- AI 层级原文：动词短语｜实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义
    | VERB
      -- AI 层级原文：动词短语｜实行精简的原则
      | VERB
        | VERB "实行" =>
            model_word applyPrinciple : ObjectId := ⟨"cn.constitution.art27.applyStreamlining"⟩ =>
              { explanation := "实行精简原则和下列两项制度各分开核对。", value := .term applyPrinciple }
        -- AI 层级原文：名词短语｜精简的原则
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜精简的
          | ADJ .adjunction
            | ADJ "精简" =>
                model_word conciseOperation : ObjectId := ⟨"cn.constitution.art27.streamlinedOperation"⟩ =>
                  { explanation := "限定原则，不单独认定具体机关必须裁员。", value := .term conciseOperation }
            | PART "的",
              { explanation := "精简限定原则。", value := .term accountableAdministration.conciseOperation }
          | NOUN "原则" =>
              model_word streamlining : ObjectId := ⟨"cn.constitution.art27.streamlining"⟩ =>
                { explanation := "精简原则，与其他制度独立。", value := .term streamlining }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行工作责任制
      | VERB .conj
        | VERB "实行" =>
            model_word applyResponsibility : ObjectId := ⟨"cn.constitution.art27.operateWorkResponsibility"⟩ =>
              { explanation := "工作责任制的实行，不是个案处罚。", value := .term applyResponsibility }
        -- AI 层级原文：名词短语｜工作责任制
        | NOUN
          | NOUN "工作" =>
              model_word responsibilityWork : ObjectId := ⟨"cn.constitution.art27.workResponsibilityDomain"⟩ =>
                { explanation := "本款规范机关所承担的工作。", value := .term responsibilityWork }
          | NOUN "责任制" =>
              model_word responsibility : ObjectId := ⟨"cn.constitution.art27.responsibility"⟩ =>
                { explanation := "实行工作责任制，并非个案问责。", value := .term responsibility }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行工作人员的培训和考核制度
      | VERB .conj
        | VERB "实行" =>
            model_word applyStaffSystem : ObjectId := ⟨"cn.constitution.art27.operateStaffSystem"⟩ =>
              { explanation := "培训和考核都落在同一项制度。", value := .term applyStaffSystem }
        -- AI 层级原文：名词短语｜工作人员的培训和考核制度
        | NOUN
          -- AI 层级原文：名词短语·修饰｜工作人员的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜工作人员
            | NOUN
              | NOUN "工作" =>
                  model_word staffWork : ObjectId := ⟨"cn.constitution.art27.personnelWork"⟩ =>
                    { explanation := "限定工作人员角色，不自动要求其为国家机关本身。", value := .term staffWork }
              | NOUN "人员" =>
                  model_word staff : ObjectId := ⟨"cn.constitution.art27.personnel"⟩ =>
                    { explanation := "是该制度覆盖的对象。", value := .term staff }
            | PART "的",
              { explanation := "培训和考核制度共同针对工作人员。", value := .term accountableAdministration.staff }
          -- AI 层级原文：名词短语｜培训和考核制度
          | NOUN
            -- AI 层级原文：名词短语·修饰｜培训和考核
            | NOUN .adjunction collect_selected staffMeasures
              | NOUN "培训" =>
                  model_word training : ObjectId := ⟨"cn.constitution.art27.training"⟩ =>
                    { explanation := "制度对工作人员的培训方面。", value := .term training }
              | CCONJ "和" []
              | NOUN "考核" .conj =>
                  model_word evaluation : ObjectId := ⟨"cn.constitution.art27.evaluation"⟩ =>
                    { explanation := "同一制度还涵盖考核方面。", value := .term evaluation }
            | NOUN "制度" =>
                model_word staffSystem : ObjectId := ⟨"cn.constitution.art27.personnelTrainingAndAssessmentSystem"⟩ =>
                  { explanation := "培训和考核共享制度中心词。", value := .term staffSystem }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不断提高工作质量和工作效率
      | VERB .conj
        | ADV "不断" =>
            model_word continual : ObjectId := ⟨"cn.constitution.art27.continual"⟩ =>
              { explanation := "持续提高同时限定工作质量和工作效率。", value := .term continual }
        | VERB "提高" =>
            model_word raisePerformance : ObjectId := ⟨"cn.constitution.art27.raisePerformance"⟩ =>
              { explanation := "同时支配质量和效率，不要求二者同一个指标。", value := .term raisePerformance }
        -- AI 层级原文：名词短语｜工作质量和工作效率
        | NOUN collect_selected performance
          -- AI 层级原文：名词短语｜工作质量
          | NOUN
            | NOUN "工作" =>
                model_word qualityWork : ObjectId := ⟨"cn.constitution.art27.workOutput"⟩ =>
                  { explanation := "工作质量的限定，不是任意质量。", value := .term qualityWork }
            | NOUN "质量" =>
                model_word quality : ObjectId := ⟨"cn.constitution.art27.quality"⟩ =>
                  { explanation := "提高工作质量，不以效率证据替代。", value := .term quality }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜工作效率
          | NOUN .conj
            | NOUN "工作" =>
                model_word efficiencyWork : ObjectId := ⟨"cn.constitution.art27.workOutput"⟩ =>
                  { explanation := "工作效率的限定，不是任意效率。", value := .term efficiencyWork }
            | NOUN "效率" =>
                model_word efficiency : ObjectId := ⟨"cn.constitution.art27.efficiency"⟩ =>
                  { explanation := "另外核工作效率。", value := .term efficiency }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对官僚主义
      | VERB .conj
        | VERB "反对" =>
            model_word opposition : NKind := .purpose =>
              { explanation := "反对官僚主义是机构运行的导向，不是对个人直接设定处罚。",
                value := .term opposition }
        | NOUN "官僚主义" =>
            model_word bureaucracy : ObjectId := ⟨"cn.constitution.art27.bureaucracy"⟩ =>
              { explanation := "反对官僚主义是导向，不直接产生处罚。", value := .term bureaucracy }
      , { description := "主体是国家机关；工作人员是培训考核的对象，不是本款统辖各项制度的主体。",
          formalization := fun node =>
            model_phrase root_field governance :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan) => inScope.and stateOrgan
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field responsibilities :
              (FactStatus → (ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
              (fun force classify =>
                let applies := if accountableAdministration.allOrgans == .universal then
                  accountableAdministration.governance.activeStatus (force, classify accountableAdministration.stateOrgan)
                  else .negated
                ([accountableAdministration.streamlining, accountableAdministration.responsibility] ++
                  accountableAdministration.staffMeasures ++ accountableAdministration.performance.map Prod.snd).map
                  (fun subject => (.duty, subject, applies)) ++
                [(accountableAdministration.opposition, accountableAdministration.bureaucracy, applies)]) =>
            model_phrase implementationEvidence :
              (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × ObjectId × FactStatus)) :=
              (fun scope institution classify performs qualifies =>
                let active := scope.and (classify institution accountableAdministration.organsState
                  accountableAdministration.stateOrgan)
                [(accountableAdministration.applyPrinciple, accountableAdministration.streamlining,
                    accountableAdministration.conciseOperation),
                 (accountableAdministration.applyResponsibility, accountableAdministration.responsibility,
                    accountableAdministration.responsibilityWork)].map (fun (act, object, facet) =>
                    (act, facet, active.and (performs institution act object facet))) ++
                accountableAdministration.staffMeasures.map (fun facet =>
                  let act := accountableAdministration.applyStaffSystem
                  (act, facet, active.and ((performs institution act accountableAdministration.staffSystem facet).and
                    (qualifies institution facet accountableAdministration.staffWork accountableAdministration.staff)))) ++
                accountableAdministration.performance.map fun (work, target) =>
                  let act := accountableAdministration.raisePerformance
                  (act, work, active.and ((performs institution act target work).and
                    (qualifies institution act target accountableAdministration.continual)))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切国家机关和国家工作人员必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务。
  | S serveAndAnswer source 27 "2"
    -- AI 层级原文：名词短语｜一切国家机关和国家工作人员
    | NOUN
      | DET "一切" =>
          model_word allServiceActors : ScopeQuantifier := .universal =>
            { explanation := "对国家机关和国家工作人员均适用，不是两类身份必须同时成立。"
              value := .term allServiceActors }
      -- AI 层级原文：名词短语｜国家机关和国家工作人员
      | NOUN
        -- AI 层级原文：名词短语｜国家机关
        | NOUN
          | NOUN "国家" =>
              model_word organState : ObjectId := complianceDuty.organState =>
                { explanation := "机关的国家归属与工作人员的任职关系分开。", value := .term organState }
          | NOUN "机关" =>
              model_word stateOrgan : ObjectId := complianceDuty.stateOrgans =>
                { explanation := "第一类职责主体。", value := .term stateOrgan }
          , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
        | CCONJ "和",
          { explanation := "机关与工作人员均受必须支配。", value := .term (serveAndAnswer.stateOrgan, serveAndAnswer.stateStaff) }
        -- AI 层级原文：名词短语｜国家工作人员
        | NOUN .conj
          | NOUN "国家" =>
              model_word staffState : ObjectId := widerEducation.staffState =>
                { explanation := "限定第二类人员。", value := .term staffState }
          | NOUN "工作" =>
              model_word staffWork : ObjectId := widerEducation.publicWork =>
                { explanation := "承接工作人员的工作身份。", value := .term staffWork }
          | NOUN "人员" =>
              model_word stateStaff : ObjectId := widerEducation.stateStaff =>
                { explanation := "复用第十九条国家工作人员。", value := .term stateStaff }
          , { formalization := fun node => use_term widerEducation.stateWorkerTerm => node }
      , { description := "列举机关和工作人员两类；对任一类别均适用，不要求同一个主体兼具二者。" }
    -- AI 层级原文：动词短语｜必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
    | VERB
      | AUX "必须" =>
          model_word obligatory : NKind := .duty =>
            { explanation := "统辖后续五组义务。", value := .term obligatory }
      -- AI 层级原文：动词短语｜依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
      | VERB
        -- AI 层级原文：动词短语｜依靠人民的支持
        | VERB
          | VERB "依靠" =>
              model_word relyOnPeople : ObjectId := ⟨"cn.constitution.art27.relyOnPeople"⟩ =>
                { explanation := "依靠人民支持是义务，不断言人民已做出具体支持。", value := .term relyOnPeople }
          -- AI 层级原文：名词短语｜人民的支持
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word supporters : ObjectId := popularSovereignty.holder =>
                      { explanation := "支持的来源。", value := .term supporters }
              | PART "的",
                { explanation := "支持来自人民。", value := .term serveAndAnswer.support }
            | NOUN "支持" =>
                model_word support : ObjectId := ⟨"cn.constitution.art27.publicSupport"⟩ =>
                  { explanation := "指依靠的人民支持，不能由其他主体的支持代替。", value := .term support }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜经常保持同人民的密切联系
        | VERB .conj
          | ADV "经常" =>
              model_word regularly : ObjectId := ⟨"cn.constitution.art27.regularContact"⟩ =>
                { explanation := "只限定保持联系，不自行确定次数。", value := .term regularly }
          | VERB "保持" =>
              model_word maintainContact : ObjectId := ⟨"cn.constitution.art27.maintainContact"⟩ =>
                { explanation := "经常保持密切联系，定性要求不自定频率。", value := .term maintainContact }
          -- AI 层级原文：名词短语｜同人民的密切联系
          | NOUN
            -- AI 层级原文：介词短语·修饰｜同人民的
            | ADP .adjunction
              | ADP "同",
                { explanation := "联系的另一方是人民。", value := .term serveAndAnswer.contact }
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word contactPeople : ObjectId := popularSovereignty.holder =>
                      { explanation := "联系的另一方。", value := .term contactPeople }
              | PART "的",
                { explanation := "同人民限定密切联系。", value := .term serveAndAnswer.contact }
            | ADJ "密切" =>
                model_word closeContact : ObjectId := ⟨"cn.constitution.art27.closeContact"⟩ =>
                  { explanation := "只限定联系，不替倾听和服务设附加条件。", value := .term closeContact }
            | NOUN "联系" =>
                model_word contact : ObjectId := ⟨"cn.constitution.art27.publicContact"⟩ =>
                  { explanation := "经常保持联系的关系对象。", value := .term contact }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜倾听人民的意见和建议
        | VERB .conj
          | VERB "倾听" =>
              model_word listen : ObjectId := ⟨"cn.constitution.art27.listen"⟩ =>
                { explanation := "同一行为有意见和建议两个对象。", value := .term listen }
          -- AI 层级原文：名词短语｜人民的意见和建议
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word speakers : ObjectId := popularSovereignty.holder =>
                      { explanation := "意见和建议的提出者。", value := .term speakers }
              | PART "的",
                { explanation := "意见和建议都来自人民。", value := .term serveAndAnswer.feedback }
            -- AI 层级原文：名词短语｜意见和建议
            | NOUN collect_selected feedback
              | NOUN "意见" =>
                  model_word opinions : ObjectId := ⟨"cn.constitution.art27.opinions"⟩ =>
                    { explanation := "倾听的对象之一。", value := .term opinions }
              | CCONJ "和" []
              | NOUN "建议" .conj =>
                  model_word suggestions : ObjectId := ⟨"cn.constitution.art27.suggestions"⟩ =>
                    { explanation := "倾听的另一对象，不从中推定采纳义务。", value := .term suggestions }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜接受人民的监督
        | VERB .conj
          | VERB "接受" =>
              model_word acceptOversight : ObjectId := ⟨"cn.constitution.art27.acceptOversight"⟩ =>
                { explanation := "接受人民监督，不在本款设每一种程序。", value := .term acceptOversight }
          -- AI 层级原文：名词短语｜人民的监督
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word supervisors : ObjectId := popularSovereignty.holder =>
                      { explanation := "监督的主体。", value := .term supervisors }
              | PART "的",
                { explanation := "监督来自人民。", value := .term serveAndAnswer.supervision }
            | NOUN "监督" =>
                model_word supervision : ObjectId := ⟨"cn.constitution.art27.publicSupervision"⟩ =>
                  { explanation := "接收人民监督的对象，不认定个案监督程序。", value := .term supervision }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜努力为人民服务
        | VERB .conj
          | ADV "努力" =>
              model_word effort : ObjectId := ⟨"cn.constitution.art27.effortToServe"⟩ =>
                { explanation := "只限定服务，不能据此判断结果已经实现。", value := .term effort }
          -- AI 层级原文：介词短语·修饰｜为人民
          | ADP .adjunction
            | ADP "为",
              { explanation := "为人民服务。", value := .term popularSovereignty.holder }
            | NOUN "人民" =>
                use_term popularSovereignty.peopleTerm =>
                  model_word beneficiaries : ObjectId := popularSovereignty.holder =>
                    { explanation := "服务对象。", value := .term beneficiaries }
          | VERB "服务" =>
              model_word servePeople : ObjectId := ⟨"cn.constitution.art27.servePeople"⟩ =>
                { explanation := "努力限定服务方式，不预断结果。", value := .term servePeople }
      , { description := "五项动作共享两类主体；「经常」限定联系，「努力」限定服务，不当成已完成的事实。",
          formalization := fun node =>
            model_phrase root_field service :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan, stateWorker) => inScope.and (stateOrgan.or stateWorker)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field responsibilities :
              (FactStatus → (ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
              (fun force classify =>
                let responsible := if serveAndAnswer.allServiceActors == .universal then
                  serveAndAnswer.service.activeStatus
                    (force, classify serveAndAnswer.stateOrgan, classify serveAndAnswer.stateStaff)
                  else .negated
                ([serveAndAnswer.relyOnPeople, serveAndAnswer.maintainContact] ++ serveAndAnswer.feedback ++
                  [serveAndAnswer.acceptOversight, serveAndAnswer.servePeople]).map fun action =>
                    (serveAndAnswer.obligatory, action, responsible)) =>
            model_phrase root_field localQualifications : (List (ObjectId × ObjectId)) :=
              [(serveAndAnswer.maintainContact, serveAndAnswer.regularly),
               (serveAndAnswer.servePeople, serveAndAnswer.effort)] =>
            model_phrase serviceEvidence :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun scope person isClass conduct manner =>
                let active := if serveAndAnswer.allServiceActors == .universal then
                  serveAndAnswer.service.activeStatus
                    (scope, isClass person serveAndAnswer.stateOrgan, isClass person serveAndAnswer.stateStaff)
                  else .negated
                let check := fun action endpoint people (qualified : FactStatus) =>
                  (action, endpoint, active.and ((conduct person action endpoint people).and qualified))
                [check serveAndAnswer.relyOnPeople serveAndAnswer.support serveAndAnswer.supporters .established,
                 check serveAndAnswer.maintainContact serveAndAnswer.contact serveAndAnswer.contactPeople
                   ((manner person serveAndAnswer.maintainContact serveAndAnswer.regularly).and
                     (manner person serveAndAnswer.maintainContact serveAndAnswer.closeContact))] ++
                serveAndAnswer.feedback.map (fun item => check serveAndAnswer.listen item serveAndAnswer.speakers .established) ++
                [check serveAndAnswer.acceptOversight serveAndAnswer.supervision serveAndAnswer.supervisors .established,
                 check serveAndAnswer.servePeople serveAndAnswer.beneficiaries serveAndAnswer.beneficiaries
                   (manner person serveAndAnswer.servePeople serveAndAnswer.effort)]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家工作人员就职时应当依照法律规定公开进行宪法宣誓。
  | S constitutionalOath source 27 "3" retained_from .amended2018
    -- AI 层级原文：名词短语｜国家工作人员
    | NOUN
      | NOUN "国家" =>
          model_word staffState : ObjectId := widerEducation.staffState =>
            { explanation := "限定国家工作人员身份，不直接指定某一职务。", value := .term staffState }
      | NOUN "工作" =>
          model_word staffWork : ObjectId := widerEducation.publicWork =>
            { explanation := "与国家工作人员的工作限定一致。", value := .term staffWork }
      | NOUN "人员" =>
          model_word stateWorker : ObjectId := widerEducation.stateStaff =>
            { explanation := "复用第十九条，不另起一组适用人员。", value := .term stateWorker }
      , { formalization := fun node => use_term widerEducation.stateWorkerTerm => node }
    -- AI 层级原文：动词短语｜就职时应当依照法律规定公开进行宪法宣誓
    | VERB
      -- AI 层级原文：名词短语·修饰｜就职时
      | NOUN .adjunction
        | VERB "就职" =>
            model_word takingOffice : ObjectId := ⟨"cn.constitution.art27.takingOffice"⟩ =>
              { explanation := "宪法义务的时点条件，不是全体在职者每一时刻都宣誓。", value := .term takingOffice }
        | NOUN "时" =>
            model_word officeMoment : ObjectId := ⟨"cn.constitution.art27.takingOfficeTime"⟩ =>
              { explanation := "约束的是就职时点，而不是任职期间任一时刻。", value := .term officeMoment }
        , { description := "明确时间条件是就职时，不把任何在职期间都当作发生了新的宣誓义务。" }
      | AUX "应当" =>
          model_word dutyKind : NKind := .duty =>
            { explanation := "公开宣誓是就职义务，不由此认定未宣誓的任职效力。", value := .term dutyKind }
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model_word procedureEvidence : (FactStatus × FactStatus → FactStatus) :=
              (fun (applicableStatutorySource, coveredAppointmentRoute) =>
                applicableStatutorySource.and coveredAppointmentRoute) =>
              { explanation := "按当时有效的程序依据和适用任命途径办理。"
                value := .term procedureEvidence }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model_word statute : ObjectId := ⟨"cn.constitution.art27.oathProcedureStatute"⟩ =>
                { explanation := "具体程序依据在适用的法律中查证，不以宪法条文代替程序细则。", value := .term statute }
          | NOUN "规定" =>
              model_word procedureSource : ObjectId := ⟨"cn.constitution.art27.procedureSource"⟩ =>
                { explanation := "依法适用的程序依据与任命途径分别核定。", value := .term procedureSource }
        , { description := "办理程序及适用的任命途径取决于当时有效的具体法源；此款不直接补齐程序。" }
      | ADV "公开" =>
          model_word publicly : ObjectId := ⟨"cn.constitution.art27.publicly"⟩ =>
            { explanation := "履行方式，不是义务发生的前提。", value := .term publicly }
      | VERB "进行" =>
          model_word perform : ObjectId := ⟨"cn.constitution.art27.performOath"⟩ =>
            { explanation := "与实际公开宣誓事实关联，不能用另一人的行为充数。", value := .term perform }
      -- AI 层级原文：名词短语｜宪法宣誓
      | NOUN export_term constitutionalOathTerm
        | NOUN "宪法" =>
            model_word constitution : ObjectId := ⟨"cn.constitution.art27.constitutionForOath"⟩ =>
              { explanation := "是宣誓所指的宪法，不等同于规范办事程序的依据。", value := .term constitution }
        | VERB "宣誓" =>
            model_word swearOath : ObjectId := ⟨"cn.constitution.art27.swearOath"⟩ =>
              { explanation := "依法公开完成的宣誓事实，另于义务判断。", value := .term swearOath }
      , { description := "公开是履行要求，不是义务成立的条件；未证公开不等同于宣誓或任职无效。",
          formalization := fun node =>
            model_phrase root_field oath :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (constitutionalInForce, stateWorker, takingOffice) =>
                  constitutionalInForce.and (stateWorker.and takingOffice)
                blocked := fun _ => .negated
                effect := constitutionalOath.dutyKind } =>
            model_phrase root_field assessment :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                FactStatus → (ObjectId → FactStatus) → FactStatus × FactStatus × FactStatus) :=
              (fun inForce who event route act =>
                let duty := constitutionalOath.oath.activeStatus
                  (inForce, who constitutionalOath.stateWorker, event constitutionalOath.takingOffice)
                let procedure := constitutionalOath.procedureEvidence
                  (act constitutionalOath.procedureSource, route)
                let publicOath := (act constitutionalOath.swearOath).and (act constitutionalOath.publicly)
                (duty, procedure, duty.and (procedure.and publicOath))) =>
            model_phrase assessOccurrence :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × FactStatus × FactStatus) :=
              (fun scope who selectedAppointment classify takingOffice legal sworn publication =>
                let duty := constitutionalOath.oath.activeStatus
                  (scope, classify who constitutionalOath.staffState constitutionalOath.staffWork constitutionalOath.stateWorker,
                   takingOffice who selectedAppointment constitutionalOath.takingOffice constitutionalOath.officeMoment)
                let procedure := legal who selectedAppointment constitutionalOath.statute constitutionalOath.procedureSource
                let performed := sworn who selectedAppointment constitutionalOath.perform constitutionalOath.swearOath
                  constitutionalOath.constitution
                let openToPeople := publication who selectedAppointment constitutionalOath.publicly
                (duty, procedure, duty.and (procedure.and (performed.and openToPeople)))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicService

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.PublicService

private def sentences := article27.reviewProjection.sentences
#guard sentences.length == 13
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition) == ["2018-03-11"]

#guard accountableAdministration.model.expected.governance.effect == .duty
#guard accountableAdministration.opposition == .purpose
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .established, .negated) == .established
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .negated, .established) == .established

private def appointment := constitutionalOath.model.expected
#guard appointment.oath.effect == .duty
#guard appointment.oath.activeStatus (.negated, .established, .established) == .negated
#guard appointment.oath.activeStatus (.established, .established, .established) == .established
#guard appointment.oath.activeStatus (.established, .established, .negated) == .negated

-- These are evidence-interface checks, not a registry for the separate oath decisions.
-- The 2015 decision took effect on 2016-01-01, the constitutional paragraph
-- on 2018-03-11, and the revised decision on 2018-03-12.
-- The revised procedure is unavailable under that decision on March 11;
-- this says nothing about duties under the original decision.
#guard constitutionalOath.procedureEvidence (.negated, .established) == .negated
#guard constitutionalOath.procedureEvidence (.undetermined, .established) == .undetermined
#guard constitutionalOath.procedureEvidence (.established, .undetermined) == .undetermined
#guard constitutionalOath.procedureEvidence (.established, .established) == .established

private def asCategory (key : ObjectId) (actual : ObjectId) : FactStatus :=
  if key == actual then .established else .negated

#guard (accountableAdministration.model.expected.responsibilities .established
  (asCategory widerEducation.stateStaff)).all (·.2.2 == .negated)
#guard (accountableAdministration.model.expected.responsibilities .established
  (asCategory complianceDuty.stateOrgans)).any
    (fun row => row == (.purpose, accountableAdministration.bureaucracy, .established))
#guard [complianceDuty.stateOrgans, widerEducation.stateStaff].all fun category =>
  let actual := serveAndAnswer.model.expected.responsibilities .established (asCategory category)
  actual.length == 6 && actual.all (fun result => result.1 == .duty && result.2.2 == .established)

private def oathEvidence (inForce office law publicProof : FactStatus) :=
  appointment.assessment inForce (asCategory widerEducation.stateStaff)
    (fun key => if key == constitutionalOath.takingOffice then office else .negated)
    .established
    (fun key => if key == constitutionalOath.procedureSource then law
      else if key == constitutionalOath.swearOath then .established
      else if key == constitutionalOath.publicly then publicProof else .negated)

#guard oathEvidence .established .established .established .undetermined ==
  (.established, .established, .undetermined)
#guard oathEvidence .established .established .undetermined .established ==
  (.established, .undetermined, .undetermined)
#guard oathEvidence .established .negated .established .established ==
  (.negated, .established, .negated)
#guard oathEvidence .negated .established .established .established ==
  (.negated, .established, .negated)
#guard oathEvidence .established .established .established .established ==
  (.established, .established, .established)
#guard constitutionalOath.termEntries.any (fun t => t.declaresTerm && t.spelling == "宪法宣誓" &&
  t.source.provision.edition == "2018-03-11")

#guard serveAndAnswer.model.expected.localQualifications ==
  [(serveAndAnswer.maintainContact, serveAndAnswer.regularly),
   (serveAndAnswer.servePeople, serveAndAnswer.effort)]

private def inspectedOrgan : ObjectId := ⟨"case.organ"⟩
#guard (accountableAdministration.implementationEvidence .established inspectedOrgan
  (fun id state category =>
    if id == inspectedOrgan && state == accountableAdministration.organsState &&
      category == accountableAdministration.stateOrgan then .established else .negated)
  (fun _ action key element =>
    if action == accountableAdministration.applyStaffSystem && key == accountableAdministration.staffSystem &&
      element == accountableAdministration.evaluation then .undetermined else .established)
  (fun _ _ _ _ => .established)).filter (·.2.2 == .undetermined)
  == [(accountableAdministration.applyStaffSystem, accountableAdministration.evaluation, .undetermined)]
#guard (serveAndAnswer.serviceEvidence .established inspectedOrgan
  (fun id kind => if id == inspectedOrgan && kind == serveAndAnswer.stateOrgan then .established else .negated)
  (fun _ _ _ _ => .established)
  (fun _ action qual =>
    if action == serveAndAnswer.maintainContact && qual == serveAndAnswer.closeContact then .undetermined
    else .established)).filter (·.2.2 == .undetermined)
  == [(serveAndAnswer.maintainContact, serveAndAnswer.contact, .undetermined)]

private def official : ObjectId := ⟨"case.public-official"⟩
private def thisAppointment : ObjectId := ⟨"case.exact-thisAppointment"⟩
private def otherAppointment : ObjectId := ⟨"case.unrelated-thisAppointment"⟩

private def verifiedOath (forAppointment : ObjectId) (publicEvidence : FactStatus) :=
  constitutionalOath.assessOccurrence .established official thisAppointment
    (fun who whereId job cls => if who == official && whereId == constitutionalOath.staffState &&
      job == constitutionalOath.staffWork && cls == constitutionalOath.stateWorker then .established else .negated)
    (fun who key act time => if who == official && key == thisAppointment && act == constitutionalOath.takingOffice &&
      time == constitutionalOath.officeMoment then .established else .negated)
    (fun _ _ law rule => if law == constitutionalOath.statute && rule == constitutionalOath.procedureSource
      then .established else .negated)
    (fun who key performance oath document => if who == official && key == forAppointment &&
      performance == constitutionalOath.perform && oath == constitutionalOath.swearOath &&
      document == constitutionalOath.constitution then .established else .negated)
    (fun who key method => if who == official && key == forAppointment && method == constitutionalOath.publicly
      then publicEvidence else .negated)

#guard verifiedOath thisAppointment .established == (.established, .established, .established)
#guard verifiedOath thisAppointment .undetermined == (.established, .established, .undetermined)
#guard verifiedOath otherAppointment .established == (.established, .established, .negated)

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun node =>
    node.children.map fun child => String.join (Tree.tokens child)
  match row.source.provision.paragraph with
  | "1" => groups.contains ["工作人员的", "培训和考核制度"] &&
      groups.contains ["不断", "提高", "工作质量和工作效率"]
  | "2" => groups.contains ["一切", "国家机关和国家工作人员"] &&
      groups.contains ["人民的", "意见和建议"] &&
      groups.contains ["经常", "保持", "同人民的密切联系"] &&
      groups.contains ["努力", "为人民", "服务"]
  | "3" => groups.contains ["就职时", "应当", "依照法律规定", "公开", "进行", "宪法宣誓"]
  | _ => false

open accountableAdministration in
#guard
  let run := fun actor => implementationEvidence .established actor
    (fun id _ kind => if id == inspectedOrgan && kind == stateOrgan then .established else .negated)
    (fun _ _ _ _ => .established)
    (fun who act target key =>
      if who != inspectedOrgan then .negated
      else if act == raisePerformance && key == continual then
        if target == efficiency then .undetermined else .established
      else if target == staffWork && key == staff && act == training then .established else .negated)
  (run official).all (·.2.2 == .negated) &&
    (run inspectedOrgan).map (·.2.2) ==
      [.established, .established, .established, .negated, .established, .undetermined]

open serveAndAnswer in
#guard
  let run := fun actor => serviceEvidence .established actor
    (fun who kind => asCategory (if who == official then stateStaff else stateOrgan) kind)
    (fun who act target people =>
      if who != official || people != CnLaw.Semantics.Constitution.GeneralPrinciple.popularSovereignty.holder then .negated
      else if act == listen && target == suggestions then .undetermined
      else if act == servePeople && target != people then .negated else .established)
    (fun who act key =>
      if who == official && act == servePeople && key == effort then .undetermined else .established)
  (run inspectedOrgan).all (·.2.2 == .negated) &&
    (run official).map (·.2.2) ==
      [.established, .established, .established, .undetermined, .established, .undetermined]

#guard sentences.any fun row =>
  row.source.provision.paragraph == "3" &&
  !article27.sourceInForceAt TemporalValidity.dateClock 20180310 row.source &&
  article27.sourceInForceAt TemporalValidity.dateClock 20180311 row.source

open constitutionalOath in
#guard
  let test := fun actor office route => assessOccurrence .established actor thisAppointment
    (fun who _ _ cls => if who == official && cls == widerEducation.stateStaff then .established else .negated)
    (fun _ _ _ _ => office) (fun who key _ _ => if who == official && key == thisAppointment then route else .negated)
    (fun _ _ _ _ _ => .established) (fun _ _ _ => .established)
  (test inspectedOrgan .established .established).1 == .negated &&
    (test official .undetermined .established).1 == .undetermined &&
    test official .established .undetermined == (.established, .undetermined, .undetermined)
CNLAW-END-TESTS -/
