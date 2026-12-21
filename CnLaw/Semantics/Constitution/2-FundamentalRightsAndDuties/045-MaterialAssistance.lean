import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»

/-!
# 宪法第二章：物质帮助、优抚和残疾公民的安排

首句三种情形择一，不设本条之外的年龄、病种或给付数额。相关事业的
发展是国家的另一项职责，不是首句另加的资格条件。第二款三类对象
各自对应一种措施，第三款的「其他」保留列举之外的对象。
法条原字照录；说明采用中性表述。
-/
namespace CnLaw.Semantics.Constitution.MaterialAssistance

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.HealthAndSports
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution.RetirementAndSupport

formalized_article article45
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民在年老、疾病或者丧失劳动能力的情况下，有从国家和社会获得物质帮助的权利。
  | S materialAssistance source 45 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "按我国公民身份取证。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term citizen }
    -- AI 层级原文：介词短语·修饰｜在年老、疾病或者丧失劳动能力的情况下
    | ADP .adjunction .advmod
      | ADP "在",
        { explanation := "引出资格条件。", value := .term materialAssistance.conditions }
      -- AI 层级原文：名词短语｜年老、疾病或者丧失劳动能力的情况
      | NOUN
        -- AI 层级原文：名词短语·修饰｜年老、疾病或者丧失劳动能力的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜年老、疾病或者丧失劳动能力
          | NOUN
            | ADJ "年老" =>
                model_word oldAge : ObjectId := ⟨"cn.constitution.art45.oldAge"⟩ =>
                  { explanation := "年龄属于本条保护的情形；确切适用标准另核。", value := .term oldAge }
            | PUNCT "、"
            | NOUN "疾病" .conj =>
                model_word illness : ObjectId := ⟨"cn.constitution.art45.illness"⟩ =>
                  { explanation := "疾病是一项独立情形，不要求同时年老。", value := .term illness }
            | CCONJ "或者" =>
                model_word either : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                  { explanation := "三项择一，不要求共同成立。", value := .term either }
            -- AI 层级原文：动词短语｜丧失劳动能力
            | VERB .conj
              | VERB "丧失" =>
                  model_word lost : ObjectId := ⟨"cn.constitution.art45.lost"⟩ =>
                    { explanation := "本项核劳动能力丧失，而非仅处于失业。", value := .term lost }
              -- AI 层级原文：名词短语｜劳动能力
              | NOUN
                | NOUN "劳动" =>
                    use_term laborRights.laborTerm =>
                      model_word labor : ObjectId := laborRights.labor =>
                        { explanation := "沿用第四十二条劳动概念。", value := .term labor }
                | NOUN "能力" =>
                    model_word ability : ObjectId := capableLabor.capacity =>
                      { explanation := "沿用第四十二条劳动能力。", value := .term ability }
          | PART "的",
            { explanation := "三种情形择一。", value := .term materialAssistance.conditions }
        | NOUN "情况" =>
            model_word conditions : ObjectId := ⟨"cn.constitution.art45.conditions"⟩ =>
              { explanation := "三类状态构成首项给付权的适用条件。", value := .term conditions }
      | ADP "下",
        { explanation := "条件范围止于此。", value := .term materialAssistance.conditions }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有从国家和社会获得物质帮助的权利
    | VERB
      | VERB "有" =>
          model_word entitlement : NKind := .right =>
            { explanation := "确认获得物质帮助的权利，不等于已获给付。", value := .term entitlement }
      -- AI 层级原文：名词短语｜从国家和社会获得物质帮助的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜从国家和社会获得物质帮助的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜从国家和社会获得物质帮助
          | VERB
            -- AI 层级原文：介词短语·修饰｜从国家和社会
            | ADP .adjunction .advmod
              | ADP "从",
                { explanation := "引出物质帮助来源。", value := .term materialAssistance.receive }
              -- AI 层级原文：名词短语｜国家和社会
              | NOUN
                | NOUN "国家" =>
                    model_word providerState : ObjectId := stateNature.subject.id =>
                      { explanation := "国家作为所列责任或保障来源之一。", value := .term providerState }
                | CCONJ "和",
                  { explanation := "国家和社会都是帮助来源。", value := .term materialAssistance.receive }
                | NOUN "社会" .conj =>
                    model_word providerSociety : ObjectId := protectRetiredLife.society =>
                      { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。", value := .term providerSociety }
            | VERB "获得" =>
                model_word receive : ObjectId := ⟨"cn.constitution.art45.receive"⟩ =>
                  { explanation := "记载可以从所列来源获得帮助。", value := .term receive }
            -- AI 层级原文：名词短语｜物质帮助
            | NOUN export_term materialAssistanceTerm
              | NOUN "物质" =>
                  model_word material : ObjectId := ⟨"cn.constitution.art45.material"⟩ =>
                    { explanation := "限定帮助的内容。", value := .term material }
              | NOUN "帮助" =>
                  model_word assistance : ObjectId := ⟨"cn.constitution.art45.assistance"⟩ =>
                    { explanation := "物质帮助是权利客体，本条未列具体金额和方式。", value := .term assistance }
          | PART "的",
            { explanation := "获得物质帮助是权利内容。", value := .term materialAssistance.legalRight }
        | NOUN "权利" =>
            model_word legalRight : ObjectId := ⟨"cn.constitution.art45.legalRight"⟩ =>
              { explanation := "以法定情形和公民身份为前提。", value := .term legalRight }
      , { formalization := fun node =>
          model_phrase root_field rightToAssistance : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId × ObjectId × ObjectId) FactStatus) :=
            { applies := fun (scope, facts) =>
                let qualifying := materialAssistance.either (facts materialAssistance.oldAge)
                  (materialAssistance.either (facts materialAssistance.illness) (facts materialAssistance.lost))
                scope.and ((facts materialAssistance.citizen).and qualifying)
              blocked := fun _ => .negated
              effect := (materialAssistance.entitlement, materialAssistance.assistance,
                materialAssistance.providerState, materialAssistance.providerSociety) } =>
          model_phrase assistanceAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (citizenship : ObjectId → ObjectId → ObjectId → FactStatus)
                (condition : ObjectId → ObjectId → ObjectId → FactStatus)
                (loss : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (received : ObjectId → ObjectId → Sum ObjectId ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let applicable := rightToAssistance.activeStatus (scope, fun k =>
                if k == citizen then citizenship person country k
                else if k == lost then loss event person k labor ability
                else condition event person k)
              let (_, aid, government, society) := rightToAssistance.effect
              let actual := fun provider => received event person provider receive material aid
              (applicable, actual (.inl government), actual (.inr society))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家发展为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业。
  | S developAssistanceSystems source 45 "1"
    | NOUN "国家" =>
        model_word government : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜发展为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业
    | VERB
      | VERB "发展" =>
          model_word development : NKind := .duty =>
            { explanation := "国家发展三项保障事业，区别给付权的取得条件。", value := .term development }
      -- AI 层级原文：名词短语｜为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业
      | NOUN
        -- AI 层级原文：动词短语·修饰｜为公民享受这些权利所需要的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜为公民享受这些权利
          | ADP .adjunction
            | ADP "为",
              { explanation := "三项事业的共同目的。", value := .term developAssistanceSystems.enjoy }
            -- AI 层级原文：句子｜公民享受这些权利
            | S
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model_word root_field recipient : ObjectId := protectListedOwnership.citizen =>
                      { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term recipient }
              -- AI 层级原文：动词短语｜享受这些权利
              | VERB
                | VERB "享受" =>
                    model_word enjoy : ObjectId := ⟨"cn.constitution.art45.enjoy"⟩ =>
                      { explanation := "以公民能够享受权利为目标。", value := .term enjoy }
                -- AI 层级原文：名词短语｜这些权利
                | NOUN
                  | DET "这些",
                    { explanation := "回指前句权利。", value := .term developAssistanceSystems.supportedRight }
                  | NOUN "权利" =>
                      model_word supportedRight : ObjectId := materialAssistance.assistance =>
                        { explanation := "承接首句物质帮助的权利。", value := .term supportedRight }
          | PART "所",
            { explanation := "连接需要与事业。", value := .term developAssistanceSystems.needed }
          | VERB "需要" =>
              model_word needed : ObjectId := ⟨"cn.constitution.art45.needed"⟩ =>
                { explanation := "三项事业共同服务于实现该项权利。", value := .term needed }
          | PART "的",
            { explanation := "修饰全部三项事业。", value := .term developAssistanceSystems.needed }
        -- AI 层级原文：名词短语｜社会保险、社会救济和医疗卫生事业
        | NOUN collect_selected systems
          | NOUN "社会保险" export_term socialInsuranceTerm =>
              model_word insurance : ObjectId := ⟨"cn.constitution.art45.insurance"⟩ =>
                { explanation := "社会保险是一项独立事业，不能与社会救济相互替代。", value := .term insurance }
          | PUNCT "、"
          | NOUN "社会救济" .conj export_term socialReliefTerm =>
              model_word relief : ObjectId := ⟨"cn.constitution.art45.relief"⟩ =>
                { explanation := "社会救济是另一项事业，不被社会保险吸收。", value := .term relief }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "并列第三项事业。", value := .term developAssistanceSystems.development }
          -- AI 层级原文：名词短语｜医疗卫生事业
          | NOUN .conj
            -- AI 层级原文：名词短语｜医疗卫生
            | NOUN
              | NOUN "医疗",
                { explanation := "沿用第二十一条医疗方面。", value := .term promotePublicHealth.serviceCare }
              | NOUN "卫生",
                { explanation := "沿用第二十一条卫生方面。", value := .term promotePublicHealth.serviceHygiene }
            | NOUN "事业" =>
                model_word medical : ObjectId := promotePublicHealth.healthServices =>
                  { explanation := "医疗卫生事业整体承接第二十一条。", value := .term medical }
            , { formalization := fun node => use_term promotePublicHealth.healthServicesTerm => node }
      , { formalization := fun node =>
          model_phrase root_field developmentRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor) => scope.and (actor developAssistanceSystems.government)
              blocked := fun _ => .negated
              effect := (developAssistanceSystems.development, developAssistanceSystems.supportedRight,
                developAssistanceSystems.systems) } =>
          model_phrase systemsAt :=
            (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (developed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := developmentRule.activeStatus (scope, actor)
              let (_, aid, targets) := developmentRule.effect
              targets.map fun system =>
                (system, due, developed event government system needed recipient enjoy aid)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家和社会保障残废军人的生活，抚恤烈士家属，优待军人家属。
  | S servicesForMilitaryFamilies source 45 "2"
    -- AI 层级原文：名词短语｜国家和社会
    | NOUN
      | NOUN "国家" =>
          model_word supporterState : ObjectId := stateNature.subject.id =>
            { explanation := "国家作为所列责任或保障来源之一。", value := .term supporterState }
      | CCONJ "和",
        { explanation := "两方共同对应三项职责。", value := .term servicesForMilitaryFamilies.serviceProviders }
      | NOUN "社会" .conj =>
          model_word supporterSociety : ObjectId := protectRetiredLife.society =>
            { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。", value := .term supporterSociety }
    -- AI 层级原文：动词短语｜保障残废军人的生活，抚恤烈士家属，优待军人家属
    | VERB
      -- AI 层级原文：动词短语｜保障残废军人的生活
      | VERB
        | VERB "保障" =>
            model_word support : ObjectId := ⟨"cn.constitution.art45.support"⟩ =>
              { explanation := "保障相应群体生活。", value := .term support }
        -- AI 层级原文：名词短语｜残废军人的生活
        | NOUN
          -- AI 层级原文：名词短语·修饰｜残废军人的
          | NOUN .adjunction
            | NOUN "残废军人" =>
                model_word disabledServiceMember : ObjectId := ⟨"cn.constitution.art45.disabledServiceMember"⟩ =>
                  { explanation := "法条原文。此处指相关有残疾的军人，不由本条认定具体资格。", value := .term disabledServiceMember }
            | PART "的",
              { explanation := "保障对象是该类人员的生活。", value := .term servicesForMilitaryFamilies.livelihood }
          | NOUN "生活" =>
              model_word livelihood : ObjectId := ⟨"cn.constitution.art45.livelihood"⟩ =>
                { explanation := "生活是保障的对象，不在本句给出定额。", value := .term livelihood }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜抚恤烈士家属
      | VERB .conj
        | VERB "抚恤" =>
            model_word bereavementSupport : ObjectId := ⟨"cn.constitution.art45.bereavementSupport"⟩ =>
              { explanation := "抚恤这一措施单独指向烈士家属。", value := .term bereavementSupport }
        | NOUN "烈士家属" =>
            model_word martyrFamily : ObjectId := ⟨"cn.constitution.art45.martyrFamily"⟩ =>
              { explanation := "资格须依法核定，不以军人家属身份直接替代。", value := .term martyrFamily }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜优待军人家属
      | VERB .conj
        | VERB "优待" =>
            model_word preferentialCare : ObjectId := ⟨"cn.constitution.art45.preferentialCare"⟩ =>
              { explanation := "本项是对军人家属的优待。", value := .term preferentialCare }
        | NOUN "军人家属" =>
            model_word serviceFamily : ObjectId := ⟨"cn.constitution.art45.serviceFamily"⟩ =>
              { explanation := "与前一项的烈士家属区分，不假定互斥。", value := .term serviceFamily }
        , { formalization := fun node =>
            model_phrase root_field serviceProviders : (NKind × ObjectId × ObjectId) :=
              (.duty, servicesForMilitaryFamilies.supporterState, servicesForMilitaryFamilies.supporterSociety) =>
            model_phrase root_field services : List (ObjectId × ObjectId × Option ObjectId) :=
              [(servicesForMilitaryFamilies.support, servicesForMilitaryFamilies.disabledServiceMember,
                  some servicesForMilitaryFamilies.livelihood),
               (servicesForMilitaryFamilies.bereavementSupport, servicesForMilitaryFamilies.martyrFamily, none),
               (servicesForMilitaryFamilies.preferentialCare, servicesForMilitaryFamilies.serviceFamily, none)] =>
            model_phrase root_field applicableServices : (FactStatus → (ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun scope eligible =>
                services.map fun (act, group, _) => (act, scope.and (eligible group))) =>
            model_phrase servicesAt :=
              (fun (event person : ObjectId) (scope : FactStatus)
                  (eligible : ObjectId → ObjectId → ObjectId → FactStatus)
                  (performed : ObjectId → ObjectId → Sum ObjectId ObjectId → ObjectId → ObjectId → Option ObjectId → FactStatus) =>
                let (_, government, society) := serviceProviders
                services.map fun (act, group, target) =>
                  let actual := fun provider => performed event person provider act group target
                  (act, scope.and (eligible event person group), actual (.inl government), actual (.inr society))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家和社会帮助安排盲、聋、哑和其他有残疾的公民的劳动、生活和教育。
  | S disabilitySupport source 45 "3"
    -- AI 层级原文：名词短语｜国家和社会
    | NOUN
      | NOUN "国家" =>
          model_word supporterState : ObjectId := stateNature.subject.id =>
            { explanation := "国家作为所列责任或保障来源之一。", value := .term supporterState }
      | CCONJ "和",
        { explanation := "两方均承担帮助职责。", value := .term disabilitySupport.assistance }
      | NOUN "社会" .conj =>
          model_word supporterSociety : ObjectId := protectRetiredLife.society =>
            { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。", value := .term supporterSociety }
    -- AI 层级原文：动词短语｜帮助安排盲、聋、哑和其他有残疾的公民的劳动、生活和教育
    | VERB
      | VERB "帮助" =>
          model_word assistance : NKind := .duty =>
            { explanation := "提供安排上的帮助，不替当事人决定职业、学习或居住。", value := .term assistance }
      | VERB "安排" =>
          model_word arrange : ObjectId := ⟨"cn.constitution.art45.arrange"⟩ =>
            { explanation := "三项帮助分别作用于劳动、生活与教育。", value := .term arrange }
      -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾的公民的劳动、生活和教育
      | NOUN
        -- AI 层级原文：名词短语·修饰｜盲、聋、哑和其他有残疾的公民的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾的公民
          | NOUN
            -- AI 层级原文：名词短语·修饰｜盲、聋、哑和其他有残疾的
            | NOUN .adjunction
              | NOUN "盲" =>
                  model_word visualDisability : ObjectId := ⟨"cn.constitution.art45.visualDisability"⟩ =>
                    { explanation := "法条原字；表示视觉方面的残疾。", value := .term visualDisability }
              | PUNCT "、"
              | NOUN "聋" .conj =>
                  model_word hearingDisability : ObjectId := ⟨"cn.constitution.art45.hearingDisability"⟩ =>
                    { explanation := "法条原字；表示听觉方面的残疾。", value := .term hearingDisability }
              | PUNCT "、"
              | NOUN "哑" .conj =>
                  model_word speechDisability : ObjectId := ⟨"cn.constitution.art45.speechDisability"⟩ =>
                    { explanation := "法条原字；表示言语方面的残疾。", value := .term speechDisability }
              | CCONJ "和",
                { explanation := "并列列举与其他残疾。", value := .term disabilitySupport.beneficiary }
              -- AI 层级原文：动词短语｜其他有残疾
              | VERB .conj
                | DET "其他",
                  { explanation := "仅指列举之外的残疾。", value := .term disabilitySupport.otherDisability }
                | VERB "有" =>
                    model_word has : ObjectId := ⟨"cn.constitution.art45.has"⟩ =>
                      { explanation := "核同一公民的残疾证据。", value := .term has }
                | NOUN "残疾" =>
                    model_word otherDisability : ObjectId := ⟨"cn.constitution.art45.otherDisability"⟩ =>
                      { explanation := "其他残疾独立纳入，不取决于是否属于列举三类。", value := .term otherDisability }
              | PART "的",
                { explanation := "修饰公民。", value := .term disabilitySupport.beneficiary }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word beneficiary : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term beneficiary }
          | PART "的",
            { explanation := "以下三项共用受助对象。", value := .term disabilitySupport.arrange }
        -- AI 层级原文：名词短语｜劳动、生活和教育
        | NOUN collect_selected areas
          | NOUN "劳动" =>
              use_term laborRights.laborTerm =>
                model_word labor : ObjectId := laborRights.labor =>
                  { explanation := "帮助安排劳动，复用第四十二条。", value := .term labor }
          | PUNCT "、"
          | NOUN "生活" .conj =>
              model_word life : ObjectId := ⟨"cn.constitution.art45.life"⟩ =>
                { explanation := "帮助安排生活是另一项。", value := .term life }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "教育与劳动、生活并列。", value := .term disabilitySupport.arrange }
          | NOUN "教育" .conj =>
              model_word education : ObjectId := ⟨"cn.constitution.art45.education"⟩ =>
                { explanation := "帮助安排教育与劳动和生活并列。", value := .term education }
      , { formalization := fun node =>
          model_phrase root_field arrangementRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, evidence) =>
                let disability := (evidence disabilitySupport.visualDisability).or
                  ((evidence disabilitySupport.hearingDisability).or ((evidence disabilitySupport.speechDisability).or
                    (evidence disabilitySupport.otherDisability)))
                scope.and ((evidence disabilitySupport.beneficiary).and disability)
              blocked := fun _ => .negated
              effect := (disabilitySupport.assistance, disabilitySupport.supporterState, disabilitySupport.supporterSociety,
                disabilitySupport.areas) } =>
          model_phrase arrangementsAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (citizenship : ObjectId → ObjectId → FactStatus)
                (disability : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (helped : ObjectId → ObjectId → Sum ObjectId ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := arrangementRule.activeStatus (scope, fun k =>
                if k == beneficiary then citizenship person k else disability event person has k)
              let (_, government, society, targets) := arrangementRule.effect
              targets.map fun target =>
                let actual := fun provider => helped event person provider arrange target
                (target, due, actual (.inl government), actual (.inr society))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MaterialAssistance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«045-MaterialAssistance»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MaterialAssistance

private def sentences := article45.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_105.rules ++
  CnLawNational.N.Constitution.S001.i_106.rules ++ CnLawNational.N.Constitution.S001.i_107.rules
private def right := materialAssistance.model.expected.rightToAssistance
private def systems := developAssistanceSystems.model.expected.developmentRule
private def arrangements := disabilitySupport.model.expected.arrangementRule

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == [right.effect.1, systems.effect.1, (servicesForMilitaryFamilies.model.expected.serviceProviders).1,
  arrangements.effect.1]
#guard right.effect.2.1 == systems.effect.2.1
#guard systems.effect.2.2.eraseDups.length == 3
#guard materialAssistance.oldAge.key == "cn.constitution.art45.oldAge"
#guard servicesForMilitaryFamilies.martyrFamily.key == "cn.constitution.art45.martyrFamily"

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
private def claim (condition : ObjectId) (eligibility citizen : FactStatus) : FactStatus :=
  right.activeStatus (.established, fun k =>
    if k == materialAssistance.citizen then citizen else one condition eligibility k)

#guard [materialAssistance.oldAge, materialAssistance.illness, materialAssistance.lost].all (fun reason =>
  claim reason .established .established == .established &&
  claim reason .negated .established == .negated &&
  claim reason .undetermined .established == .undetermined &&
  claim reason .established .undetermined == .undetermined)
#guard claim materialAssistance.ability .established .established == .negated
#guard systems.activeStatus (.established, fun _ => .established) == .established
#guard systems.activeStatus (.established, fun _ => .undetermined) == .undetermined

private def supports := servicesForMilitaryFamilies.model.expected.applicableServices
#guard (supports .established (one servicesForMilitaryFamilies.disabledServiceMember)).map Prod.snd ==
  [.established, .negated, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.martyrFamily)).map Prod.snd ==
  [.negated, .established, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.serviceFamily .undetermined)).map Prod.snd ==
  [.negated, .negated, .undetermined]

#guard arrangements.effect.2.2.2.eraseDups.length == 3
#guard [disabilitySupport.visualDisability, disabilitySupport.hearingDisability,
    disabilitySupport.speechDisability, disabilitySupport.otherDisability].all (fun reason =>
  arrangements.activeStatus (.established, fun k =>
    if k == disabilitySupport.beneficiary then .established else one reason .established k) == .established)
#guard arrangements.activeStatus (.established, fun k =>
  if k == disabilitySupport.beneficiary then .established else .undetermined) == .undetermined
#guard arrangements.activeStatus (.established, one disabilitySupport.beneficiary) == .negated

#guard materialAssistance.termEntries.any (fun r => r.spelling == "物质帮助" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.any (fun r => r.spelling == "社会保险" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.any (fun r => r.spelling == "社会救济" && r.declaresTerm)
#print axioms materialAssistance.rightToAssistance

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6
private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "中华人民共和国公民")).all fun row =>
  row.tree.constituentSpans.any fun condition =>
    spanText row condition.span == "在年老、疾病或者丧失劳动能力的情况下" &&
    row.tree.constituentSpans.any (fun entitlement =>
      spanText row entitlement.span == "有从国家和社会获得物质帮助的权利" &&
        entitlement.parent == condition.parent)

open CnLaw.Semantics.Constitution
open LaborAndEmployment RetirementAndSupport HealthAndSports
#guard sentences.all fun row =>
  let p := row.source.provision
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  match p.paragraph with
  | "1" => if row.source.quotation.startsWith "国家发展" then
      groups.contains ["为公民享受这些权利所需要的", "社会保险、社会救济和医疗卫生事业"] &&
      groups.contains ["医疗卫生", "事业"]
    else groups.contains ["年老", "、", "疾病", "或者", "丧失劳动能力"] &&
      groups.contains ["从国家和社会", "获得", "物质帮助"] &&
      groups.contains ["从国家和社会获得物质帮助的", "权利"]
  | "2" => groups.contains ["保障残废军人的生活", "，", "抚恤烈士家属", "，", "优待军人家属"]
  | "3" => groups.contains ["盲、聋、哑和其他有残疾的公民的", "劳动、生活和教育"] &&
      groups.contains ["其他", "有", "残疾"]
  | _ => false
#guard developAssistanceSystems.termEntries.any fun t =>
  !t.declaresTerm && t.term == promotePublicHealth.healthServicesTerm && t.spelling == "医疗卫生事业"
#guard [materialAssistance.termEntries, disabilitySupport.termEntries].all fun terms =>
  terms.any fun t => !t.declaresTerm && t.term == laborRights.laborTerm && t.spelling == "劳动"

private def case45 : ObjectId := ⟨"case"⟩
private def citizen45 : ObjectId := ⟨"person"⟩
private def facts45 : List FactStatus := [.established, .negated, .undetermined]
private def from45 (provider : Sum OrgId ObjectId) : FactStatus :=
  match provider with
  | .inl g => if g == GeneralPrinciple.stateNature.subject.id then .established else .undetermined
  | .inr s => if s == protectRetiredLife.society then .negated else .undetermined

open materialAssistance (citizen oldAge illness lost)
private def query45 (e who : ObjectId) (age sick unable : FactStatus) :=
  materialAssistance.assistanceAt e who .established
    (fun p country k => if p == citizen45 && k == citizen && from45 (.inl country) == .established
      then .established else .undetermined)
    (fun event p k => if event != case45 || p != citizen45 then .undetermined
      else if k == ⟨"cn.constitution.art45.oldAge"⟩ then age
      else if k == ⟨"cn.constitution.art45.illness"⟩ then sick else .undetermined)
    (fun event p k labor capacity => if event == case45 && p == citizen45 &&
      k == ⟨"cn.constitution.art45.lost"⟩ && labor == laborRights.labor && capacity == capableLabor.capacity
      then unable else .undetermined)
    (fun event p provider act kind aid => if event == case45 && p == citizen45 &&
      act == materialAssistance.receive && kind == materialAssistance.material && aid == materialAssistance.assistance
      then from45 provider else .undetermined)
#guard facts45.all fun a => facts45.all fun b => facts45.all fun c =>
  query45 case45 citizen45 a b c == (a.or (b.or c), .established, .negated)
#guard [(case45,case45),(citizen45,citizen45)].all fun (e,p) =>
  query45 e p .established .established .established == (.undetermined,.undetermined,.undetermined)

open developAssistanceSystems (insurance relief)
#guard systems.effect.2.2 == [insurance, relief, promotePublicHealth.healthServices]
#guard developAssistanceSystems.systemsAt case45 .established (fun g => from45 (.inl g))
  (fun e g system need who act aid =>
    if e != case45 || from45 (.inl g) != .established || need != developAssistanceSystems.needed ||
      who != citizen || act != developAssistanceSystems.enjoy || aid != materialAssistance.assistance then .undetermined
    else if system == insurance then .established else if system == relief then .negated else .undetermined) ==
  [(insurance,.established,.established),(relief,.established,.negated),
    (promotePublicHealth.healthServices,.established,.undetermined)]

open servicesForMilitaryFamilies (support disabledServiceMember livelihood bereavementSupport martyrFamily
  preferentialCare serviceFamily)
#guard servicesForMilitaryFamilies.services ==
  [(support,disabledServiceMember,some livelihood),(bereavementSupport,martyrFamily,none),
   (preferentialCare,serviceFamily,none)]
#guard [disabledServiceMember, martyrFamily, serviceFamily].eraseDups.length == 3 &&
  [support, bereavementSupport, preferentialCare].eraseDups.length == 3
#guard servicesForMilitaryFamilies.servicesAt case45 citizen45 .established
  (fun e p group => if e == case45 && p == citizen45 then one martyrFamily .established group else .undetermined)
  (fun e p provider act group target => if e == case45 && p == citizen45 &&
    act == bereavementSupport && group == martyrFamily && target.isNone then from45 provider else .undetermined) ==
  [(support,.negated,.undetermined,.undetermined),(bereavementSupport,.established,.established,.negated),
    (preferentialCare,.negated,.undetermined,.undetermined)]

open disabilitySupport (life education)
#guard disabilitySupport.arrangementsAt case45 citizen45 .established
  (fun p k => if p == citizen45 && k == citizen then .established else .undetermined)
  (fun e p act k => if e == case45 && p == citizen45 && act == disabilitySupport.has
    then one disabilitySupport.otherDisability .established k else .undetermined)
  (fun e p provider act target => if e == case45 && p == citizen45 &&
    act == disabilitySupport.arrange && target == education then from45 provider else .undetermined) ==
  [(laborRights.labor,.established,.undetermined,.undetermined),(life,.established,.undetermined,.undetermined),
    (education,.established,.established,.negated)]
CNLAW-END-TESTS -/
