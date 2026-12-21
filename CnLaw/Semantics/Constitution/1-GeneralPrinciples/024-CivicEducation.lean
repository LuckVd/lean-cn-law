import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-!
# 宪法总纲：精神文明建设与公德教育

区分建设的两组途径与第二款倡导、教育、反对思想的国家职责。
2018 年只在第二款句内增加核心价值观的倡导；不把政策表述转成对个人的禁令或处罚。
-/
namespace CnLaw.Semantics.Constitution.CivicEducation

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)

formalized_article article24
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家通过普及理想教育、道德教育、文化教育、纪律和法制教育，通过在城乡不同范围的群众中制定和执行各种守则、公约，加强社会主义精神文明的建设。
  | S buildCivicCulture source 24 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "两组建设途径共用主体，不由本款给某团体设立制定罚则的权限。",
            value := .term state }
    -- AI 层级原文：介词短语·修饰｜通过普及理想教育、道德教育、文化教育、纪律和法制教育
    | ADP .adjunction
      | ADP "通过",
          { explanation := "第一组建设途径是普及教育。", value := .term buildCivicCulture.popularize }
      -- AI 层级原文：动词短语｜普及理想教育、道德教育、文化教育、纪律和法制教育
      | VERB
        | VERB "普及" =>
            model_word popularize : ObjectId := ⟨"cn.constitution.art24.promoteCivicTeaching"⟩ =>
              { explanation := "统领五种教育内容，不支配第二组制定执行。", value := .term popularize }
        -- AI 层级原文：名词短语｜理想教育、道德教育、文化教育、纪律和法制教育
        | NOUN
          -- AI 层级原文：名词短语｜理想教育
          | NOUN
            | NOUN "理想" =>
                model_word ideals : ObjectId := ⟨"cn.constitution.art24.ideals"⟩ =>
                    { explanation := "所普及教育的不同内容。", value := .term ideals }
            | NOUN "教育" =>
                model_word idealEducation : ObjectId := ⟨"cn.constitution.art24.civicEducation"⟩ =>
                  { explanation := "理想是普及教育的内容，非个人制裁。", value := .term idealEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜道德教育
          | NOUN .conj
            | NOUN "道德" =>
                model_word ethics : ObjectId := ⟨"cn.constitution.art24.ethics"⟩ =>
                    { explanation := "与理想、文化等教育并列。", value := .term ethics }
            | NOUN "教育" =>
                model_word ethicsEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "承接同一教育中心语，道德内容另有绑定。", value := .term ethicsEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜文化教育
          | NOUN .conj
            | NOUN "文化" =>
                model_word culture : ObjectId := ⟨"cn.constitution.art24.culture"⟩ =>
                    { explanation := "第一组途径的教育内容，不限定守则制定。", value := .term culture }
            | NOUN "教育" =>
                model_word culturalEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "限定文化教育这一项途径，保持同一教育身份。", value := .term culturalEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜纪律和法制教育
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜纪律和法制
            | NOUN .adjunction collect_selected sharedSubjects
              | NOUN "纪律" =>
                  model_word discipline : ObjectId := ⟨"cn.constitution.art24.discipline"⟩ =>
                      { explanation := "与法制共享教育中心语。", value := .term discipline }
              | CCONJ "和" []
              | NOUN "法制" .conj =>
                  model_word legalEducation : ObjectId := ⟨"cn.constitution.art24.legalEducation"⟩ =>
                      { explanation := "是法制教育，不是个人守法违法判定。", value := .term legalEducation }
            | NOUN "教育" =>
                model_word sharedEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "纪律与法制共用的教育中心语。", value := .term sharedEducation }
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜通过在城乡不同范围的群众中制定和执行各种守则、公约
    | ADP .adjunction
      | ADP "通过",
          { explanation := "第二组途径共同受城乡群众范围限定。", value := .term buildCivicCulture.actions }
      -- AI 层级原文：动词短语｜在城乡不同范围的群众中制定和执行各种守则、公约
      | VERB
        -- AI 层级原文：介词短语·修饰｜在城乡不同范围的群众中
        | ADP .adjunction
          | ADP "在",
              { explanation := "与中共同限定制定和执行的范围。", value := .term buildCivicCulture.urbanRuralCommunities }
          -- AI 层级原文：名词短语｜城乡不同范围的群众
          | NOUN
            -- AI 层级原文：名词短语·修饰｜城乡不同范围的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜城乡不同范围
              | NOUN
                | NOUN "城乡" =>
                    model_word urbanRural : ObjectId := ⟨"cn.constitution.art24.urbanRuralApplicability"⟩ =>
                      { explanation := "城乡都在本途径范围内。", value := .term urbanRural }
                | ADJ "不同" =>
                    model_word scopeDiversity : ObjectId := ⟨"cn.constitution.art24.varyingCommunityScopes"⟩ =>
                      { explanation := "不规定一套固定范围适用于所有公约。", value := .term scopeDiversity }
                | NOUN "范围" =>
                    model_word localScope : ObjectId := ⟨"cn.constitution.art24.communityScope"⟩ =>
                      { explanation := "须指向具体群众范围，不把规约放大为法律。", value := .term localScope }
              | PART "的",
                  { explanation := "限定群众所在范围。", value := .term buildCivicCulture.localScope }
            | NOUN "群众" =>
                model_word participants : ObjectId := ⟨"cn.constitution.art24.communityParticipants"⟩ =>
                  { explanation := "制定、执行均在群众中进行。", value := .term participants }
          | ADP "中" =>
              model_word urbanRuralCommunities : ObjectId := ⟨"cn.constitution.art24.urbanRuralCommunities"⟩ =>
                  { explanation := "仅限定制定和执行公约这条途径。", value := .term urbanRuralCommunities }
        -- AI 层级原文：动词短语｜制定和执行
        | VERB collect_selected actions
          | VERB "制定" =>
              model_word enact : ObjectId := ⟨"cn.constitution.art24.enact"⟩ =>
                  { explanation := "制定并不证明已经执行。", value := .term enact }
          | CCONJ "和" []
          | VERB "执行" .conj =>
              model_word implement : ObjectId := ⟨"cn.constitution.art24.implement"⟩ =>
                  { explanation := "执行不由制定自动推出。", value := .term implement }
        -- AI 层级原文：名词短语｜各种守则、公约
        | NOUN
          | DET "各种",
              { explanation := "逐类考察守则、公约，不限定数量。", value := .term CnLaw.LegalModel.ScopeQuantifier.universal }
          -- AI 层级原文：名词短语｜守则、公约
          | NOUN collect_selected instruments
            | NOUN "守则" =>
                model_word codes : ObjectId := ⟨"cn.constitution.art24.codes"⟩ =>
                    { explanation := "规范对象之一，不从此授予罚则权限。", value := .term codes }
            | PUNCT "、"
            | NOUN "公约" .conj =>
                model_word conventions : ObjectId := ⟨"cn.constitution.art24.conventions"⟩ =>
                    { explanation := "与守则分别核对，不等同于法律。", value := .term conventions }
      , { description := "城乡群众只限定本组途径。此处查询制定、执行中任一项是否命中，不证明两项均已完成。",
          formalization := fun node =>
            model_phrase root_field communityMeasures :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (communityContext, enact, implement, codeOrConvention) =>
                communityContext.and ((enact.or implement).and codeOrConvention)) =>
            model_phrase root_field communityFor :
              ((ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (ObjectId × ObjectId × FactStatus)) :=
              (fun context conduct => buildCivicCulture.actions.flatMap fun action =>
                buildCivicCulture.instruments.map fun object =>
                  (action, object, (context buildCivicCulture.urbanRuralCommunities).and (conduct action object))) =>
            model_phrase root_field communityForContext :
              ((ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun belongs conduct =>
                let context := fun id => if id == buildCivicCulture.urbanRuralCommunities then
                  belongs buildCivicCulture.urbanRural buildCivicCulture.scopeDiversity
                    buildCivicCulture.localScope buildCivicCulture.participants else .negated
                communityFor context conduct) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜加强社会主义精神文明的建设
    | VERB
      | VERB "加强" =>
          model_word strengthen : ObjectId := ⟨"cn.constitution.art24.strengthenCivilization"⟩ =>
            { explanation := "两组手段均指向加强建设。", value := .term strengthen }
      -- AI 层级原文：名词短语｜社会主义精神文明的建设
      | NOUN
        -- AI 层级原文：名词短语·修饰｜社会主义精神文明的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜社会主义精神文明
          | NOUN export_term spiritualCivilizationTerm
            | NOUN "社会主义" =>
                model_word socialistCharacter : ObjectId := stateNature.ideology =>
                  { explanation := "限定精神文明的社会主义性质。", value := .term socialistCharacter }
            | NOUN "精神" =>
                model_word spiritual : ObjectId := ⟨"cn.constitution.art24.spiritualAspect"⟩ =>
                  { explanation := "与其他非此项文明目标有别。", value := .term spiritual }
            | NOUN "文明" =>
                model_word spiritualCivilization : ObjectId := ⟨"cn.constitution.art24.spiritualCivilization"⟩ =>
                    { explanation := "本款所述建设目标。", value := .term spiritualCivilization }
          | PART "的",
              { explanation := "限定建设对象。", value := .term buildCivicCulture.spiritualCivilization }
        | NOUN "建设" =>
            model_word construction : ObjectId := ⟨"cn.constitution.art24.civilizationConstruction"⟩ =>
              { explanation := "是加强的宾语，也是前两组活动的共同制度目标。", value := .term construction }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field programs : (List (ObjectId × ObjectId)) :=
              ([(buildCivicCulture.ideals, buildCivicCulture.idealEducation),
                (buildCivicCulture.ethics, buildCivicCulture.ethicsEducation),
                (buildCivicCulture.culture, buildCivicCulture.culturalEducation)] ++
                buildCivicCulture.sharedSubjects.map (fun topic => (topic, buildCivicCulture.sharedEducation))) =>
            model_phrase root_field educationFor :
              (FactStatus → (ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun scope evidence =>
                buildCivicCulture.programs.map fun (topic, _) =>
                  (topic, scope.and (evidence topic))) =>
            model_phrase educationMeasuresFor :
              (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus)) :=
              (fun scope who evidence =>
                let inScope := if who == buildCivicCulture.state then scope else .negated
                buildCivicCulture.programs.map
                   fun (topic, program) => (topic, inScope.and
                     (evidence buildCivicCulture.popularize program topic))) =>
            model_phrase constructionPurpose :
              (ObjectId × ObjectId × ObjectId × ObjectId × ObjectId) :=
              (buildCivicCulture.strengthen, buildCivicCulture.construction,
                buildCivicCulture.spiritualCivilization, buildCivicCulture.socialistCharacter,
                buildCivicCulture.spiritual) =>
            model_phrase pathwaysFor :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × ObjectId × FactStatus)) :=
              (fun who evidence belongs conduct =>
                if who != buildCivicCulture.state then ([], []) else
                let (act, obj, domain, character, aspect) := constructionPurpose
                let scope := [domain, character, aspect].foldl
                  (fun status key => status.and (evidence act obj key)) FactStatus.established
                (educationMeasuresFor scope who evidence,
                 buildCivicCulture.communityForContext belongs (fun action kind =>
                   scope.and (conduct action kind)))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想。
  | S civicAdvocacy source 24 "2"
      ({ conclusion := "国家提倡公德、开展教育并反对腐朽思想；2018 年在同一句增列核心价值观的倡导。"
         scopeNote := "在人民中就近限定第一组教育；第二组独立取证。反对思想不直接设定个人禁令或制裁。"
         value := do
           let values := advocacy.map Prod.fst
           let virtue := virtueScope civicVirtue virtues
           let education := [(publicEducation, publicTopics), (materialistEducation, doctrines.map Prod.snd)]
           let policies := fun (actor : ObjectId) =>
             if actor == state then
               values.toList.map (fun value => (NKind.purpose, value)) ++
                 [(NKind.purpose, virtue.subject), (NKind.duty, publicEducation),
                  (NKind.duty, materialistEducation), (opposition, corruptThought)]
             else []
           let assess := fun (actor : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) =>
             if actor != state then [] else
             advocacy.toList.map (fun (target, assess) => (NKind.purpose, target, assess evidence)) ++
             virtue.property.map (fun (act, target) => (NKind.purpose, target, evidence promoteVirtue target act)) ++
             publicTopics.map (fun topic => (NKind.duty, topic, teachPublic evidence topic)) ++
             both (teachMaterialism evidence) doctrines ++
             (objections corruptThought).map (fun item =>
               (opposition, item.property, evidence item.subject item.property corrupt))
           return (state, values, opposition, policies, education, assess) })
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "本句中的倡导、教育与反对等均为国家政策层面的事项。",
            value := .term state }
    -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想
    | VERB
      -- AI 层级原文：动词短语｜倡导社会主义核心价值观，
      | VERB retained_from .amended2018 bind_selected advocacy :=
          (coreValues, fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) =>
            (evidence advocate coreValues coreCharacter).and (evidence advocate coreValues valuesIdeology))
        | VERB "倡导" =>
            model_word advocate : ObjectId := ⟨"cn.constitution.art24.advocateCoreValues"⟩ =>
              { explanation := "2018 年新加的行为，不替换各版共有的提倡公德。", value := .term advocate }
        -- AI 层级原文：名词短语｜社会主义核心价值观
        | NOUN export_term coreValuesTerm
          | NOUN "社会主义" =>
              model_word valuesIdeology : ObjectId := stateNature.ideology =>
                { explanation := "限定本句所倡导的价值观。", value := .term valuesIdeology }
          | ADJ "核心" =>
              model_word coreCharacter : ObjectId := ⟨"cn.constitution.art24.coreCharacter"⟩ =>
                { explanation := "限定价值观的层级，不指代整款其余教育活动。", value := .term coreCharacter }
          | NOUN "价值观" =>
              model_word coreValues : ObjectId := ⟨"cn.constitution.art24.coreValues"⟩ =>
                  { explanation := "2018 年增加的倡导对象，不是对之前各版的回填。"
                    value := .term coreValues }
        | PUNCT "，"
      -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
      | VERB .conj
        | VERB "提倡" =>
            model_word promoteVirtue : ObjectId := ⟨"cn.constitution.art24.promoteCivicVirtue"⟩ =>
              { explanation := "只表示提倡，不施加处罚。", value := .term promoteVirtue }
        -- AI 层级原文：名词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
        | NOUN
          -- AI 层级原文：动词短语·修饰｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义
            | VERB collect_selected virtues
              -- AI 层级原文：动词短语｜爱祖国
              | VERB
                | VERB "爱" =>
                    model_word loveCountry : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                      { explanation := "本支公德的行为，指向祖国。", value := .term loveCountry }
                | NOUN "祖国" =>
                    model_word homeland : ObjectId := ⟨"cn.constitution.art24.homeland"⟩ =>
                      { explanation := "独立的公德指向。", value := .term homeland }
              | PUNCT "、"
              -- AI 层级原文：动词短语｜爱人民
              | VERB .conj
                | VERB "爱" =>
                    model_word lovePeople : ObjectId := civicAdvocacy.loveCountry =>
                      { explanation := "相同词仍须记录本处的对象人民。", value := .term lovePeople }
                | NOUN "人民" =>
                    use_term popularSovereignty.peopleTerm =>
                      model_word peopleCareTarget : ObjectId := ⟨"cn.constitution.art24.peopleCareTarget"⟩ =>
                          { explanation := "本支以人民为公德的对象。", value := .term peopleCareTarget }
              | PUNCT "、"
              -- AI 层级原文：动词短语｜爱劳动
              | VERB .conj
                | VERB "爱" =>
                    model_word loveWork : ObjectId := civicAdvocacy.loveCountry =>
                      { explanation := "作用于本支的劳动。", value := .term loveWork }
                | NOUN "劳动" =>
                    model_word labor : ObjectId := ⟨"cn.constitution.art24.labor"⟩ =>
                      { explanation := "独立于爱科学的对象。", value := .term labor }
              | PUNCT "、"
              -- AI 层级原文：动词短语｜爱科学
              | VERB .conj
                | VERB "爱" =>
                    model_word loveScience : ObjectId := civicAdvocacy.loveCountry =>
                      { explanation := "作用于本支的科学。", value := .term loveScience }
                | NOUN "科学" =>
                    model_word science : ObjectId := ⟨"cn.constitution.art24.science"⟩ =>
                      { explanation := "本处是提倡爱科学，不是奖励研究成果。", value := .term science }
              | PUNCT "、"
              -- AI 层级原文：动词短语｜爱社会主义
              | VERB .conj
                | VERB "爱" =>
                    model_word loveSocialism : ObjectId := civicAdvocacy.loveCountry =>
                      { explanation := "作用于本支的社会主义。", value := .term loveSocialism }
                | NOUN "社会主义" =>
                    model_word socialism : ObjectId := stateNature.ideology =>
                      { explanation := "第五项公德的对象。", value := .term socialism }
            | PART "的" =>
                model_word virtueScope : (ObjectId → List (ObjectId × ObjectId) →
                  PropertyAttribution ObjectId (List (ObjectId × ObjectId))) := PropertyAttribution.mk =>
                  { explanation := "限定提倡公德的五个方向。", value := .term virtueScope }
          | NOUN "公德" =>
              model_word civicVirtue : ObjectId := ⟨"cn.constitution.art24.civicVirtue"⟩ =>
                  { explanation := "此项是国家提倡的公德，不产生个人制裁。", value := .term civicVirtue }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜在人民中进行爱国主义、集体主义和国际主义、共产主义的教育
      | VERB .conj bind_selected teachPublic :=
          (fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) (topic : ObjectId) =>
            let group := among audience inside
            let program := subjectScope publicProgram topic
            (evidence publicEducation program.subject program.property).and
              (evidence publicEducation group.subject group.property))
        -- AI 层级原文：介词短语·修饰｜在人民中
        | ADP .adjunction
          | ADP "在" =>
              model_word among : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := PropertyAttribution.mk =>
                { explanation := "引出群众范围，与中配对。", value := .term among }
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word audience : ObjectId := popularSovereignty.holder =>
                  { explanation := "第一组进行教育所面向的人民。", value := .term audience }
          | ADP "中" =>
              model_word inside : ObjectId := ⟨"cn.constitution.art24.withinPeople"⟩ =>
                { explanation := "与在共同限定第一组教育。", value := .term inside }
        | VERB "进行" =>
            model_word publicEducation : ObjectId := ⟨"cn.constitution.art24.publicEducation"⟩ =>
                { explanation := "在人民中开展本组教育内容。", value := .term publicEducation }
        -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜爱国主义、集体主义和国际主义、共产主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义
            | NOUN bind_selected publicTopics := (patriotism :: (joint collectivism internationalism ++ [communism]))
              | NOUN "爱国主义" =>
                  model_word patriotism : ObjectId := ⟨"cn.constitution.art24.patriotism"⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term patriotism }
              | PUNCT "、"
              -- AI 层级原文：名词短语｜集体主义和国际主义
              | NOUN .conj
                | NOUN "集体主义" =>
                    model_word collectivism : ObjectId := ⟨"cn.constitution.art24.collectivism"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term collectivism }
                | CCONJ "和" =>
                    model_word joint : (ObjectId → ObjectId → List ObjectId) := (fun left right => [left, right]) =>
                      { explanation := "集体主义与国际主义分别列明。", value := .term joint }
                | NOUN "国际主义" .conj =>
                    model_word internationalism : ObjectId := ⟨"cn.constitution.art24.internationalism"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term internationalism }
              | PUNCT "、"
              | NOUN "共产主义" .conj =>
                  model_word communism : ObjectId := ⟨"cn.constitution.art24.communism"⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term communism }
            | PART "的" =>
                model_word subjectScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  PropertyAttribution.mk =>
                  { explanation := "限定第一组教育的内容。", value := .term subjectScope }
          | NOUN "教育" =>
              model_word publicProgram : ObjectId := ⟨"cn.constitution.art24.publicEducationProgram"⟩ =>
                { explanation := "与四类教育内容共用。", value := .term publicProgram }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜进行辩证唯物主义和历史唯物主义的教育
      | VERB .conj bind_selected teachMaterialism :=
          (fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) (aspect topic : ObjectId) =>
            let program := doctrineScope materialistProgram topic
            (evidence materialistEducation program.subject program.property).and
              (evidence materialistEducation topic aspect))
        | VERB "进行" =>
            model_word materialistEducation : ObjectId := ⟨"cn.constitution.art24.materialistEducation"⟩ =>
                { explanation := "另一组教育，不把思想政策当作处罚依据。", value := .term materialistEducation }
        -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜辩证唯物主义和历史唯物主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义
            | NOUN collect_selected doctrines
              -- AI 层级原文：名词短语｜辩证唯物主义
              | NOUN
                | ADJ "辩证" =>
                    model_word dialecticalAspect : ObjectId := ⟨"cn.constitution.art24.dialecticalAspect"⟩ =>
                      { explanation := "限定第一种唯物主义教育内容。", value := .term dialecticalAspect }
                | NOUN "唯物主义" =>
                    model_word dialectical : ObjectId := ⟨"cn.constitution.art24.dialectical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term dialectical }
              | CCONJ "和" =>
                  model_word both : ((ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId) →
                    List (NKind × ObjectId × FactStatus)) :=
                  (fun assess pairs => pairs.map fun (aspect, topic) => (NKind.duty, topic, assess aspect topic)) =>
                    { explanation := "两类唯物主义各自作为教育内容。", value := .term both }
              -- AI 层级原文：名词短语｜历史唯物主义
              | NOUN .conj
                | NOUN "历史" =>
                    model_word historicalAspect : ObjectId := ⟨"cn.constitution.art24.historicalAspect"⟩ =>
                      { explanation := "限定另一种内容。", value := .term historicalAspect }
                | NOUN "唯物主义" =>
                    model_word historical : ObjectId := ⟨"cn.constitution.art24.historical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term historical }
            | PART "的" =>
                model_word doctrineScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  civicAdvocacy.subjectScope =>
                  { explanation := "限定第二组教育的内容。", value := .term doctrineScope }
          | NOUN "教育" =>
              model_word materialistProgram : ObjectId := ⟨"cn.constitution.art24.materialistProgram"⟩ =>
                { explanation := "与前组的内容分开。", value := .term materialistProgram }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对资本主义的、封建主义的和其他的腐朽思想
      | VERB .conj
        | VERB "反对" =>
            model_word opposition : NKind := .purpose =>
              { explanation := "政策性反对不等于具体禁止某个人做某事，也不产生处罚依据。",
                value := .term opposition }
        -- AI 层级原文：名词短语｜资本主义的、封建主义的和其他的腐朽思想
        | NOUN
          -- AI 层级原文：名词短语·修饰｜资本主义的、封建主义的和其他的
          | NOUN .adjunction bind_selected objections :=
              (fun target => capitalism target capitalist :: alternatives (feudalScope target feudal) (otherScope target remainingThought))
            -- AI 层级原文：名词短语｜资本主义的
            | NOUN
              | NOUN "资本主义" =>
                  model_word capitalist : ObjectId := ⟨"cn.constitution.art24.capitalistThoughtAspect"⟩ =>
                    { explanation := "限定思想，不直接判定某人的行为。", value := .term capitalist }
              | PART "的" =>
                  model_word capitalism : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  civicAdvocacy.subjectScope =>
                    { explanation := "限定资本主义的思想。", value := .term capitalism }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜封建主义的
            | NOUN .conj
              | NOUN "封建主义" =>
                  model_word feudal : ObjectId := ⟨"cn.constitution.art24.feudalThoughtAspect"⟩ =>
                    { explanation := "另一个政策反对类别，不直接处罚个人。", value := .term feudal }
              | PART "的" =>
                  model_word feudalScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  civicAdvocacy.subjectScope =>
                    { explanation := "限定封建主义的思想。", value := .term feudalScope }
            | CCONJ "和" =>
                model_word alternatives :
                  (PropertyAttribution ObjectId ObjectId → PropertyAttribution ObjectId ObjectId →
                    List (PropertyAttribution ObjectId ObjectId)) := (fun left right => [left, right]) =>
                  { explanation := "并列封建主义的与其他的腐朽思想。", value := .term alternatives }
            -- AI 层级原文：名词短语｜其他的
            | NOUN .conj
              | ADJ "其他" =>
                  model_word remainingThought : ObjectId := ⟨"cn.constitution.art24.otherThoughtAspect"⟩ =>
                    { explanation := "开放的其他类别，仍受腐朽一词限定。", value := .term remainingThought }
              | PART "的" =>
                  model_word otherScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  civicAdvocacy.subjectScope =>
                    { explanation := "限定其他思想。", value := .term otherScope }
          | ADJ "腐朽" =>
              model_word corrupt : ObjectId := ⟨"cn.constitution.art24.corruptCharacter"⟩ =>
                { explanation := "同时限定列举内容，不能按标签自动判定。", value := .term corrupt }
          | NOUN "思想" =>
              model_word corruptThought : ObjectId := ⟨"cn.constitution.art24.corruptThought"⟩ =>
                  { explanation := "反对的对象，不凭思想名称推出对个人的禁令。", value := .term corruptThought }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicEducation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CivicEducation

private def sentences := article24.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def civic := buildCivicCulture.model.expected
#guard civic.modality == .duty
#guard civic.communityMeasures (.established, .established, .negated, .established) == .established
#guard civic.communityMeasures (.established, .negated, .established, .established) == .established
#guard civic.communityMeasures (.undetermined, .established, .established, .established) == .undetermined

#guard (civicAdvocacy.modelAt .amended2004).any (fun m => m.expected.2.1.isNone && m.expected.2.2.1 == .purpose)
#guard (civicAdvocacy.modelAt .amended2018).any (fun m =>
  m.expected.2.1 == some civicAdvocacy.coreValues && m.expected.2.2.1 == .purpose)

#guard (civic.educationFor .established (fun word =>
  if word == buildCivicCulture.discipline then .established else .undetermined)) ==
  [(buildCivicCulture.ideals, .undetermined), (buildCivicCulture.ethics, .undetermined),
   (buildCivicCulture.culture, .undetermined), (buildCivicCulture.discipline, .established),
   (buildCivicCulture.legalEducation, .undetermined)]
#guard (civic.communityFor (fun id => if id == buildCivicCulture.urbanRuralCommunities then .established else .negated)
  (fun a o => if a == buildCivicCulture.enact && o == buildCivicCulture.conventions then .established
    else .undetermined)).filter (fun row => row.2.2 == .established) ==
  [(buildCivicCulture.enact, buildCivicCulture.conventions, .established)]

private def policies (e : Edition) :=
  (civicAdvocacy.modelAt e).map fun m => m.expected.2.2.2.1 civicAdvocacy.state

#guard (policies .amended2004).any (fun rows => !(rows.any (·.2 == civicAdvocacy.coreValues)))
#guard (policies .amended2018).any (fun rows =>
  rows.contains (.purpose, civicAdvocacy.coreValues) &&
  rows.contains (.purpose, civicAdvocacy.corruptThought) &&
  rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard (civicAdvocacy.modelAt .amended2018).any (fun m => m.expected.2.2.2.2.1 ==
  [(civicAdvocacy.publicEducation, [civicAdvocacy.patriotism, civicAdvocacy.collectivism,
    civicAdvocacy.internationalism, civicAdvocacy.communism]),
   (civicAdvocacy.materialistEducation, [civicAdvocacy.dialectical, civicAdvocacy.historical])])

#guard !(civicAdvocacy.termOccurrencesAt .amended2004).any (·.spelling == "社会主义核心价值观")
#guard (civicAdvocacy.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义核心价值观")

private def eraseCoreValueModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let changed := match label with
      | .terminal cate token =>
        if token.text == "价值观" then .terminal { cate with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node changed children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun tree =>
  let bad := eraseCoreValueModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (civicAdvocacy.retainedSource.evaluate .amended2018 bad).isNone

#guard (buildCivicCulture.educationMeasuresFor .established buildCivicCulture.state
    (fun action school subject =>
      if action == buildCivicCulture.popularize && school == buildCivicCulture.sharedEducation &&
        subject == buildCivicCulture.legalEducation then .undetermined else .established)).filter
      (·.2 == .undetermined) == [(buildCivicCulture.legalEducation, .undetermined)]
#guard (buildCivicCulture.communityForContext
    (fun rural diversity bounds group =>
      if rural == buildCivicCulture.urbanRural && diversity == buildCivicCulture.scopeDiversity &&
        bounds == buildCivicCulture.localScope && group == buildCivicCulture.participants
        then .established else .negated)
    (fun action kind =>
      if action == buildCivicCulture.implement && kind == buildCivicCulture.conventions
      then .established else .negated)).filter (·.2.2 == .established)
  == [(buildCivicCulture.implement, buildCivicCulture.conventions, .established)]

private def detailedCivic (edition : Edition) :=
  (civicAdvocacy.modelAt edition).map fun m => m.expected.2.2.2.2.2 civicAdvocacy.state (fun action object property =>
      if action == civicAdvocacy.advocate && object == civicAdvocacy.coreValues &&
        [civicAdvocacy.coreCharacter, civicAdvocacy.valuesIdeology].contains property then .established
      else if action == civicAdvocacy.corruptThought && object == civicAdvocacy.feudal &&
        property == civicAdvocacy.corrupt then .undetermined else .negated)

#guard (detailedCivic .amended2004).any
  (fun all => !(all.any (fun row => row.2.1 == civicAdvocacy.coreValues)))
#guard (detailedCivic .amended2018).any
  (fun all => all.contains (.purpose, civicAdvocacy.coreValues, .established) &&
    all.contains (.purpose, civicAdvocacy.feudal, .undetermined) &&
    all.all (fun row => row.1 != .prohibition && row.1 != .penalty))

private def unbindCivicWord (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == key) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | other => other
    RoseTree.node result children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun original =>
  let changed := unbindCivicWord `advocate original
  (changed.components.map (·.text)) == (original.components.map (·.text)) &&
    (civicAdvocacy.retainedSource.evaluate .amended2018 changed).isNone

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation

private def swapCivicKeys (left right : Lean.Name) (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        let changed := category.anchor.map fun (anchor : CnLaw.Syntax.Anchor) =>
          if anchor.slot == left then { anchor with slot := right }
          else if anchor.slot == right then { anchor with slot := left } else anchor
        .terminal { category with anchor := changed } token
      | other => other
    RoseTree.node result children

private def civicEditions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

#guard civicEditions.all fun edition =>
  ((civicAdvocacy.retainedSyntax edition).join).any fun tree =>
    [(`publicEducation, `materialistEducation), (`dialectical, `historical),
     (`dialecticalAspect, `historicalAspect), (`publicProgram, `materialistProgram)].all fun (left, right) =>
      let changed := swapCivicKeys left right tree
      (changed.components.map (·.text)) == (tree.components.map (·.text)) &&
        (civicAdvocacy.retainedSource.evaluate edition changed).isNone

#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun current =>
  [`advocate, `valuesIdeology, `coreCharacter, `coreValues].all (fun key =>
    (civicAdvocacy.retainedSource.evaluate .amended2018 (unbindCivicWord key current)).isNone) &&
  civicEditions.dropLast.all fun edition =>
    ((civicAdvocacy.retainedSyntax edition).join).any fun earlier =>
      (civicAdvocacy.retainedSource.evaluate edition earlier).isSome &&
      (civicAdvocacy.retainedSource.evaluate edition current).isNone &&
      (civicAdvocacy.retainedSource.evaluate .amended2018 earlier).isNone &&
      (civicAdvocacy.termOccurrencesAt edition).all (·.spelling != "社会主义核心价值观")

open civicAdvocacy in
#guard civicEditions.all fun edition =>
  (modelAt edition).any fun m =>
    let assess := m.expected.2.2.2.2.2
    let results := assess state (fun act target facet =>
      if act == publicEducation && target == audience && facet == inside then .undetermined
      else if act == materialistEducation && target == historical && facet == historicalAspect then .negated
      else .established)
    (assess ⟨"other"⟩ (fun _ _ _ => .established)).isEmpty &&
    results.length == (if edition == .amended2018 then 15 else 14) &&
    (results.filter (·.2.2 == .undetermined)).map (·.2.1) ==
      [patriotism, collectivism, internationalism, communism] &&
    results.filter (·.2.2 == .negated) == [(.duty, historical, .negated)] &&
    results.contains (.duty, dialectical, .established)

open civicAdvocacy in
#guard (modelAt .amended2018).any fun m =>
  let assess := m.expected.2.2.2.2.2 state
  let virtues := [homeland, peopleCareTarget, labor, science, socialism]
  virtues.all (fun missing =>
    let rows := assess fun act target facet =>
      if act == promoteVirtue && target == missing && facet == loveCountry then .undetermined
      else .established
    rows.filter (·.2.2 != .established) == [(.purpose, missing, .undetermined)]) &&
  [coreCharacter, valuesIdeology].all fun missing =>
    (assess (fun act target key =>
      if act == advocate && target == coreValues && key == missing then .undetermined
      else .established)).filter (·.2.2 != .established) == [(.purpose, coreValues, .undetermined)]

open buildCivicCulture in
#guard (educationMeasuresFor .established ⟨"other"⟩ (fun _ _ _ => .established)).all (·.2 == .negated) &&
  (communityForContext (fun _ _ _ _ => .undetermined) (fun _ _ => .established)).all
    (·.2.2 == .undetermined) &&
  actions == [enact, implement] && instruments == [codes, conventions]

open buildCivicCulture in
#guard
  let review := fun actor area aim =>
    pathwaysFor actor
      (fun action obj key => if action == strengthen && obj == construction && key == spiritual
        then aim else .established)
      (fun _ _ _ _ => area) (fun _ _ => .established)
  let (topics, rules) := review state .undetermined .established
  let (unproven, pending) := review state .established .undetermined
  review ⟨"other"⟩ .established .established == ([], []) &&
  topics.length == 5 && topics.all (·.2 == .established) &&
  rules.length == 4 && rules.all (·.2.2 == .undetermined) &&
  unproven.all (·.2 == .undetermined) && pending.all (·.2.2 == .undetermined)
CNLAW-END-TESTS -/
