import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-!
# 宪法总纲：文化事业与历史文化遗产

区分发展各类文化事业、开展群众性文化活动和保护历史文化遗产。
服务目标不直接构成准入条件；遗产保护并不替代个案认定或文物登记。
-/
namespace CnLaw.Semantics.Constitution.CultureAndHeritage

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)

formalized_article article22
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动。
  | S developCulture source 22 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "发展事业、开展活动的共同国家主体，不直接指定执行机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动
    | VERB
      -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
      | VERB
        | VERB "发展" =>
            model_word developServices : ObjectId := ⟨"cn.constitution.art22.developCulturalServices"⟩ =>
              { explanation := "发展后列各类文化事业。", value := .term developServices }
        -- AI 层级原文：名词短语｜为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
        | NOUN
          -- AI 层级原文：动词短语·修饰｜为人民服务、为社会主义服务的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜为人民服务、为社会主义服务
            | VERB collect_selected goals
              -- AI 层级原文：动词短语｜为人民服务
              | VERB
                -- AI 层级原文：介词短语·修饰｜为人民
                | ADP .adjunction
                  | ADP "为",
                      { explanation := "引出第一项服务的对象。", value := .term developCulture.people }
                  | NOUN "人民" =>
                      use_term popularSovereignty.peopleTerm =>
                        model_word people : ObjectId := popularSovereignty.holder =>
                          { explanation := "服务面向人民，人民不代替发展事业的国家。", value := .term people }
                | VERB "服务" =>
                    model_word peopleService : ObjectId := ⟨"cn.constitution.art22.peopleService"⟩ =>
                      { explanation := "面向人民的服务目标。", value := .term peopleService }
              | PUNCT "、"
              -- AI 层级原文：动词短语｜为社会主义服务
              | VERB .conj
                -- AI 层级原文：介词短语·修饰｜为社会主义
                | ADP .adjunction
                  | ADP "为",
                      { explanation := "引出第二项服务的对象。", value := .term developCulture.socialistGoal }
                  | NOUN "社会主义" =>
                      model_word socialistGoal : ObjectId := stateNature.ideology =>
                        { explanation := "此节点是第二项服务的对象，不能与国家或人民混用。", value := .term socialistGoal }
                | VERB "服务" =>
                    model_word socialismService : ObjectId := ⟨"cn.constitution.art22.socialismService"⟩ =>
                      { explanation := "面向社会主义的另一服务目标。", value := .term socialismService }
            | PART "的",
                { explanation := "两项目标共同限定选定读法中的事业范围。", value := .term developCulture.goals }
            , { description := "本读法取两项目标共同限定后列文化事业；不以此直接推出经营许可条件。",
                syntaxCandidates := [{
                  key := some `onlyLiterature
                  fromTargets := [`culturalServices]
                  target := `literatureOnly
                  reason := "也可就近只修饰文学艺术事业；默认由「的」后的并列事业组共同承接。" }] }
          -- AI 层级原文：名词短语｜文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
          | NOUN
            -- AI 层级原文：名词短语｜文学艺术事业
            | NOUN
              -- AI 层级原文：名词短语·修饰｜文学艺术
              | NOUN .adjunction collect_selected literaryFields
                | NOUN "文学" =>
                    model_word literature : ObjectId := ⟨"cn.constitution.art22.literature"⟩ =>
                      { explanation := "文学是文学艺术事业的一个方面，共享事业中心词。", value := .term literature }
                | NOUN "艺术" .conj =>
                    model_word art : ObjectId := ⟨"cn.constitution.art22.art"⟩ =>
                      { explanation := "艺术是并列的另一个方面。", value := .term art }
              | NOUN "事业" =>
                  model_word literatureArts : ObjectId := ⟨"cn.constitution.art22.literatureArts"⟩ =>
                    { explanation := "文化事业列表中的文学艺术事业。", value := .term literatureArts }
              , { description := "就近读法的修饰对象。", syntaxRef := some `literatureOnly }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜新闻广播电视事业
            | NOUN .conj
              -- AI 层级原文：名词短语·修饰｜新闻广播电视
              | NOUN .adjunction collect_selected media
                | NOUN "新闻" =>
                    model_word news : ObjectId := ⟨"cn.constitution.art22.news"⟩ =>
                      { explanation := "新闻、广播、电视共同限定事业。", value := .term news }
                | NOUN "广播" .conj =>
                    model_word radio : ObjectId := ⟨"cn.constitution.art22.radio"⟩ =>
                      { explanation := "广播不由新闻的证据替代。", value := .term radio }
                | NOUN "电视" .conj =>
                    model_word television : ObjectId := ⟨"cn.constitution.art22.television"⟩ =>
                      { explanation := "电视不和广播等同为同一种活动。", value := .term television }
              | NOUN "事业" =>
                  model_word newsAndBroadcast : ObjectId := ⟨"cn.constitution.art22.newsAndBroadcast"⟩ =>
                    { explanation := "新闻、广播与电视共同承接「事业」。", value := .term newsAndBroadcast }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜出版发行事业
            | NOUN .conj
              -- AI 层级原文：名词短语·修饰｜出版发行
              | NOUN .adjunction collect_selected publicationSteps
                | VERB "出版" =>
                    model_word publish : ObjectId := ⟨"cn.constitution.art22.publishingAction"⟩ =>
                      { explanation := "与发行共同限定事业类别。", value := .term publish }
                | VERB "发行" .conj =>
                    model_word distribute : ObjectId := ⟨"cn.constitution.art22.distributionAction"⟩ =>
                      { explanation := "发行和出版的事实可以分别查。", value := .term distribute }
              | NOUN "事业" =>
                  model_word publishing : ObjectId := ⟨"cn.constitution.art22.publishing"⟩ =>
                    { explanation := "出版发行事业亦属列明发展对象。", value := .term publishing }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜图书馆博物馆文化馆
            | NOUN .conj collect_selected venues
              | NOUN "图书馆" export_term libraryTerm =>
                  model_word library : ObjectId := ⟨"cn.constitution.art22.library"⟩ =>
                    { explanation := "图书馆与博物馆、文化馆为并列机构种类。", value := .term library }
              | NOUN "博物馆" .conj export_term museumTerm =>
                  model_word museum : ObjectId := ⟨"cn.constitution.art22.museum"⟩ =>
                    { explanation := "并列第二区分项，不与图书馆合为一个法人。", value := .term museum }
              | NOUN "文化馆" .conj export_term culturalCenterTerm =>
                  model_word culturalCenter : ObjectId := ⟨"cn.constitution.art22.culturalCenter"⟩ =>
                    { explanation := "并列第三区分项，不要求与前两类同时成立。", value := .term culturalCenter }
            | CCONJ "和",
                { explanation := "连接文化事业列举的末项，不及后文群众性文化活动。", value := .term developCulture.services }
            -- AI 层级原文：名词短语｜其他文化事业
            | NOUN .conj
              | ADJ "其他" =>
                  model_word openCultural : ObjectId := ⟨"cn.constitution.art22.otherCulturalCategory"⟩ =>
                    { explanation := "目录开放，并非凭名称一律接受。", value := .term openCultural }
              | NOUN "文化" =>
                  model_word culturalDomain : ObjectId := ⟨"cn.constitution.art22.culturalDomain"⟩ =>
                    { explanation := "非列举事业仍须属于文化领域。", value := .term culturalDomain }
              | NOUN "事业" =>
                  model_word otherCulture : ObjectId := ⟨"cn.constitution.art22.otherCulture"⟩ =>
                    { explanation := "开放的其他文化事业类别。", value := .term otherCulture }
              , { description := "「其他」保留开放类别；不凭名称为未列项目认定法律资格。" }
            , { description := "当前修饰对象是整个并列组。", syntaxRef := some `culturalServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的文化活动
      | VERB .conj
        | VERB "开展" =>
            model_word conductCulture : ObjectId := ⟨"cn.constitution.art22.conductCulturalActivities"⟩ =>
              { explanation := "国家开展群众性文化活动另成一项职责。", value := .term conductCulture }
        -- AI 层级原文：名词短语｜群众性的文化活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性" =>
                model_word massScope : ObjectId := ⟨"cn.constitution.art22.massCultureScope"⟩ =>
                  { explanation := "只修饰文化活动，不移到前项文化机构。", value := .term massScope }
            | PART "的",
                { explanation := "群众性只修饰文化活动。", value := .term developCulture.massScope }
          | NOUN "文化" =>
              model_word activityCultureDomain : ObjectId := developCulture.culturalDomain =>
                { explanation := "款内活动的文化领域，和事业是不同种类。", value := .term activityCultureDomain }
          | NOUN "活动" =>
              model_word publicCulture : ObjectId := ⟨"cn.constitution.art22.publicCulture"⟩ =>
                { explanation := "群众性限制此项活动，不倒挂为前项各文化机构的设立条件。",
                  value := .term publicCulture }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field serviceGoals : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
            model_phrase root_field services : (List ObjectId) :=
              ([developCulture.literatureArts, developCulture.newsAndBroadcast, developCulture.publishing] ++
               developCulture.venues ++ [developCulture.otherCulture]) =>
            model_phrase root_field goalsOn :
              (Bool → (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × Option FactStatus)) :=
              (fun coversAll evidence =>
                developCulture.services.map fun target =>
                  (target, if coversAll || target == developCulture.literatureArts then
                    some (developCulture.goals.foldl (fun status (recipient, service) =>
                      developCulture.serviceGoals status (evidence target service recipient)) FactStatus.established)
                    else none)) =>
            model_phrase root_field assessGoals :
              (Bool → (ObjectId → ObjectId → FactStatus) → List (ObjectId × Option FactStatus)) :=
              (fun coversAll evidence => developCulture.goalsOn coversAll (fun obj goal _ => evidence obj goal)) =>
            model_phrase root_field narrowerGoals :
              (SyntaxModelAlternative true
                (fun (all : Bool) (_ : Unit) =>
                  developCulture.assessGoals all (fun _ _ => .undetermined))) :=
              { key := `onlyLiterature, model := false, evidence := .different () (by decide) } =>
            model_phrase root_field duties : (ObjectId → List (NKind × ObjectId × ObjectId)) :=
              (fun actor => if actor == developCulture.state then
                (developCulture.services.map fun target => (developCulture.modality, developCulture.developServices, target)) ++
                  [(developCulture.modality, developCulture.conductCulture, developCulture.publicCulture)]
                else []) =>
            model_phrase dutyCoverage :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun who evidence => (duties who).map fun (kind, action, object) =>
                let facets := if object == developCulture.literatureArts then developCulture.literaryFields
                  else if object == developCulture.newsAndBroadcast then
                    developCulture.media
                  else if object == developCulture.publishing then developCulture.publicationSteps
                  else if object == developCulture.otherCulture then [developCulture.openCultural, developCulture.culturalDomain]
                  else if object == developCulture.publicCulture then [developCulture.massScope, developCulture.activityCultureDomain]
                  else [object]
                (kind, action, object, facets.foldl
                  (fun status feature => status.and (evidence action object feature)) .established)) =>
            model_phrase selectCulturalScope :
              (ClauseTree CnLaw.LegalModel.ReviewTypeBinding → Option Lean.Name → Except SyntaxSelectionError Bool) :=
              (fun tree choice => do
                let alternative := developCulture.narrowerGoals
                if choice == some alternative.key &&
                    !tree.matchesSyntaxAttachment alternative.key []
                      ["文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业"]
                      "文学艺术事业" then
                  throw .invalidCandidateTree
                tree.selectSyntaxModel choice true [alternative]) =>
            model_phrase culturalGoalsFor :
              (ClauseTree CnLaw.LegalModel.ReviewTypeBinding → Option Lean.Name → ObjectId →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                Except SyntaxSelectionError (List (ObjectId × Option FactStatus))) :=
              (fun tree choice actor evidence => do
                let reading ← selectCulturalScope tree choice
                if actor != developCulture.state then return []
                return developCulture.goalsOn reading evidence) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护名胜古迹、珍贵文物和其他重要历史文化遗产。
  | S protectHeritage source 22 "2"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "遗产保护职责的国家主体。", value := .term state }
    -- AI 层级原文：动词短语｜保护名胜古迹、珍贵文物和其他重要历史文化遗产
    | VERB
      | VERB "保护" =>
          model_word protectionKind : NKind := .duty =>
            { explanation := "规定保护职责，不确认个案登记或处罚。", value := .term protectionKind }
      -- AI 层级原文：名词短语｜名胜古迹、珍贵文物和其他重要历史文化遗产
      | NOUN
        -- AI 层级原文：名词短语｜名胜古迹
        | NOUN
          | NOUN "名胜" =>
              model_word landmark : ObjectId := ⟨"cn.constitution.art22.landmark"⟩ =>
                { explanation := "名胜古迹一支的对象范围，不由本句给出名录。", value := .term landmark }
          | NOUN "古迹" =>
              model_word historicSites : ObjectId := ⟨"cn.constitution.art22.historicSites"⟩ =>
                { explanation := "名胜古迹属于独立保护类。", value := .term historicSites }
        | PUNCT "、"
        -- AI 层级原文：名词短语｜珍贵文物
        | NOUN .conj
          | ADJ "珍贵" =>
              model_word precious : ObjectId := ⟨"cn.constitution.art22.precious"⟩ =>
                { explanation := "文物在本条明确由珍贵限定。", value := .term precious }
          | NOUN "文物" =>
              model_word relic : ObjectId := ⟨"cn.constitution.art22.relic"⟩ =>
                { explanation := "作为珍贵文物类别的核心对象。", value := .term relic }
        | CCONJ "和",
            { explanation := "逐项判断保护类别，一项符合即落入保护范围。", value := .term FactStatus.or }
        -- AI 层级原文：名词短语｜其他重要历史文化遗产
        | NOUN .conj
          | ADJ "其他" =>
              model_word other : ObjectId := ⟨"cn.constitution.art22.otherHeritage"⟩ =>
                { explanation := "开放项仍须有重要历史文化遗产证据。", value := .term other }
          | ADJ "重要" =>
              model_word important : ObjectId := ⟨"cn.constitution.art22.important"⟩ =>
                { explanation := "其他遗产须核对重要性，不由名目代替。", value := .term important }
          -- AI 层级原文：名词短语｜历史文化遗产
          | NOUN export_term heritageTerm
            | NOUN "历史" =>
                model_word historicalCharacter : ObjectId := ⟨"cn.constitution.art22.historicalCharacter"⟩ =>
                  { explanation := "限定遗产的历史方面。", value := .term historicalCharacter }
            | NOUN "文化" =>
                model_word culturalCharacter : ObjectId := ⟨"cn.constitution.art22.heritageCulturalCharacter"⟩ =>
                  { explanation := "限定遗产的文化方面。", value := .term culturalCharacter }
            | NOUN "遗产" =>
                model_word heritage : ObjectId := ⟨"cn.constitution.art22.heritage"⟩ =>
                  { explanation := "历史文化遗产，作为其他重要遗产的上位类别。", value := .term heritage }
        , { description := "三类保护对象任一成立即可；其他遗产须有重要历史文化遗产的依据。" }
      , { description := "职责并不当然确认个案财物已登记为文物，也未规定处罚。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, landmarks, preciousRelics, otherImportantHeritage) =>
                  inScope.and (landmarks.or (preciousRelics.or otherImportantHeritage))
                blocked := fun _ => .negated
                effect := protectHeritage.protectionKind } =>
            model_phrase root_field dutyFor :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → FactStatus) :=
              (fun scope actor evidence =>
                protectHeritage.protection.activeStatus
                  (if actor == protectHeritage.state then scope else .negated,
                   evidence protectHeritage.historicSites,
                   (evidence protectHeritage.relic).and (evidence protectHeritage.precious),
                   (evidence protectHeritage.heritage).and (evidence protectHeritage.important))) =>
            model_phrase dutyForObject :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope who object category facet =>
                let characteristics := fun kind qualities => qualities.foldl
                  (fun status key => status.and (facet object kind key)) (category object kind)
                protectHeritage.protection.activeStatus
                  (if who == protectHeritage.state then scope else .negated,
                   category object protectHeritage.historicSites,
                   characteristics protectHeritage.relic [protectHeritage.precious],
                   characteristics protectHeritage.heritage
                     [protectHeritage.historicalCharacter, protectHeritage.culturalCharacter, protectHeritage.important])) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CultureAndHeritage

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CultureAndHeritage

private def sentences := article22.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def culture := developCulture.model.expected
#guard culture.modality == .duty
#guard culture.serviceGoals .established .established == .established
#guard culture.serviceGoals .established .undetermined == .undetermined
#guard [developCulture.library, developCulture.museum, developCulture.culturalCenter].eraseDups.length == 3

private def heritage := protectHeritage.model.expected.protection
#guard heritage.effect == .duty
#guard heritage.activeStatus (.established, .established, .negated, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .established, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .established) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .undetermined) == .undetermined
#guard heritage.activeStatus (.established, .negated, .negated, .negated) == .negated

private def culturalList :=
  "文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业"

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  (spansOf row "为人民服务、为社会主义服务的").any (fun modifier =>
    modifier.parent.isSome && (spansOf row culturalList).any (·.parent == modifier.parent)) &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

private def goalsFor (choice : Option Lean.Name) (which : ObjectId) : Option (Option FactStatus) :=
  (developCulture.culturalGoalsFor developCulture.syntax choice developCulture.state (fun _ goal _ =>
    if goal == developCulture.peopleService then .established else .undetermined)).toOption.bind
    (fun rows => (rows.find? (·.1 == which)).map Prod.snd)

#guard goalsFor none developCulture.museum == some (some .undetermined)
#guard goalsFor (some `onlyLiterature) developCulture.museum == some none
#guard goalsFor (some `onlyLiterature) developCulture.literatureArts == some (some .undetermined)
#guard goalsFor none developCulture.publicCulture == none
#guard goalsFor (some `unknown) developCulture.museum == none

private def duty (site artifact precious other important : FactStatus) :=
  protectHeritage.model.expected.dutyFor .established protectHeritage.state (fun field =>
    if field == protectHeritage.historicSites then site
    else if field == protectHeritage.relic then artifact
    else if field == protectHeritage.precious then precious
    else if field == protectHeritage.heritage then other
    else if field == protectHeritage.important then important else .negated)

#guard duty .negated .established .undetermined .negated .established == .undetermined
#guard duty .negated .established .negated .established .negated == .negated
#guard duty .negated .negated .established .established .established == .established
#guard duty .established .negated .negated .negated .negated == .established

private def misattach (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let value := String.join (children.flatMap fun (child : ClauseTree ReviewTypeBinding) =>
      child.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let shifted := if note.syntaxRef == some `literatureOnly then some { note with syntaxRef := none }
      else if value == "出版发行事业" then some { note with syntaxRef := some `literatureOnly }
      else label.cat.note
    let result := match label with
      | .phrase category relation => .phrase { category with note := shifted } relation
      | _ => label
    RoseTree.node result children
#guard
  let original := developCulture.syntax
  let wrong := misattach original
  (original.components.map (·.text)) == (wrong.components.map (·.text)) &&
  wrong.syntaxReferenceProblems.isEmpty &&
  match developCulture.selectCulturalScope wrong (some `onlyLiterature) with
  | .error .invalidCandidateTree => true
  | _ => false

#guard (culture.duties developCulture.state).filterMap (fun (kind, action, target) =>
  if kind == .duty && action == developCulture.conductCulture then some target else none)
  == [developCulture.publicCulture]
#guard (protectHeritage.termEntries.any fun e => e.declaresTerm && e.spelling == "历史文化遗产")

#guard (developCulture.dutyCoverage developCulture.state
  (fun action obj feature =>
    if action == developCulture.conductCulture && obj == developCulture.publicCulture &&
      feature == developCulture.massScope then .undetermined else .established)).filter
  (fun entry => entry.2.2.2 == .undetermined) ==
  [(.duty, developCulture.conductCulture, developCulture.publicCulture, .undetermined)]

private def testedRelic : ObjectId := ⟨"case.relic"⟩
private def relicDuty (matching : Bool) (value : FactStatus) :=
  protectHeritage.dutyForObject .established protectHeritage.state testedRelic
    (fun id kind => if id == testedRelic && kind == protectHeritage.relic then .established else .negated)
    (fun id kind facet =>
      if matching && id == testedRelic && kind == protectHeritage.relic &&
        facet == protectHeritage.precious then value else .negated)

#guard relicDuty true .established == .established
#guard relicDuty true .undetermined == .undetermined
#guard relicDuty false .established == .negated

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
open developCulture in
#guard services == [literatureArts, newsAndBroadcast, publishing, library, museum, culturalCenter, otherCulture] &&
  goals == [(GeneralPrinciple.popularSovereignty.holder, peopleService),
    (GeneralPrinciple.stateNature.ideology, socialismService)]
open developCulture in
#guard services.all fun missing =>
  goals.all fun (recipient, service) =>
    let evidence := fun target act who =>
      if target == missing && act == service && who == recipient then FactStatus.undetermined
      else if goals.contains (who, act) then .established else .negated
    match culturalGoalsFor developCulture.syntax none state evidence with
    | .ok rows => rows.map (·.1) == services &&
        rows.filter (·.2 != some .established) == [(missing, some .undetermined)]
    | _ => false
open developCulture in
#guard (culturalGoalsFor developCulture.syntax none ⟨"other"⟩
  (fun _ _ _ => .established)).toOption == some []
open developCulture in
#guard (duties ⟨"other"⟩).isEmpty && venues.all fun missing =>
  (dutyCoverage state (fun action obj key =>
    if action == developServices && obj == missing && key == missing then .undetermined
    else .established)).filter (·.2.2.2 != .established) ==
      [(.duty, developServices, missing, .undetermined)]
open developCulture in
#guard [(literatureArts, [literature, art]), (newsAndBroadcast, [news, radio, television]),
    (publishing, [publish, distribute]), (otherCulture, [openCultural, culturalDomain])].all fun (obj, parts) =>
  parts.all fun missing =>
    (dutyCoverage state (fun _ target key => if target == obj && key == missing then .negated else .established)).filter
      (·.2.2.2 != .established) == [(.duty, developServices, obj, .negated)]

open protectHeritage in
private def protectionOn (who : OrgId) (target missing : ObjectId) :=
  dutyForObject .established who testedRelic
    (fun obj kind => if obj == testedRelic && kind == target then .established else .negated)
    (fun obj kind key => if obj != testedRelic || kind != target then .negated
                          else if key == missing then .undetermined else .established)
open protectHeritage in
#guard protectionOn state historicSites precious == .established &&
  protectionOn state relic important == .established &&
  protectionOn state protectHeritage.heritage precious == .established &&
  protectionOn ⟨"other"⟩ historicSites precious == .negated &&
  [important, historicalCharacter, culturalCharacter].all fun key =>
    protectionOn state protectHeritage.heritage key == .undetermined
CNLAW-END-TESTS -/
