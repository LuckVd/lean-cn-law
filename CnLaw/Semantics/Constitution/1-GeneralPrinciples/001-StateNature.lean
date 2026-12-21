import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.StructuredProjection
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Kernel.Norm
import CnLaw.Kernel.RulePair
import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Syntax.SharedAdjunct
import CnLaw.Syntax.ReviewVocabulary


namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization
open CnLaw.Syntax (ClauseTree NodeProjection)
open CnLaw.Interpretation (Candidate)
open CnLaw.Semantics.Shared.LegalIdentityRelations

open CnLaw.LegalModel
open CnLaw.Objects (ObjectId PropertyAttribution PropertyCoordination TemporalObjectRelation)

open CnLaw.TemporalValidity (Day ProvisionWindow dateClock)

open CnLaw.LegalModel
open CnLaw.Organization (FactStatus)
open CnLaw.Objects (ObjectId)

/-! ## 第1条：国家性质、根本制度与禁止破坏

第一款说明中华人民共和国的国家性质，并区分工人阶级领导、工农联盟基础
与人民民主专政之间的修饰关系。第二款分别说明社会主义制度的根本地位、
中国共产党领导的特征和不得破坏社会主义制度。末句复用前文的制度解释；
句法备选和解释分歧均留在各自节点，不从条文本身推出个案事实或处罚。
-/

/- AI：本条的形式化、解释说明和证明由 OpenAI Dot 改写；词节点上的引文仍为法条原文。 -/
formalized_article article1
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。
  | S stateNature source 1 "1"
    | PROPN "中华人民共和国" export_term prcTerm =>
        model root_field subject : TemporalOrganization := ⟨⟨"cn-prc"⟩⟩ =>
          { explanation := "本节点定义条文所指的国家对象，并保留既有标识。"
            scopeFacets := [⟨"主体", "只标识所指国家，不认定成立日期、组织类别或权限。"⟩] }
    -- AI 层级原文：动词短语｜是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家
    | VERB
      | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "把中华人民共和国归为国家；后续短语限定这里的「社会主义」。"
            value := .classification (·.subject) (·.category)
            scopeFacets := [⟨"述谓", "这是国家归类，不是对象等同，也不授予职权。"⟩] }
      -- AI 层级原文：名词短语｜工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家
      | NOUN export_term socialistStateTerm
        -- AI 层级原文：名词短语·修饰｜工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义
        | NOUN .adjunction
          -- AI 层级原文：名词短语·修饰｜工人阶级领导的、以工农联盟为基础的人民民主专政的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜工人阶级领导的、以工农联盟为基础的人民民主专政
            | NOUN
              -- AI 层级原文：动词短语｜工人阶级领导的、以工农联盟为基础的
              | VERB [coordination]
                  -- AI 层级原文：动词短语·修饰｜工人阶级领导的
                  | VERB .adjunction
                      (leadershipRef := NodeProjection.field stateNature.subjectBinding
                        `leadership .modifier (fun shape => (shape.workers, shape.leading, shape.regime)))
                    -- AI 层级原文：名词短语｜工人阶级
                    | NOUN export_term workerClassTerm
                      -- AI 层级原文：名词短语·修饰｜工人
                      | NOUN .adjunction
                        | NOUN "工" =>
                            model workerStatus : ObjectId := ⟨"cn.constitution.art1.worker"⟩ =>
                                { explanation := "给出工人身份的限定，不仅凭该字断言任何人的身份。" }
                        | NOUN "人" =>
                            model workerPersonKind : ObjectId := CnLaw.Objects.RelationClaims.Category.person =>
                                { explanation := "给出文义判断中的人的类别条件。" }
                        , { description := "「工人」作为定语，内部的「工」给出身份限定，「人」给出对象类别条件。" }
                      | NOUN "阶级" =>
                          model workerClassHead : ObjectId := CnLaw.Objects.RelationClaims.Category.socialClass =>
                            { explanation := "是社会阶级类别；「工人」限定它，不凭词形认定成员。" }
                      , { description :=
                            "「工人」修饰「阶级」。四项是并行判断，不是四选一。" ++
                            "前三项是相对稳定的背景；第四项是成员判定的文义解释，若有替代读法，只与第四项比较。"
                          model := some ``stateNature.workerClassLiteral
                          formalization := fun node =>
                              model root_time_field workers : ((Time : Type) → TemporalConcept ObjectId) :=
                                (fun _ => ⟨⟨"cn.constitution.workerClass"⟩,
                                  stateNature.reading.retained⟩) =>
                              model workerClassKind :=
                                (CnLaw.Syntax.RelationClaims.classification
                                  workers CnLaw.Objects.RelationClaims.identitySystem workerClassHead)
                              , { parallelRole := some .classification
                                  sourceNodes := [``stateNature.workers]
                                  proposal := "类别判断：「阶级」指明这个对象是社会阶级。" } =>
                              model workerClassRelation := (CnLaw.Syntax.RelationClaims.membership workers)
                              , { parallelRole := some .relation
                                  sourceNodes := [``stateNature.workers]
                                  proposal := "归属关系：「阶级」引出人与阶级的归属关系，不认定具体成员。" } =>
                              model workerClassAdmissibility :=
                                (CnLaw.Syntax.RelationClaims.memberKind
                                  workers CnLaw.Objects.RelationClaims.identitySystem workerPersonKind)
                              , { parallelRole := some .admissibility
                                  sourceNodes := [``stateNature.workers,
                                    ``stateNature.workerPersonKind]
                                  proposal := "必要条件：要认定某个对象属于这个社会阶级，须先有依据认定该对象是人。" } =>
                              model workerClassLiteral :=
                                (CnLaw.Syntax.RelationClaims.memberIf
                                  workers CnLaw.Objects.RelationClaims.identitySystem workerPersonKind workerStatus)
                              , { parallelRole := some .inference
                                  sourceNodes := [
                                    ``stateNature.workerPersonKind,
                                    ``stateNature.workerStatus,
                                    ``stateNature.workers]
                                  proposal := "文义解释：同一对象在同一时点既被认定为人、又具有工人身份，则属于工人阶级。" } =>
                                node }
                    | VERB "领导" export_term workerLeadershipTerm =>
                        model root_field leading : (TemporalConcept ObjectId) :=
                          ⟨⟨"cn.constitution.art1.workerLeadership"⟩,
                            stateNature.reading.retained⟩ =>
                          { explanation := "在本款定义工人阶级领导这一动作；具体关系和适用时点按本款核对。"
                            scopeFacets := [⟨"动作范围", "限于工人阶级的领导，不直接认定某机关或个人有具体权限。"⟩] }
                    | PART "的" []
                        , { explanation := "把工人阶级领导接到人民民主专政。"
                            scopeFacets := [⟨"修饰范围", "直接限定「人民民主专政」；整个制度短语再修饰「社会主义」。"⟩] }
                    , { description := "由「工人」限定「阶级」，「领导」及其后的「的」把领导关系接到人民民主专政。"
                        syntaxRef := some `leadershipPhrase }
                  | PUNCT "、" []
                      , { explanation := "标记同一并列组；此处已识别的成员是领导性质和基础性质。"
                          scopeFacets := [⟨"并列范围", "顿号标记分隔，不表示两项互为条件。"⟩] }
                  -- AI 层级原文：动词短语·修饰｜以工农联盟为基础的
                  | VERB .adjunction .conj
                      (foundationRef := NodeProjection.field stateNature.subjectBinding
                        `foundation .modifier (fun shape => Prod.mk shape.regime.id shape.alliance))
                    | ADP "以" []
                        , { explanation := "引出「以……为基础」的关系，后接作为基础的对象。"
                            scopeFacets := [⟨"关系起点", "仅在「以……为基础」结构中引出作为基础的工农联盟。"⟩] }
                    -- AI 层级原文：名词短语｜工农联盟
                    | NOUN
                      -- AI 层级原文：名词短语｜工农
                      | NOUN
                        | NOUN "工" =>
                            ClauseTree.word
                              { explanation := "指工人，复用「工人阶级」中的同一个时变身份。"
                                value := .term stateNature.workerStatus
                                scopeFacets := [⟨"身份范围", "用于识别同一时点的工人候选，不直接认定联盟成员。"⟩] }
                        | NOUN "农" .conj =>
                            model peasantStatus : ObjectId := ⟨"cn.constitution.art1.peasant"⟩ =>
                                { explanation := "指农民，复用时变个人身份；本款不规定具体认定标准。"
                                  scopeFacets := [⟨"身份范围", "用于识别同一时点的农民候选，不直接认定联盟成员。"⟩] }
                        , { description := "「工」与「农」在词内并列，不能据此认定任何具体成员。" }
                      | NOUN "联盟" =>
                          model allianceHead : ObjectId := ⟨"cn.constitution.workerPeasantAlliance"⟩ =>
                            { explanation := "联盟为中心词；工农限定其构成方向，不认定个案成员。" }
                      , { description := "「工农联盟」指一个联盟对象；「工」和「农」限定其构成方向。"
                          model := some ``stateNature.alliance
                          formalization := fun node => export_term workerPeasantAllianceTerm models
                              [CnLaw.Syntax.Terminology.Offer.simple
                                ``stateNature.alliance
                              "联盟是独立对象；工人与农民限定其构成方向，不据此认定全员参加、排除其他参与者或认定个案成员。"] =>
                              model root_field allianceComposition : (PropertyCoordination ObjectId
                                  (TemporalRelation Day ObjectId ObjectId ObjectId)) :=
                                (let role := TemporalRelation.during stateNature.reading.retainedWindow dateClock
                                   stateNature.reading stateNature.allianceHead
                                   (⟨"cn.constitution.art1.composition"⟩ : ObjectId)
                                 ⟨stateNature.allianceHead, role stateNature.workerStatus,
                                   role stateNature.peasantStatus⟩) =>
                              model root_time_field alliance : ((Time : Type) → TemporalConcept ObjectId) :=
                                (fun _ => ⟨stateNature.allianceComposition.subject,
                                  stateNature.reading.retained⟩) =>
                                node }
                    | VERB "为" []
                        , { explanation := "与「以」配对，连接工农联盟和基础限定。"
                            scopeFacets := [⟨"关系连接", "把工农联盟接到基础限定，不是独立的等同判断。"⟩] }
                    | NOUN "基础" =>
                        model foundationRelation :=
                          (fun (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant) =>
                            TemporalRelation.during stateNature.reading.retainedWindow clock
                              stateNature.reading stateNature.regime.id
                              (⟨"cn.constitution.art1.foundation"⟩ : ObjectId)
                              (stateNature.alliance Instant).id) =>
                          ClauseTree.word
                            { explanation := "限定工农联盟与人民民主专政的基础关系；按时点读取本款解释。"
                              value := .termAtType stateNature.foundationRelation
                              scopeFacets := [⟨"限定范围", "记录工农联盟是该政治制度的基础，不等于第二款所说的根本制度地位。"⟩] }
                    | PART "的" []
                        , { explanation := "把工农联盟为基础接到人民民主专政。"
                            scopeFacets := [⟨"修饰范围", "直接限定人民民主专政，不凭此确定任何人的参与。"⟩] }
                    , { description := "「以……为基础」以工农联盟为宾语，整个短语限定人民民主专政。"
                        syntaxRef := some `foundationPhrase }
                , { description := "前两项限定人民民主专政。"
                    syntaxCandidates := [{
                      key := some `threeQualifiersOfState
                      modifiers := [[`leadershipPhrase], [`foundationPhrase],
                        [`peoplesDemocraticDictatorshipTerm, `politicalSystem]]
                      fromTargets := [`peoplesDemocraticDictatorshipTerm,`peoplesDemocraticDictatorshipTerm,`socialismTerm]
                      target := `stateTerm
                      separator := some `coordination
                      reason := "第二、三项之间没有同样的分隔，故前两项成组更自然。" ++
                        "这不是排除候选的规则；候选尚不参与法律推理。" }] }
              | NOUN "人民民主专政" export_term peoplesDemocraticDictatorshipTerm =>
                    model root_field regime : (TemporalConcept ObjectId) :=
                      ⟨⟨"cn.constitution.peoplesDemocraticDictatorship"⟩,
                        stateNature.reading.retained⟩ =>
                    { explanation := "对象类别是政治制度。"
                      scopeFacets := [⟨"概念范围", "指人民民主专政这一政治制度，不从词项推出具体机关权限。"⟩,
                        ⟨"构词", "整个用语作名词；「专政」可有动作义，但本句不把「民主」定为其方式状语。"⟩] }
            | PART "的" =>
                NodeProjection.fixedModifierWord stateNature.subjectBinding `politicalSystem
                  (fun shape => (⟨shape.ideology, shape.regime.id⟩ : PropertyAttribution ObjectId ObjectId))
                  { explanation := "把带有两项限定的人民民主专政接到「社会主义」。"
                    scopeFacets := [⟨"修饰范围", "直接修饰「社会主义」，不凭此节点单独认定国家的制度。"⟩] }
            , { description := "带有两项限定的人民民主专政，经「的」修饰社会主义。"
                syntaxCandidates := [{ key := some `directStateQualifier, fromTargets := [`socialismTerm], target := `stateTerm, reason := "本款采用与「的」相邻的「社会主义」为修饰对象。此候选不参与法律推理。" }] }
          | NOUN "社会主义" export_term socialismTerm =>
                  model root_field ideology : ObjectId := ⟨"cn.constitution.socialism"⟩ =>
                    { explanation := "引用同一个社会主义概念；本款用前面的制度短语限定它。"
                      value := .temporalConcept ideology
                      scopeFacets := [⟨"概念范围", "在这里说明国家的社会主义性质；其具体含义按时点和法源核对。"⟩,
                        ⟨"计数与指称", "别处可用「这种社会主义」区分主义类型。本处用它说明国家性质，原文没在数主义，也不据此断定有多少项制度。"⟩] }
          , { description := "整个制度短语先修饰社会主义。" }
        | NOUN "国家" export_term stateTerm =>
            model root_field category : OrganizationCategory :=
              ⟨⟨"state"⟩, stateNature.reading.retained.map fun reading =>
                { reading with
                  conclusion := "本款把中华人民共和国表述为国家。"
                  scopeNote :=
                    "只解释本款的国家类别及其指向，不给出其他组织成为国家的判据，也不判断国际承认。" }⟩ =>
              { explanation := "「国家」是本款归类关系的类别端，不是另一个组织。"
                value := .term category
                scopeFacets :=
                  [⟨"类别范围",
                    "本款只给该组织作明文归类；国家类别的含义可依法源和时点区分，本款不是其他组织的认定标准。"⟩] }
        , { description := "「社会主义国家」指由前述社会主义性质限定的国家。", termStartsAt := some `socialismTerm }
    | PUNCT "。"

  -- AI 层级原文：句子｜社会主义制度是中华人民共和国的根本制度。
  | S fundamentalSystem source 1 "2"
    -- AI 层级原文：名词短语｜社会主义制度
    | NOUN export_term socialistSystemTerm
      | NOUN "社会主义" =>
          use_term stateNature.socialismTerm =>
            model socialismFromFirst :=
                (⟨stateNature.socialismTerm, `article1SocialismFromFirst, fun _ =>
                  ObjectClassificationQuery.interpretRefinement
                    stateNature.reading.retainedWindow
                    stateNature.ideology (fun _ c => c.criterion)
                    (fun _ c => c.regimeCriterion stateNature.regime.id)⟩ :
                  CnLaw.Syntax.Terminology.Candidate (DatedInterpretation (fun t =>
                    ObjectClassificationQuery t ObjectId ObjectId ObjectId ObjectId (ContextualClassification ObjectId)))) =>
            model socialismInterpretations :
                (CnLaw.Syntax.NodeCompetition.Alternatives (CnLaw.Syntax.Terminology.Candidate
                  (DatedInterpretation (fun t =>
                  ObjectClassificationQuery t ObjectId ObjectId ObjectId
                    ObjectId (ContextualClassification ObjectId))))) :=
                (CnLaw.Syntax.NodeCompetition.Alternatives.withObservation
                  { (CnLaw.Syntax.NodeCompetition.Alternatives.ofTerminology
                  ⟨stateNature.socialismTerm,
                    `article1SocialismGeneral, fun _ =>
                      ObjectClassificationQuery.interpretClassification (fun _ c => c.criterion)
                        fundamentalSystem.model.expected.classification.2⟩
                  ⟨stateNature.socialismTerm,
                    `article1SocialismAtDate, fun _ =>
                      ObjectClassificationQuery.interpretDesignation
                        ({ partyLeadership.reading.editionContext with window := partyLeadership.reading.retainedWindow })
                        fundamentalSystem.model.expected.owner.id ⟨"cn.constitution.inUse"⟩
                        (fun query actual =>
                          query.classifiesAt (fun _ c => c.criterion)
                            fundamentalSystem.model.expected.classification.2
                            actual true ∧
                          query.classifiesAt (fun _ c => c.criterion)
                            ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩ actual true)⟩
                  #[socialismFromFirst]) with nonDefault := [`article1SocialismGeneral, `article1SocialismAtDate] }
                  (@CnLaw.Syntax.NodeCompetition.Candidate.objectClassification
                    Bool ObjectId ObjectId ObjectId ObjectId (ContextualClassification ObjectId)
                    fundamentalSystem.reading article1.retainedWindow))
                , { firstProposal := "一般读法：以一般社会主义性质为准。"
                    secondProposal := "2018 年语境读法：将「社会主义」读为中国特色社会主义；用于制度归类时另核行为时点实际实行的制度。"
                    distinction := "在相同事实和时点下，另一个有据归类为社会主义的制度，一般解释判纳入，限缩解释判不纳入。"
                    furtherProposals := ["回指第一款受人民民主专政限定的社会主义；同一制度须有两项归类依据。"]
                    furtherDistinctions := ["一般读法不要求人民民主专政的归类；2018 年语境读法另要求为当时实行并符合中国特色的制度。两者都不能替代第一款的限定。"]
                    competition := by
                        let current : ObjectId := ⟨"synthetic-current"⟩
                        let other : ObjectId := ⟨"synthetic-other"⟩
                        let meaning := fundamentalSystem.model.reading
                        let socialist : ObjectId := ⟨"cn.constitution.socialism"⟩
                        let chinese : ObjectId := ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩
                        let criteria (answer : Option Bool) (key : ObjectId) (r : ConceptReading) :
                            ContextualClassification ObjectId r :=
                          { criterion := ⟨r, fun object =>
                              if key == socialist then object = current ∨ object = other else object = current⟩
                            regimeCriterion := fun regime =>
                              if regime == stateNature.regime.id then
                                answer.map (fun result => ⟨stateNature.reading, fun object =>
                                  if object == other then some result else none⟩)
                              else none }
                        let query (answer : Option Bool) (now : Bool) :
                            ObjectClassificationQuery Bool ObjectId ObjectId ObjectId ObjectId
                              (ContextualClassification ObjectId) :=
                          { instant := now, clock := ⟨fun t => if t then 20180311 else 20180310⟩
                            object := other
                            classification :=
                              ⟨fun _ _ => [meaning], fun _ key r => [criteria answer key r], fun _ _ => true⟩
                            observed := fun _ _ => True
                            selectedAt := fun key _ => some ⟨meaning, criteria answer key meaning⟩
                            facts := [⟨fundamentalSystem.model.expected.owner.id, ⟨"cn.constitution.inUse"⟩,
                              current, ⟨id⟩, .recorded meaning.source⟩] }
                        let classified (answer : Option Bool) (key object : ObjectId)
                            (proof : (criteria answer key meaning).criterion.expected object) :
                            (query answer true).classifiesAt (fun _ selected => selected.criterion)
                              key object true :=
                          (query answer true).classifiesAt_of_selected (fun _ selected => selected.criterion)
                            key object true ⟨meaning, criteria answer key meaning⟩ trivial rfl
                            (List.Mem.head _) rfl (List.Mem.head _) rfl ⟨fun _ => rfl, fun _ => proof⟩

                        let general (answer : Option Bool) :
                            (fundamentalSystem.socialismInterpretations.first.interpret
                              meaning).judgesObjectAt (query answer true) true :=
                          classified answer socialist other (Or.inr rfl)
                        let atDate (answer : Option Bool) :
                            (fundamentalSystem.socialismInterpretations.second.interpret
                              meaning).judgesObjectAt (query answer true) false :=
                          ⟨rfl, trivial, current, rfl,
                            ⟨classified answer socialist current (Or.inl rfl), classified answer chinese current rfl⟩,
                            by simp [query, current, other]⟩
                        let fromFirst (answer now : Bool) :
                            (fundamentalSystem.socialismFromFirst.interpret meaning).judgesObjectAt
                              (query (some answer) now) answer := by
                          refine ⟨?_, trivial, ⟨meaning, criteria (some answer) socialist meaning⟩, rfl,
                            List.Mem.head _, List.Mem.head _, rfl, _, rfl, rfl, true, answer, ?_, ?_, ?_⟩
                          · cases now <;> rfl
                          · exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
                          · rfl
                          · cases answer <;> rfl

                        -- 回指不依赖 2018 年语境；没有制度限定的证据时不判定。
                        have earlierVersion : (fundamentalSystem.socialismFromFirst.interpret
                            fundamentalSystem.reading).judgesObjectAt (query (some true) false) true :=
                          fromFirst true false
                        have noUnprovedRegime (answer : Bool) :
                            ¬ (fundamentalSystem.socialismFromFirst.interpret
                              fundamentalSystem.reading).judgesObjectAt (query none true) answer :=
                          (query none true).refinement_unresolved_of_missing
                            stateNature.reading.retainedWindow socialist (fun _ c => c.criterion)
                            (fun _ c => c.regimeCriterion stateNature.regime.id)
                            ⟨meaning, criteria none socialist meaning⟩ rfl rfl answer

                        exact node_competition% socialismInterpretations using
                          #[CnLaw.Syntax.NodeCompetition.Certificate.opposite
                              ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
                              (query none true) true true rfl ⟨rfl, rfl⟩ (general none) (atDate none),
                            CnLaw.Syntax.NodeCompetition.Certificate.opposite
                              ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
                              (query (some false) true) true true rfl rfl
                              (general (some false)) (fromFirst false true),
                            CnLaw.Syntax.NodeCompetition.Certificate.opposite
                              ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
                              (query (some true) true) true false ⟨rfl, rfl⟩ rfl
                              (atDate (some true)) (fromFirst true true)] } =>
              ClauseTree.word
                { explanation := "本款未另选时沿用第一款的限定；另有一般读法与 2018 年语境读法。"
                  value := .temporalConcept stateNature.ideology
                  scopeFacets := [⟨"含义", "用同一个具体制度核对不同社会主义读法的结果。"⟩] }
      | NOUN "制度" =>
          model root_field classification : (ObjectId × ObjectId) :=
                ⟨⟨"cn.constitution.socialistSystem"⟩, stateNature.ideology⟩
              exposes =>
              { explanation := "具体制度是否符合条件，由「社会主义制度」短语的解释按时点核查。"
                scopeFacets := [⟨"概念范围", "此处保留归类条件；是否符合，要对具体对象核对。"⟩] }
      , { description := "「制度」提供待归类的对象；本短语继承「社会主义」的读法，不另选一次。"
          scope := [
            ("计数与指称", "原文没有指定制度项数；2018 年语境读法还须核对相应时点实际实行的制度。")]
          formalization := fun node =>
            node.inheritInterpretations [stateNature.socialismTerm] }
    -- AI 层级原文：动词短语｜是中华人民共和国的根本制度
    | VERB
      | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "针对同一个制度对象和同一个时点，核对所选解释的判断与根本地位记录是否一致。"
            value :=
              (.termWithExamples (fun (query : ObjectClassificationQuery Day ObjectId
                ObjectId ObjectId ObjectId (ContextualClassification ObjectId)) =>
                (fundamentalSystem.socialismFromFirst.interpret
                  fundamentalSystem.reading).judgesObjectAt query) [
                { summary := "沿用第一款限定的社会主义；款首成立时，同一制度具有根本地位。"
                  statement :=
                    ∀ (t : Type) (q : ObjectClassificationQuery t ObjectId ObjectId ObjectId
                      ObjectId (ContextualClassification ObjectId))
                    (records : Facts t (ObjectId × ObjectId) ObjectId Bool),
                    q.agreesWithRecordedRoleAt article1.retainedWindow
                      ((fundamentalSystem.socialismFromFirst.interpret
                        fundamentalSystem.reading))
                      fundamentalSystem.model.expected.owner.id
                      fundamentalSystem.model.expected.role records true →
                    Facts.uniqueVerifiedValueAt records q.classification.sourceValid
                      (q.object, fundamentalSystem.model.expected.owner.id)
                      fundamentalSystem.model.expected.role q.instant = some true
                  proof := by
                    intro t q records confirmed
                    exact confirmed.2.2 },
                { summary := "2018 年语境读法在新增句未生效时，不给出肯定或否定的归类。"
                  statement :=
                    ∀ (t : Type) (q : ObjectClassificationQuery t ObjectId ObjectId ObjectId
                      ObjectId (ContextualClassification ObjectId)) (inForce : Prop) (qualifies : ObjectId → Prop)
                      (answer : Bool),
                    ¬ inForce → ¬ q.judgesDesignationAt inForce
                      fundamentalSystem.model.expected.owner.id ⟨"cn.constitution.inUse"⟩ qualifies answer
                  proof := by
                    intro t q inForce qualifies answer notInForce judged
                    exact notInForce judged.1 }])
            scopeFacets := [⟨"述谓", "两边核对同一个制度对象，不把两个名词短语建成集合。"⟩] }
      -- AI 层级原文：名词短语｜中华人民共和国的根本制度
      | NOUN
        -- AI 层级原文：专名短语·修饰｜中华人民共和国的
        | PROPN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm as root_field owner =>
                { explanation := "复用第一款定义的同一国家对象。"
                  scopeFacets := [⟨"主体", "只标识相对于谁判断根本制度。"⟩] }
          | PART "的"
            , { explanation := "以中华人民共和国为参照，判断具体制度是否具有根本地位。"
                value :=
                  (.term (⟨fundamentalSystem.owner.id,
                    fundamentalSystem.model.expected⟩ : PropertyAttribution ObjectId fundamentalSystem.model.Shape))
                scopeFacets := [⟨"归属", "「的」只确定参照对象，不在此处判定哪个制度具有根本地位。"⟩] }
        -- AI 层级原文：名词短语｜根本制度
        | NOUN export_term fundamentalSystemTerm
          | ADJ "根本" =>
              model root_field role : ObjectId := ⟨"cn.constitution.fundamental"⟩ =>
                  { explanation := "「根本」限定制度相对于中华人民共和国的地位，按查询时点核对。"
                    value := .termAtType fundamentalSystem.roleAt
                    scopeFacets := [⟨"限定范围", "本节点不规定哪些制度属于社会主义；该判断由左侧短语给出。"⟩] }
          | NOUN "制度"
            , { explanation := "核对具体制度对象相对于中华人民共和国的根本地位；原文未给项数。"
                value := (.term fundamentalSystem.model.expected)
                scopeFacets := [⟨"地位范围", "「制度」本身不说明哪个制度具有根本地位，也不说明制度项数。"⟩] }
          , { description := "「根本制度」是按时点读取的制度地位。"
              scope := [("计数与指称", "原文没有指定项数。右侧核对同一制度对象在该时点的根本地位，不从词形推断数量。")]
              formalization := fun node =>
                model roleAt :=
                  (fun (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant)
                    (records : List (TemporalRelation Instant ObjectId ObjectId ObjectId))
                    (readingApplies : ConceptReading → Instant → Bool) (object : ObjectId)
                    (instant : Instant) =>
                      if (fundamentalSystem.reading.retainedWindow).statusAtInstant clock instant == .inForce then
                        TemporalRelation.uniqueTruthAt records readingApplies object
                          fundamentalSystem.role fundamentalSystem.owner.id instant
                      else none) => node }
        , { description := "右侧所指是中华人民共和国的根本制度，不是一般的制度类别。"
            model := some ``Facts.uniqueVerifiedValueAt }
      , { description := "述部把同一个制度对象的归类和它相对于中华人民共和国的根本地位联系起来。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜中国共产党领导是中国特色社会主义最本质的特征。
  | S partyLeadership source 1 "2" inserted_from .amended2018
    -- AI 层级原文：名词短语｜中国共产党领导
    | NOUN
      | PROPN "中国共产党" export_term cpcTerm =>
          model root_field party : TemporalOrganization := ⟨⟨"cn-cpc"⟩⟩ =>
            { explanation := "本节点定义本句所指的中国共产党组织对象，并保留既有标识。"
              scopeFacets := [⟨"主体", "只标识所指组织；本句的生效时点不是其成立日期，也不据此推定具体职权。"⟩] }
      | VERB "领导" export_term partyLeadershipTerm =>
          model leading : (TemporalConcept ObjectId) :=
            ⟨⟨"cn.constitution.art1.partyLeadership"⟩, [partyLeadership.reading]⟩ =>
            { explanation := "在本句定义党的领导动作；与第一款同字，不因此沿用第一款的解释或推定具体职权。"
              scopeFacets := [⟨"动作范围", "只指本句所述的党的领导，不推定具体职权。"⟩] }
    -- AI 层级原文：动词短语｜是中国特色社会主义最本质的特征
    | VERB
      | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "把中国共产党领导连接到中国特色社会主义，具体限定由特征节点给出。"
            value := .termAtType (fun Instant (clock : CnLaw.TemporalValidity.EditionClock Instant)
                (leader action : ObjectId) =>
              (partyLeadership.feature Instant clock).matchesRoles
                [(⟨"role.actor"⟩, leader), (⟨"role.action"⟩, action)])
            scopeFacets := [⟨"述谓", "把党的领导关系作为该主义的特征，不把主体等同于特征。"⟩] }
      -- AI 层级原文：名词短语｜中国特色社会主义最本质的特征
      | NOUN
        | NOUN "中国特色社会主义" export_term socialismWithChineseCharacteristicsTerm =>
              model featureSubject : ObjectId := ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩ =>
                { explanation := "与既有主义概念共用身份和解释；不指某日实行的具体制度。"
                  value := .termAtType (fun Instant (readingsAt : Instant → ObjectId → List ConceptReading)
                      (instant : Instant) => (featureSubject, readingsAt instant featureSubject))
                  scopeFacets := [
                    ⟨"概念范围", "指时变中国特色社会主义这个主义概念，不指某时点实行的一项具体制度。"⟩,
                    ⟨"构词", "可以识别「中国特色」和「社会主义」，但不能由构词自动引入其他条文的读法。"⟩] }
        -- AI 层级原文：名词短语｜最本质的特征
        | NOUN export_term mostEssentialFeatureTerm
          -- AI 层级原文：形容词短语·修饰｜最本质的
          | ADJ .adjunction
            | ADV "最" =>
                model degree : ObjectId := ⟨"cn.constitution.art1.highestDegree"⟩ =>
                    { explanation := "最高程度副词，修饰本质性，不规定数值门槛或唯一最高项。"
                      value := .termAtType partyLeadership.featureDegree
                      scopeFacets := [⟨"程度范围", "只限定本质程度，不给出数值门槛，也不据此证明唯一。"⟩] }
            | NOUN "本质" =>
                model essence : ObjectId := ⟨"cn.constitution.art1.essentialFeature"⟩ =>
                    { explanation := "本质性是对特征的定性限定；本句另由程度副词修饰它。"
                      scopeFacets := [⟨"限定范围", "限定特征是否本质；程度由「最」另行限定。"⟩] }
            | PART "的"
              , { explanation := "把由最和本质组合成的限定接到特征上。"
                  value :=
                    .termAtType partyLeadership.featureDegree
                  scopeFacets := [⟨"修饰范围", "把「最本质」这一限定接到特征关系上，不改变主义对象的身份。"⟩] }
            , { description := "「最」给出本质特征关系的程度属性。"
                formalization := fun node =>
                  model featureDegree :=
                    (fun (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant)
                      (required : List (ObjectId × ObjectId))
                      (readingApplies : ConceptReading → Instant → Bool) (instant : Instant) =>
                      let feature := partyLeadership.feature Instant clock
                      if feature.matchesRoles required then
                        feature.history.uniqueAttributeAt readingApplies
                          (⟨"property.degree"⟩) instant
                      else none) => node }
          -- AI：先由角色确定整条特征关系，再在相应时点查询该关系的程度属性。
          | NOUN "特征" =>
              model root_time_field feature :
                ((Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
                  TemporalObjectRelation Instant ObjectId (Option ObjectId)
                    ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText) :=
                (fun Instant clock =>
                  let relationId : ObjectId := ⟨"relation.feature.socialism-with-chinese-characteristics.party-leadership"⟩
                  let participants : List (ObjectId × ObjectId) := [
                    (⟨"role.subject"⟩, partyLeadership.featureSubject),
                    (⟨"role.actor"⟩, partyLeadership.party.id),
                    (⟨"role.action"⟩, partyLeadership.leading.id)]
                  let period : PropertyPeriod Instant := ⟨fun instant =>
                    (partyLeadership.reading.retainedWindow).statusAtInstant clock instant == .inForce⟩
                  let datedProperty (key value : ObjectId) :
                      TemporalFactRelation Instant ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
                    ⟨relationId, key, value, period, .interpreted partyLeadership.reading⟩
                  ⟨fun role => participants.lookup role,
                    ⟨relationId, [partyLeadership.reading],
                      [datedProperty (⟨"property.feature-kind"⟩) partyLeadership.essence,
                       datedProperty (⟨"property.degree"⟩) partyLeadership.degree]⟩⟩) =>
                { explanation := "把中国特色社会主义与中国共产党领导连接为有时效、有法源的特征关系。"
                  value := .termAtType feature
                  scopeFacets := [⟨"关系范围", "只指相应时点的最本质特征，不将党的领导等同于该主义。"⟩] }
      , { description := "「是」连接左项与右项特征，不把组织本身等同于特征。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止任何组织或者个人破坏社会主义制度。
  | S prohibitUndermine source 1 "2"
    -- AI 层级原文：动词短语｜禁止任何组织或者个人破坏社会主义制度
    | VERB
      | VERB "禁止" export_term prohibitionTerm =>
            model root_field modality : CnLaw.NKind := .prohibition =>
            { explanation := "这条禁令属于中华人民共和国宪法；针对后述行为，不把中华人民共和国当作破坏行为的主体。"
              scopeFacets := [
                ⟨"规范后果", "只判断行为是否受该禁令约束，不在此判定处罚。"⟩] }
      -- AI 层级原文：从句｜任何组织或者个人破坏社会主义制度
      | S
        -- AI 层级原文：名词短语｜任何组织或者个人
        | NOUN
          | DET "任何" =>
              model root_field subjectQuantifier : ScopeQuantifier := .universal =>
                  { explanation := "禁令逐一适用于符合所选主体解释的组织或个人；「任何」不决定禁令所指的制度。"
                    value := (.term (subjectQuantifier.holds (α := ObjectId)))
                    scopeFacets := [⟨"量化", "逐一覆盖该解释下的具体组织或个人，而不是只比较两个主体类别。"⟩,
                      ⟨"条件", "限缩时核对行为时点的组织登记或个人国籍；未核事实保留为具体条件。"⟩] }
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" export_term organizationTerm =>
                  model organizationCategory : ObjectId := CnLaw.Objects.RelationClaims.Category.organization =>
                  model organizationInterpretations :
                    (CnLaw.Syntax.NodeCompetition.Alternatives
                      (String × CnLaw.Syntax.ActorScopeReading)) :=
                    ((CnLaw.Syntax.NodeCompetition.Alternatives.named
                      ("art1.2.organization.all",
                        { title := "所有组织"
                          explanation := "不以在中国注册为主体条件。" })
                      ("art1.2.organization.china-registered",
                        { scope := { registrationIn := some stateNature.subject.id }
                          title := "在中国注册的组织"
                          explanation := "按行为时点核对在中国的登记。找不到该时点的依据不等于未注册；登记不直接决定管辖权。" }))
                    |>.withRecordedIdentity (·.2.scope) organizationCategory (fun _ (instant : Bool) =>
                      article1.retainedWindow.inForceAt
                        ⟨fun _ => article1.retainedWindow.begins⟩ instant))
                    , { firstProposal :=
                      prohibitUndermine.organizationInterpretations.first.2.proposal
                        secondProposal :=
                          prohibitUndermine.organizationInterpretations.second.2.proposal
                        distinction := "一个有据查明但未在中国注册的组织落入一般解释，不落入限缩解释。"
                        competition := by
                            exact node_competition% organizationInterpretations using
                              #[⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, (by
                                let identity : ObjectId := ⟨"test-organization"⟩
                                let basis := PropertyBasis.recorded prohibitUndermine.model.reading.source
                                let history : IdentityHistory Bool CnLaw.LawSource.SourceText :=
                                  ⟨[], [⟨identity, (), stateNature.subject.id, ⟨id⟩, basis, false⟩],
                                    [CnLaw.Objects.RelationClaims.existenceRecord
                                      ⟨"fixture.article1.organization-life"⟩ identity ⟨id⟩ basis true,
                                     CnLaw.Objects.RelationClaims.classificationRecord
                                      ⟨"fixture.article1.organization-classification"⟩
                                      CnLaw.Objects.RelationClaims.identitySystem identity
                                      organizationCategory ⟨id⟩ basis true]⟩
                                exact ⟨⟨identity, history⟩, true, true, false, rfl, rfl,
                                  rfl, rfl, by intro h; cases h⟩)⟩] } =>
                  prohibitUndermine.actorWord spelling "一种主体类别，不是某个具名组织。"
                    organizationCategory organizationInterpretations
                    [⟨"主体类别", "指禁令中的组织主体；是否要求中国登记由所选候选解释决定。"⟩]
            | CCONJ "或者"
              , { explanation := "连接「组织」与「个人」两个主体分支。"
                  value :=
                    (.term (prohibitUndermine.organizationCategory, prohibitUndermine.personCategory))
                  scopeFacets := [⟨"并列范围", "满足所选解释下的任一分支即可，不要求同时具备两类身份。"⟩] }
            | NOUN "个人" .conj export_term personTerm =>
                  model personCategory : ObjectId := stateNature.workerPersonKind =>
                  model personInterpretations :
                    (CnLaw.Syntax.NodeCompetition.Alternatives
                      (String × CnLaw.Syntax.ActorScopeReading)) :=
                    ((CnLaw.Syntax.NodeCompetition.Alternatives.named
                      ("art1.2.person.all",
                        { title := "所有个人"
                          explanation := "不要求中国国籍；也不单凭本款判断个案管辖。" })
                      ("art1.2.person.chinese-nationality",
                        { scope := { nationalityOf := some stateNature.subject.id }
                          title := "具有中国国籍的个人"
                          explanation := "按行为时点核对中国国籍。没有该时点的依据时保留条件，不按无国籍处理；候选未采纳。" }))
                    |>.withRecordedIdentity (·.2.scope) personCategory (fun _ (instant : Bool) =>
                      article1.retainedWindow.inForceAt
                        ⟨fun _ => article1.retainedWindow.begins⟩ instant))
                    , { firstProposal := prohibitUndermine.personInterpretations.first.2.proposal
                        secondProposal := prohibitUndermine.personInterpretations.second.2.proposal
                        distinction := "一个有据查明不具有中国国籍的个人落入一般解释，不落入限缩解释。"
                        competition := by
                            exact node_competition% personInterpretations using
                              #[⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, (by
                                let identity : ObjectId := ⟨"synthetic-person"⟩
                                let basis := PropertyBasis.recorded prohibitUndermine.model.reading.source
                                let history : IdentityHistory Bool CnLaw.LawSource.SourceText :=
                                  ⟨[⟨identity, (), stateNature.subject.id, ⟨id⟩, basis, false⟩], [],
                                    [CnLaw.Objects.RelationClaims.existenceRecord
                                      ⟨"fixture.article1.person-life"⟩ identity ⟨id⟩ basis true,
                                     CnLaw.Objects.RelationClaims.classificationRecord
                                      ⟨"fixture.article1.person-classification"⟩
                                      CnLaw.Objects.RelationClaims.identitySystem identity
                                      personCategory ⟨id⟩ basis true]⟩
                                exact ⟨⟨identity, history⟩, true, true, false, rfl, rfl,
                                  rfl, rfl, by intro h; cases h⟩)⟩] } =>
                  prohibitUndermine.actorWord spelling "与组织并列的主体类别。"
                    personCategory personInterpretations
                    [⟨"主体类别", "指禁令中的个人主体；是否要求中国国籍由所选候选解释决定。"⟩]
            , { description := "「组织或者个人」是「破坏」的主体范围。"
                formalization := fun node =>
                  model actorWord :=
                    (CnLaw.Syntax.actorScopeWord (Instant := Int)
                       prohibitUndermine.model.reading
                       { kind := .statutoryText
                         sourceTitle := "中华人民共和国宪法第1条第2款"
                         scopeNote := "此处仅据条文提出竞争读法，不作为有权解释。" }
                       (fun source facts =>
                         article1.sourceInForceAt facts.clock facts.instant source = true)
                       (fun facts =>
                         article1.retainedWindow.inForceAt facts.clock facts.instant ∧
                         facts.event = (fundamentalSystem.model.expected.owner.id,
                           prohibitUndermine.model.expected.action.id,
                           fundamentalSystem.model.expected.classification))) =>
                  model subjectDisjunction := CnLaw.Interpretation.NodeObservation.orKnown => node }
        -- AI 层级原文：动词短语｜破坏社会主义制度
        | VERB
          | VERB "破坏" export_term damageTerm =>
              model root_field action : (TemporalConcept ObjectId) :=
                ⟨⟨"cn.constitution.art1.damage"⟩, prohibitUndermine.reading.retained⟩ =>
                { explanation := "禁令所指的动作；按时点和法源查询解释，具体事实是否构成破坏须另核。"
                  scopeFacets := [⟨"动作范围", "只指禁令中的破坏动作，个案是否构成破坏另须核对。"⟩] }
          -- AI 层级原文：名词短语｜社会主义制度
          | NOUN
            | NOUN "社会主义" =>
                use_term stateNature.socialismTerm =>
                    ClauseTree.word
                      ⟨spelling, "classificationCriterion",
                        "复用本款首句的社会主义读法，不在末句另立标准。",
                        (.temporalConcept stateNature.ideology),
                          [⟨"概念范围", "未另选时沿用第一款的限定；客体仍须按本款的制度归类核对。"⟩], []⟩
            | NOUN "制度" =>
                model systemHead : ObjectId := ⟨"cn.constitution.art1.systemCategory"⟩ =>
                  { explanation := "是受保护的制度类别；只有款首所选解释核对这一制度是否属于社会主义。" }
            , { description := "「社会主义制度」直接复用款首术语及其解释；本句只确定它是「破坏」的宾语。"
                model := some ``prohibitUndermine.systemReading
                formalization := fun node =>
                  use_term fundamentalSystem.socialistSystemTerm as systemReading =>
                  model applicableSystemReading :=
                    (fun (kind : ObjectId) (requested : Option Lean.Name) =>
                      if kind == prohibitUndermine.systemHead then systemReading requested else none) => node }
          , { description := "「破坏」及其宾语构成被禁止的行为；不在这一层判定什么实际行为构成破坏。" }
        , { description := "「任何组织或者个人」是「破坏」的主语；整个从句是「禁止」的内容。" }
      , { description := "「禁止」作用于其后的行为描述，不是在枚举两类主体的处罚。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.ConstitutionArticle1Checks
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Syntax
open CnLaw.Objects (ObjectId PersonId TemporalObjectRelation)
open CnLaw.TemporalValidity (Day)

private def nature := "中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。"
private def system := "社会主义制度是中华人民共和国的根本制度。"
private def feature := "中国共产党领导是中国特色社会主义最本质的特征。"
private def ban := "禁止任何组织或者个人破坏社会主义制度。"

private def rows := article1.reviewProjection.sentences

#guard rows.length == 19

#guard (⟨"property.degree"⟩ : ObjectId).under ⟨"property"⟩
#guard !(⟨"property.degree"⟩ : ObjectId).under ⟨"prop"⟩
#guard (⟨"property.01"⟩ : ObjectId).path? == some (Lean.Name.str `property "01")
#guard decide ((⟨"property.01"⟩ : ObjectId) ≠ ⟨"property.1"⟩)
#guard ["", ".degree", "degree.", "property..degree", "行政.集体", "cn-prc", "property.01"].all
  (fun key => (⟨key⟩ : ObjectId).key == key)
#guard !(⟨"property..degree"⟩ : ObjectId).under ⟨"property"⟩
#guard (⟨"property..degree"⟩ : ObjectId).path?.isNone
#guard stateNature.subject.id.key == "cn-prc"

-- Direct word values are available to review and to terminology consumers.
example : stateNature.prcTerm.exportedModel.value.id = ⟨"cn-prc"⟩ := rfl
example : fundamentalSystem.owner.id = ⟨"cn-prc"⟩ := rfl

#guard ["中华人民共和国", "人"].all fun text =>
  stateNature.syntax.components.any fun component =>
    component.text == text && match component.value with
    | .term _ => true
    | _ => false

#guard fundamentalSystem.syntax.components.any fun component =>
  component.text == "是" && match component.value with
  | .termWithExamples _ examples => !examples.isEmpty
  | _ => false

#guard (fundamentalSystem.socialismInterpretations.selected? none).map Terminology.Candidate.key ==
    some `article1SocialismFromFirst

example : prohibitUndermine.systemReading none =
    (fundamentalSystem.socialismInterpretations.selected? none).map
      (fun candidate => candidate.interpret fundamentalSystem.model.reading) := rfl

example : prohibitUndermine.systemReading (some `article1SocialismAtDate) =
    some (fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading) := rfl

#guard (prohibitUndermine.systemReading (some `notDeclared)).isNone

example : fundamentalSystem.classificationRef.field.name =
    ``fundamentalSystem.model.Shape.classification := rfl

private def classificationReference := fundamentalSystem.classificationRef
private def systemRows := rows.filter (·.source.quotation == system)

#guard systemRows.length == 6 && systemRows.all fun row =>
  (classificationReference.resolve? row.source).any fun use =>
    use.target == row.source && use.value == fundamentalSystem.classification

-- Put the declaration on the other occurrence of the same word.
private def misplacedClassification : ClauseTree LegalModel.ReviewTypeBinding :=
  RoseTree.map (fun label => match label with
  | .terminal category token =>
    if category.anchor.any (·.slot == `classification) then
      .terminal { category with fields := [] } token
    else if token.text == "制度" then
      .terminal { category with fields := [classificationReference.field.name] } token
    else label
  | _ => label) fundamentalSystem.syntax

#guard
  let field := classificationReference.field
  let wrong := misplacedClassification.bindField ⟨`classification, .nominal⟩ field
    fundamentalSystem.model classificationReference.targets
  ClauseTree.grammar misplacedClassification == ClauseTree.grammar fundamentalSystem.syntax &&
    (misplacedClassification.values.filter (fun label => label.cat.fields.contains field.name)).length == 1 &&
    systemRows.all fun row => (wrong.resolve? row.source).isNone

-- Six actual projections. The common root keys carry unchanged clauses.
-- The new sentence needs its own mark even though the paragraph survives.
private def succession (a b : String) (changes : List ClauseLineage) :=
  ClauseLineage.complete [article1.reviewProjection] ⟨"cn_01_001", a⟩ ⟨"cn_01_001", b⟩ changes

#guard [("1982-12-04", "1988-04-12"), ("1988-04-12", "1993-03-29"),
    ("1993-03-29", "1999-03-15"), ("1999-03-15", "2004-03-14")].all
  fun (a, b) => succession a b []
#guard succession "2004-03-14" "2018-03-11" []
#guard (rows.filter (·.inserted)).map (·.source.quotation) == [feature]
#guard !succession "2004-03-14" "2018-03-11" [.inserted (1, `partyLeadership)]
#guard !ClauseLineage.complete [⟨rows.map fun row => { row with inserted := false }⟩]
  ⟨"cn_01_001", "2004-03-14"⟩ ⟨"cn_01_001", "2018-03-11"⟩ []

#guard ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14",
    "2018-03-11"].all fun edition =>
  let sentences := rows.filter (·.source.provision.edition == edition)
  sentences.map (·.source.quotation) ==
    [nature, system] ++ (if edition == "2018-03-11" then [feature] else []) ++ [ban]

-- Check immediate parents, including the two different levels of coordination.
private def children (row : SentenceProjection) (parent : String) (expected : List String) :=
  let parts := row.tree.constituentSpans
  let slice := fun (span : Nat × Nat) =>
    ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
  parts.any fun p => p.phrase && slice p.span == parent &&
    ((parts.filter (·.parent == some p.id)).map fun c => slice c.span) == expected

#guard rows.all fun row =>
  String.join row.tree.tokens == row.source.quotation &&
  (let q := row.source.quotation
   if q == nature then
      children row "工农联盟" ["工农", "联盟"] && children row "工农" ["工", "农"] &&
      children row "工人阶级领导的、以工农联盟为基础的人民民主专政"
        ["工人阶级领导的、以工农联盟为基础的", "人民民主专政"] &&
      children row "工人阶级领导的、以工农联盟为基础的" ["工人阶级领导的", "、", "以工农联盟为基础的"]
   else if q == system then children row "中华人民共和国的根本制度" ["中华人民共和国的", "根本制度"]
   else if q == feature then children row "最本质的特征" ["最本质的", "特征"]
   else children row "禁止任何组织或者个人破坏社会主义制度" ["禁止", "任何组织或者个人破坏社会主义制度"] &&
      children row "任何组织或者个人" ["任何", "组织或者个人"] &&
      children row "组织或者个人" ["组织", "或者", "个人"])

-- A correct declaration can still be attached to the wrong word.
example : ((stateNature.components.filter fun word =>
    ["阶级", "联盟"].contains word.text).map (·.value)) =
    [.term stateNature.workerClassHead, .term stateNature.allianceHead] := rfl

example (t : Type) :
    (stateNature.model t).expected.allianceComposition.subject =
      (stateNature.foundationRef.project t).2.id := rfl
example : stateNature.allianceComposition.previous.right = stateNature.workerStatus := rfl
example : stateNature.allianceComposition.next.right = stateNature.peasantStatus := rfl
example : stateNature.workerStatus ≠ stateNature.peasantStatus := by decide

-- Classification and admissibility use the declared system and the proper subject.
example (evidence : RelationClaims.EvidenceAt Bool) :
    stateNature.workerClassKind Bool evidence =
      (evidence.classificationAt CnLaw.Objects.RelationClaims.identitySystem
        (stateNature.workers Bool).id stateNature.workerClassHead = some true) := rfl

example (evidence : RelationClaims.EvidenceAt Bool) (object : ObjectId) :
    stateNature.workerClassAdmissibility Bool evidence object =
      (stateNature.workerClassRelation Bool evidence object →
        evidence.classificationAt CnLaw.Objects.RelationClaims.identitySystem
          object stateNature.workerPersonKind = some true) := rfl

-- Classification, worker status and group membership use the same instant.
open scoped CnLaw.Syntax.RelationClaims in
example (atInstant : RelationClaims.EvidenceAt Bool) (object : ObjectId) :
    stateNature.workerClassLiteral Bool atInstant object =
      ((atInstant.classificationAt CnLaw.Objects.RelationClaims.identitySystem
          object stateNature.workerPersonKind = some true) →
       (atInstant ⊩[stateNature.workerStatus] [(⟨"role.holder"⟩, object)]) →
       (atInstant ⊩[⟨"relation.membership"⟩]
        [(⟨"role.member"⟩, object), (⟨"role.group"⟩, (stateNature.workers Bool).id)])) := rfl

-- No relation meaning, or more than one selected meaning, leaves the answer unknown.
#guard
  let object : ObjectId := ⟨"fixture.worker"⟩
  let kind : ObjectId := ⟨"relation.classification"⟩
  let holder : ObjectId := ⟨"role.subject"⟩
  let reading := (stateNature.model Day).reading
  let recordId : ObjectId := ⟨"fixture.classification"⟩
  let observed : TemporalObjectRelation Bool ObjectId (Option ObjectId) ObjectId ObjectId Bool LawSource.SourceText :=
    ⟨fun role => if role == holder then some object else none,
      ⟨recordId, [], [⟨recordId, kind, true, ⟨id⟩, .recorded reading.source⟩]⟩⟩
  let evidence : RelationClaims.EvidenceAt Bool := ⟨true, [⟨kind, [reading], []⟩], [observed], fun _ i => i⟩
  evidence.answer kind [(holder, object)] == some true &&
    ({ evidence with instant := false }).answer kind [(holder, object)] == none &&
    ({ evidence with definitions := [] }).answer kind [(holder, object)] == none &&
    ({ evidence with definitions := [⟨kind, [reading, reading], []⟩] }).answer kind [(holder, object)] == none &&
    evidence.answer kind [(holder, ⟨"fixture.other"⟩)] == none

-- Worker evidence belongs to one person, identity and instant.
#guard
  let worker : ObjectId := ⟨"fixture.identity.worker"⟩
  let other : ObjectId := ⟨"fixture.identity.other"⟩
  let holder : ObjectId := ⟨"role.holder"⟩
  let source := (stateNature.model Day).reading.source
  let id : ObjectId := ⟨"fixture.relation.identity"⟩
  let record (value : Bool) : TemporalObjectRelation Bool ObjectId (Option ObjectId)
      ObjectId ObjectId Bool CnLaw.LawSource.SourceText :=
    ⟨fun role => if role == holder then some worker else none,
      ⟨id, [], [⟨id, stateNature.workerStatus, value, ⟨fun instant => instant⟩, .recorded source⟩]⟩⟩
  let answer := TemporalObjectRelation.uniqueAttributeAtFor [record true]
  answer [(holder, worker)] (fun _ _ => true) stateNature.workerStatus true == some true &&
    answer [(holder, worker)] (fun _ _ => true) stateNature.workerStatus false == none &&
    answer [(holder, other)] (fun _ _ => true) stateNature.workerStatus true == none &&
    answer [(holder, worker)] (fun _ _ => true) stateNature.peasantStatus true == none &&
    TemporalObjectRelation.uniqueAttributeAtFor [record true, record false]
      [(holder, worker)] (fun _ _ => true) stateNature.workerStatus true == none

-- Test the named relations at their actual source windows and endpoints.
#guard
  let before := 19821203
  let after := 19821204
  let relation := stateNature.foundationRelation Day CnLaw.TemporalValidity.dateClock
  let answer := CnLaw.LegalModel.TemporalRelation.uniqueTruthAt [relation] (fun _ _ => true)
  answer stateNature.regime.id relation.kind (stateNature.alliance Day).id before == none &&
    answer stateNature.regime.id relation.kind (stateNature.alliance Day).id after == some true &&
    answer (stateNature.alliance Day).id relation.kind stateNature.regime.id after == none

#guard
  let clock := CnLaw.TemporalValidity.dateClock
  let roles := [
    (⟨"role.subject"⟩, partyLeadership.featureSubject),
    (⟨"role.actor"⟩, partyLeadership.party.id),
    (⟨"role.action"⟩, partyLeadership.leading.id)]
  let degree := partyLeadership.featureDegree Day clock
  degree roles (fun _ _ => true) 20180310 == none &&
    degree roles.reverse (fun _ _ => true) 20180311 == some partyLeadership.degree &&
    degree roles (fun _ _ => false) 20180311 == none &&
    degree [(⟨"role.actor"⟩, stateNature.subject.id)]
      (fun _ _ => true) 20180311 == none &&
    degree (roles ++ [(⟨"role.unsupported"⟩, stateNature.subject.id)])
      (fun _ _ => true) 20180311 == none

#guard
  let object : ObjectId := ⟨"fixture-system"⟩
  let other : ObjectId := ⟨"other-system"⟩
  let clock := CnLaw.TemporalValidity.dateClock
  let source := fundamentalSystem.model.reading.source
  let record : CnLaw.LegalModel.TemporalRelation Day ObjectId ObjectId ObjectId :=
    ⟨object, fundamentalSystem.role, fundamentalSystem.owner.id,
      ⟨fun day => day == 20180311⟩, .recorded source, true⟩
  let answer := fundamentalSystem.roleAt Day clock [record] (fun _ _ => true)
  answer object 20180311 == some true && answer other 20180311 == none &&
    answer object 20180312 == none &&
    fundamentalSystem.roleAt Day clock [] (fun _ _ => true) object 20180311 == none
example (t : Type) : (stateNature.foundationRef.project t).1 =
    (stateNature.leadershipRef.project t).2.2.id := rfl
example (t : Type) : (stateNature.foundationRef.project t).1 = stateNature.regime.id := rfl
example : prohibitUndermine.model.expected.modality = .prohibition := rfl
example : prohibitUndermine.model.expected.subjectQuantifier = .universal := rfl
example : partyLeadership.leading.id ≠ stateNature.leading.id := by decide

-- The article's restricted identity readings use different relations. These
-- synthetic records test evidence handling, not registration or citizenship law.
open CnLaw.Organization CnLaw.Objects CnLaw.Semantics.Shared.LegalIdentityRelations

private def sampleActor : ObjectId := ⟨"test-actor"⟩

private def identityAnswer (organization restricted : Bool) (recorded : Option Bool)
    (accepted current : Bool) : Option Bool :=
  let org := prohibitUndermine.organizationInterpretations
  let person := prohibitUndermine.personInterpretations
  let scope := if organization then (if restricted then org.second else org.first).2.scope
    else (if restricted then person.second else person.first).2.scope
  let source := prohibitUndermine.model.reading.source
  let orgCategory := prohibitUndermine.organizationCategory
  let personCategory := prohibitUndermine.personCategory
  let classification := CnLaw.Objects.RelationClaims.classificationRecord
    (system := CnLaw.Objects.RelationClaims.identitySystem)
  let basis := CnLaw.LegalModel.PropertyBasis.recorded source
  let history : IdentityHistory Bool LawSource.SourceText :=
    ⟨recorded.toList.map fun answer =>
        ⟨sampleActor, (), stateNature.subject.id, ⟨fun _ => true⟩, basis, !answer⟩,
     recorded.toList.map fun answer =>
        ⟨sampleActor, (), stateNature.subject.id, ⟨fun _ => true⟩, basis, answer⟩,
     [CnLaw.Objects.RelationClaims.existenceRecord
        ⟨"fixture.article1.actor-life"⟩ sampleActor ⟨fun _ => true⟩ basis true,
      classification ⟨"fixture.article1.is-organization"⟩ sampleActor orgCategory ⟨id⟩ basis true,
      classification ⟨"fixture.article1.is-organization"⟩ sampleActor orgCategory ⟨not⟩ basis false,
      classification ⟨"fixture.article1.is-person"⟩ sampleActor personCategory ⟨id⟩ basis false,
      classification ⟨"fixture.article1.is-person"⟩ sampleActor personCategory ⟨not⟩ basis true]⟩
  let facts : DatedActorObservation Bool Unit LawSource.SourceText :=
    ⟨sampleActor, (), current, ⟨fun _ => 20180311⟩, history, fun _ _ => accepted⟩
  match facts.condition scope (if organization then orgCategory else personCategory) with
  | .established => some true
  | .excluded => some false
  | .requires _ => none

#guard [true, false].all fun organization =>
  [some true, some false, none].all fun recorded =>
    [true, false].all fun accepted =>
      [true, false].all fun current =>
        identityAnswer organization false recorded accepted current ==
          (if accepted then some (current == organization) else none) &&
        identityAnswer organization true recorded accepted current ==
          (if !accepted then none
           else if current != organization then some false
           else recorded.map (fun value => if organization then value else !value))


-- Independent 2018 snapshot. Source alignment alone cannot satisfy these checks.
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
private def snapshot : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", CnLawNational.N.Constitution.S001.items, []⟩
private def compiled : List CompiledArticle := normverify_compiled_articles
private def modalities : List CompiledModality := normverify_modalities
private def results (base : Snapshot) (values : List CompiledModality) :=
  (compareArticle base compiled values).map Prod.snd

#guard results snapshot modalities == List.replicate 4 .agrees
#guard results snapshot [] == List.replicate 4 .unavailable
#guard results snapshot (modalities ++ modalities) == List.replicate 4 .unavailable
#guard results { snapshot with edition := "2004-03-14" } modalities == List.replicate 3 .unavailable
#guard results snapshot (modalities.map fun m =>
  if m.sentence == (``stateNature.modality).getPrefix then { m with effect := .power } else m) ==
  [.differs, .agrees, .agrees, .agrees]
private def wrongActor : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 1 then
        { item with rules := item.rules.map fun rule => { rule with who := rule.what } }
      else item }
#guard results wrongActor modalities == List.replicate 4 .differs
private def doubled : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 1 then { item with rules := item.rules ++ item.rules }
      else item }
#guard results doubled modalities == List.replicate 4 .unavailable

end CnLaw.ConstitutionArticle1Checks
CNLAW-END-TESTS -/
