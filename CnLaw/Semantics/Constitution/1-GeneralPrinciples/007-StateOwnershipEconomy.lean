import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：国有经济的地位与保障

1993 年以「国有经济」替换两处「国营经济」，同时把首句关于全民所有制经济
的说明由系词结构改为「即」引导的同位说明。分别记录字面、说明方式与主导地位，
不从改字直接推出国有和国营在全部法律中等义或相斥。
-/
namespace CnLaw.Semantics.Constitution.StateOwnershipEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article7
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国营经济是社会主义全民所有制经济，是国民经济中的主导力量。
  | S economicRole source 7 "1"
      ({ conclusion := "以版内表述说明全民所有制属性及其在国民经济中的主导地位。",
         scopeNote := "不推断国营、国有的跨法同义或主体资产的实际归属。",
         value := do
           let [subject, head] := operated ++ owned | none
           let [mode] := copula ++ apposition | none
           guard (head == ownershipEconomyHead && allPeopleHolder == publicOwnershipFoundation.allPeopleOwner &&
             socialist == stateNature.ideology && nationalScope == stateNature.subject.id)
           guard (scopedForce.property.2 == leadingCharacter)
           let relation := withinEconomy scopedForce.subject scopedForce.property.1 leadershipLink
           return (subject, mode, ownership, (relation.subject, relation.property.1, relation.property.2)) })
    -- AI 层级原文：名词短语｜国营经济
    | NOUN through .amended1988 collect_selected operated export_term stateRunEconomyTerm
      | NOUN "国营" =>
          model stateRun : ObjectId := ⟨"cn.constitution.art7.stateRunEconomy"⟩ =>
            { explanation := "旧版表述。「营」是字面上的经营表述，不能直接推出具体经营者或资产归属。",
              value := .term stateRun }
      | NOUN "经济" =>
          model stateRunEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain =>
            { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term stateRunEconomyHead }
    -- AI 层级原文：名词短语｜国有经济
    | NOUN retained_from .amended1993 collect_selected owned export_term stateOwnedEconomyTerm
      | NOUN "国有" =>
          model stateOwned : ObjectId := ⟨"cn.constitution.art7.stateOwnedEconomy"⟩ =>
            { explanation := "改文后使用所有关系的表述，不单凭本词推断具体运营方式。",
              value := .term stateOwned }
      | NOUN "经济" =>
          model stateOwnedEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain =>
              { explanation := "沿用经济领域的范围，国有是本版所有制表述。",
                value := .term stateOwnedEconomyHead }
    -- AI 层级原文：动词短语｜是社会主义全民所有制经济
    | VERB
      -- AI 层级原文：动词短语｜是
      | VERB through .amended1988 collect_selected copula
        | AUX "是" =>
            model equality : ObjectId := ⟨"cn.constitution.art7.ownershipIsPredicated"⟩ =>
              { explanation := "旧版以系词「是」说明全民所有制经济的属性。",
                value := .term equality }
      -- AI 层级原文：动词短语｜，即
      | VERB retained_from .amended1993 collect_selected apposition
        | PUNCT "，"
        | ADV "即" =>
            model explanation : ObjectId := ⟨"cn.constitution.art7.ownershipApposition"⟩ =>
              { explanation := "「即」引出对国有经济的同位说明，后一句法主干仍是「是……主导力量」。",
                value := .term explanation }
      -- AI 层级原文：名词短语｜社会主义全民所有制经济
      | NOUN
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm =>
              model socialist : ObjectId := stateNature.ideology =>
                { explanation := "限定版内所说的全民所有制经济，不推断存量资产的归属。"
                  value := .term socialist }
        -- AI 层级原文：名词短语·修饰｜全民所有制
        | NOUN .adjunction
          | NOUN "全民" =>
              model allPeopleHolder : ObjectId := publicOwnershipFoundation.allPeopleOwner =>
                  { explanation := "复用第六条对全民归属的表达，不确认个人持有份额。",
                    value := .term allPeopleHolder }
          | NOUN "所有制" =>
              model ownership : ObjectId := publicOwnershipFoundation.ownershipByAll =>
                { explanation := "沿用第六条全民所有制概念；此处限定所说明的经济。",
                  value := .term ownership }
          , { formalization := fun node => use_term publicOwnershipFoundation.ownershipByAllTerm => node }
        | NOUN "经济" =>
            model ownershipEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "经济是被说明其所有制的对象，不替换前面的主体。",
                  value := .term ownershipEconomyHead }
      , { formalization := fun node =>
          if (economicRole.explanationAtNode node).join.isSome then
            (ClauseTree.nativePhrase .NOUN .projection node.children).withDependency .appos
          else node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜是国民经济中的主导力量
    | VERB
      | AUX "是" =>
          model leadershipLink : ObjectId := ⟨"cn.constitution.art7.hasLeadingRole"⟩ =>
              { explanation := "第二个「是」表达在国民经济中的主导地位，不是前面的所有制说明。"
                value := .term leadershipLink }
      -- AI 层级原文：名词短语｜国民经济中的主导力量
      | NOUN bind_selected scopedForce := (scopeLink context (leading, leadingCharacter))
        -- AI 层级原文：介词短语·修饰｜国民经济中的
        | ADP .adjunction
          -- AI 层级原文：名词短语｜国民经济
          | NOUN export_term nationalEconomyTerm
            | NOUN "国民" =>
                model nationalScope : ObjectId := stateNature.subject.id =>
                    { explanation := "限定为全国层面的经济范围，不取作一个行业或具名经济组织。",
                      value := .term nationalScope }
            | NOUN "经济" =>
                model context : ObjectId := ⟨"cn.constitution.art7.nationalEconomy"⟩ =>
                  { explanation := "主导地位的整体范围，不等同为某单个行业或单位。",
                    value := .term context }
          | ADP "中" =>
              model withinEconomy :
                (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                (fun scope character predicate => ⟨scope, (character, predicate)⟩) =>
                  { explanation := "主导地位在国民经济范围内成立，不改换为经济体自身或特定行业。",
                    value := .term withinEconomy }
          | PART "的" =>
              model scopeLink :
                (ObjectId → ObjectId × ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "把国民经济这一范围接到整个主导力量短语。", value := .term scopeLink }
        -- AI 层级原文：名词短语｜主导力量
        | NOUN
          | ADJ "主导" =>
              model leadingCharacter : ObjectId := ⟨"cn.constitution.art7.leadingCharacter"⟩ =>
                  { explanation := "「主导」限定地位，不是唯一或排他的力量。",
                    value := .term leadingCharacter }
          | NOUN "力量" =>
              model leading : ObjectId := ⟨"cn.constitution.art7.leadingForce"⟩ =>
                { explanation := "规定主导地位；未给出持股比例、市场份额或排他条件。",
                  value := .term leading }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障国营经济的巩固和发展。
  | S protectEconomy source 7 "1"
      ({ conclusion := "国家保障当版所指经济的巩固及发展。",
         scopeNote := "保障义务不指派具体机关或措施。",
         value := do
           let [subject, head] := operated ++ owned | none
           guard (head == publicOwnershipFoundation.economicDomain)
           let aspects := protectedAspects subject both.1 both.2
           return (state, aspects.subject, (aspects.property, guarantee)) })
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "国家承担保障义务，不指定个案承担机构。", value := .term state }
    -- AI 层级原文：动词短语｜保障国营经济的巩固和发展
    | VERB
      | VERB "保障" =>
          model guarantee : NKind := .duty =>
              { explanation := "国家的保障义务，覆盖巩固和发展；不指定具体机关或措施。"
                value := .term guarantee }
      -- AI 层级原文：名词短语｜国营经济的巩固和发展
      | NOUN
        -- AI 层级原文：名词短语·修饰｜国营经济的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜国营经济
          | NOUN through .amended1988 collect_selected operated
            | NOUN "国营" =>
                model stateRun : ObjectId := economicRole.stateRun =>
                  { explanation := "沿用前句旧版表述。", value := .term stateRun }
            | NOUN "经济" =>
                model securedRunEconomyHead : ObjectId := economicRole.stateRunEconomyHead =>
                  { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term securedRunEconomyHead }
            , { formalization := fun node => use_term economicRole.stateRunEconomyTerm => node }
          -- AI 层级原文：名词短语｜国有经济
          | NOUN retained_from .amended1993 collect_selected owned
            | NOUN "国有" =>
                model stateOwned : ObjectId := economicRole.stateOwned =>
                  { explanation := "沿用前句改文后的表述。", value := .term stateOwned }
            | NOUN "经济" =>
                model securedOwnedEconomyHead : ObjectId := economicRole.stateOwnedEconomyHead =>
                  { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term securedOwnedEconomyHead }
            , { formalization := fun node => use_term economicRole.stateOwnedEconomyTerm => node }
          | PART "的" =>
              model protectedAspects :
                (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                (fun economy consolidation development => ⟨economy, [consolidation, development]⟩) =>
                  { explanation := "巩固和发展都属于当版所指经济，不仅限定巩固。",
                    value := .term protectedAspects }
        -- AI 层级原文：名词短语｜巩固和发展
        | NOUN bind_selected both := (aspectPair secure develop)
          | NOUN "巩固" =>
              model secure : ObjectId := ⟨"cn.constitution.art7.consolidation"⟩ =>
                { explanation := "保障的一个方面，不与「发展」等同。", value := .term secure }
          | CCONJ "和" =>
              model aspectPair : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                { explanation := "巩固与发展并列，同受保障。", value := .term aspectPair }
          | NOUN "发展" .conj =>
              model develop : ObjectId := ⟨"cn.constitution.art7.development"⟩ =>
                { explanation := "保障的另一方面，不预设政策路径或具体投资。",
                  value := .term develop }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateOwnershipEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateOwnershipEconomy

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article7.reviewProjection.sentences

#guard rows.length == 12
private def matchingModels (e : Edition) (subject linkage : CnLaw.Objects.ObjectId) : Bool :=
  (economicRole.modelAt e).any (fun m =>
    let (current, mode, ownership, (context, leading, leadershipLink)) := m.expected
    current == subject && mode == linkage &&
      ownership == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll &&
      context == economicRole.context && leading == economicRole.leading &&
      leadershipLink == economicRole.leadershipLink) &&
  (protectEconomy.modelAt e).any (fun m => m.expected.2.1 == subject &&
    m.expected.2.2 == ([protectEconomy.secure, protectEconomy.develop], .duty))

#guard [Edition.enacted1982,.amended1988].all fun e =>
  matchingModels e economicRole.stateRun economicRole.equality
#guard [Edition.amended1993,.amended1999,.amended2004,.amended2018].all fun e =>
  matchingModels e economicRole.stateOwned economicRole.explanation
#guard !(matchingModels .amended1993 economicRole.stateRun economicRole.equality)
#guard !(matchingModels .amended1993 economicRole.stateRun economicRole.explanation)
#guard !(matchingModels .amended1993 economicRole.stateOwned economicRole.equality)
#guard protectEconomy.secure != protectEconomy.develop
#guard (ArticleSentence.atRetainedTreeWith? `wrongEdition editionFamily economicRole.retainedSyntax
  (fun _ => economicRole.readingAt .enacted1982) economicRole.retainedSource.evaluate .amended1993).isNone


private def oldSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1988-04-12" &&
  row.source.quotation.startsWith "国营经济")
private def newSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1993-03-29" &&
  row.source.quotation.startsWith "国有经济")

#guard oldSyntax.any fun row =>
  !(row.tree.children.any (·.value.cat.dependency == some .appos))
#guard newSyntax.any fun row =>
  (row.tree.children.filter (·.value.cat.dependency == some .appos)).length == 1

private def exportedAt (e : Edition) :=
  (economicRole.termOccurrencesAt e).filter (·.declaresTerm) |>.map (·.spelling)
#guard [Edition.enacted1982, .amended1988].all (fun e =>
  (exportedAt e).contains "国营经济" && !(exportedAt e).contains "国有经济")
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all (fun e =>
  (exportedAt e).contains "国有经济" && !(exportedAt e).contains "国营经济")
#guard editions.all (fun e => (exportedAt e).contains "国民经济")
#guard (economicRole.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.spelling == "全民所有制" &&
   e.term == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAllTerm)
#guard (protectEconomy.termOccurrencesAt .enacted1982).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateRunEconomyTerm)
#guard (protectEconomy.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateOwnedEconomyTerm)

-- The node that is active as the economic head must follow the printed version.
private def economyHeads (edition : Edition) (isOld : Bool) : Bool :=
  ((economicRole.retainedSyntax edition).join).any fun tree =>
    ((economicRole.stateRunEconomyHeadAtNode tree).join.isSome == isOld) &&
    ((economicRole.stateOwnedEconomyHeadAtNode tree).join.isSome == !isOld) &&
    ((economicRole.nationalScopeAtNode tree).join == some economicRole.nationalScope) &&
    ((economicRole.leadingCharacterAtNode tree).join == some economicRole.leadingCharacter) &&
    ((economicRole.allPeopleHolderAtNode tree).join == some
      CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.allPeopleOwner)

#guard [Edition.enacted1982, .amended1988].all fun edition => economyHeads edition true
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  economyHeads edition false

-- The two role functions are bound in, and recovered from, the selected wording.
#guard editions.all (fun edition =>
  ((economicRole.retainedSyntax edition).join).any (fun tree =>
    ((economicRole.withinEconomyAtNode tree).join).any fun scope =>
      let role := scope economicRole.context economicRole.leading economicRole.leadershipLink
      role.subject == economicRole.context && role.property == (economicRole.leading, economicRole.leadershipLink)) &&
  ((protectEconomy.retainedSyntax edition).join).any (fun tree =>
    ((protectEconomy.protectedAspectsAtNode tree).join).any fun link =>
      let ownKind := if edition == .enacted1982 || edition == .amended1988
        then economicRole.stateRun else economicRole.stateOwned
      let relation := link ownKind protectEconomy.secure protectEconomy.develop
      relation.subject == ownKind && relation.property == [protectEconomy.secure, protectEconomy.develop]))

-- The two predicates share one subject. Only the later printing makes
-- the ownership description an apposition. Both protected aspects are
-- governed by the same possessive phrase, never just the first word.
private def directParts (tree : Tree) (path : ChildPath) (expected : List String) : Bool :=
  (tree.atPath? path).any fun part => part.children.map (String.join ∘ Tree.tokens) == expected

private def beforeChange (e : Edition) := e == .enacted1982 || e == .amended1988

#guard editions.all fun edition =>
  let old := beforeChange edition
  let economy := if old then "国营经济" else "国有经济"
  (editionFamily.reference? edition).any fun ref =>
    match rows.filter (·.source.provision.edition == ref.key) with
    | [first, second] =>
      let t := first.tree
      let u := second.tree
      directParts t [] [economy, (if old then "是" else "，即") ++ "社会主义全民所有制经济",
        "，", "是国民经济中的主导力量", "。"] &&
      directParts t [1, 0] (if old then ["是"] else ["，", "即"]) &&
      (t.atPath? [1]).any (fun n => (n.value.cat.dependency == some .appos) == !old) &&
      directParts t [1, 1] ["社会主义", "全民所有制", "经济"] &&
      directParts t [3, 1] ["国民经济中的", "主导力量"] &&
      directParts u [] ["国家", "保障" ++ economy ++ "的巩固和发展", "。"] &&
      directParts u [1, 1] [economy ++ "的", "巩固和发展"] &&
      directParts u [1, 1, 1] ["巩固", "和", "发展"] &&
      (u.atPath? [1, 1, 1]).any (fun n => match n.value with
        | .phrase _ .projection => true
        | _ => false) &&
      (u.atPath? [1, 1, 1, 2]).any (·.value.cat.dependency == some .conj) &&
      (u.atPath? [1, 1, 0]).any (fun n => match n.value with
        | .phrase _ .adjunction => true
        | _ => false)
    | _ => false

#guard economicRole.stateRun == ⟨"cn.constitution.art7.stateRunEconomy"⟩ &&
  economicRole.stateOwned == ⟨"cn.constitution.art7.stateOwnedEconomy"⟩ &&
  economicRole.leadingCharacter == ⟨"cn.constitution.art7.leadingCharacter"⟩ &&
  economicRole.leading == ⟨"cn.constitution.art7.leadingForce"⟩ &&
  economicRole.context == ⟨"cn.constitution.art7.nationalEconomy"⟩ &&
  protectEconomy.secure == ⟨"cn.constitution.art7.consolidation"⟩ &&
  protectEconomy.develop == ⟨"cn.constitution.art7.development"⟩
#guard economicRole.stateRun != economicRole.stateOwned && economicRole.equality != economicRole.explanation
#guard editions.all fun e =>
  let term := if beforeChange e then economicRole.stateRunEconomyTerm else economicRole.stateOwnedEconomyTerm
  let refs := (protectEconomy.termOccurrencesAt e).filter (fun x =>
    x.term == economicRole.stateRunEconomyTerm || x.term == economicRole.stateOwnedEconomyTerm)
  refs.map (·.term) == [term] && refs.all (!·.declaresTerm) &&
    (protectEconomy.modelAt e).any fun m =>
      m.expected.1 == CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id &&
      m.expected.2.2.1 != [protectEconomy.develop, protectEconomy.secure]

#guard editions.all fun requested => editions.all fun supplied =>
  let same := beforeChange requested == beforeChange supplied
  ((economicRole.retainedSyntax supplied).join.any fun t =>
    (economicRole.retainedSource.evaluate requested t).isSome == same) &&
  ((protectEconomy.retainedSyntax supplied).join.any fun t =>
    (protectEconomy.retainedSource.evaluate requested t).isSome == same)

-- Omit the duty or duplicate a member while leaving the declared source intact.
#guard editions.all fun e =>
  ((protectEconomy.retainedSyntax e).join).any fun t =>
    let missing := t.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
      RoseTree.node label (children.filter fun child => !child.value.cat.anchor.any (·.slot == `guarantee))
    let doubled := RoseTree.node t.value (t.children ++ t.children)
    (protectEconomy.retainedSource.evaluate e missing).isNone &&
    (protectEconomy.retainedSource.evaluate e doubled).isNone

-- No fixed sentence anchors this article. Both sentences must independently
-- identify one printed article, including the earlier wording.
private def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 7, rows.filterMap fun row =>
    if row.legacyDeclarationKey == `economicRole then
      some (row.source.quotation, [([row.source.provision.edition], row.source.provision.paragraph)])
    else none)]⟩

private def located (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedNode.printedArticle? editionFamily archive editions economicRole.retainedSyntax

#guard located sentenceIndex == some (.ordinary 7)
#guard (located { sentenceIndex with rows := [] }).isNone
#guard (located { sentenceIndex with instrument := "wrong-law" }).isNone
#guard (sentenceIndex.rows.find? (·.1 == .ordinary 7)).any fun row =>
  (located { sentenceIndex with rows := (.ordinary 70, row.2) :: sentenceIndex.rows }).isNone

#guard editions.all fun e =>
  ((economicRole.retainedSyntax e).join).any (fun tree =>
    ((economicRole.scopeLinkAtNode tree).join).any fun link =>
      let bounded := link economicRole.context (economicRole.leading, economicRole.leadingCharacter)
      bounded.subject == economicRole.context &&
      bounded.property == (economicRole.leading, economicRole.leadingCharacter)) &&
  ((protectEconomy.retainedSyntax e).join).any (fun tree =>
    ((protectEconomy.aspectPairAtNode tree).join).any fun link =>
      link protectEconomy.secure protectEconomy.develop == (protectEconomy.secure, protectEconomy.develop))
CNLAW-END-TESTS -/
