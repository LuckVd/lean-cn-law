-- @audit-tag source-lineage
import CnLaw.Syntax.SentenceSource
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Syntax.Continuity
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Syntax.Article

open CnLaw CnLaw.LegalModel CnLaw.Syntax CnLaw.Semantics.Constitution


-- Address depth is independent of the names or number of legal subdivisions.
namespace NestedSourcePositions

formalized_article nested retained_from .amended2018 source 7 where
  | S phrase source "1"
      ({ conclusion := "层级回归。", scopeNote := "测试数据。", value := some () })
    | NOUN source 7 "1[1].2"
      | NOUN source 7 "1[1].2.3"
        | NOUN source 7 "1[1].2.3.4"
          | NOUN source 7 "1[1].2.3.4.5"
            | NOUN "甲"
    | PUNCT "。"

#guard (editionFamily.reference? .amended2018).any fun ref =>
  (nested.reviewProjection.findSource? ref (.ordinary 7) "1[1].2.3.4.5").any
    (·.quotation == "甲") &&
  (nested.reviewProjection.findSource? ref (.ordinary 7) "1[1].2.4.5").isNone

formalized_article skippedParent retained_from .amended2018 source 7 where
  | S phrase2 source "1"
      ({ conclusion := "层级回归。", scopeNote := "测试数据。", value := some () })
    | NOUN source 7 "1[1].2"
      | NOUN source 7 "1[1].2.3.4"
        | NOUN "甲"
    | PUNCT "。"

#guard skippedParent.reviewProjection.locatedSources?.isNone

end NestedSourcePositions

private def oldClause := "国家维护社会主义法制的统一和尊严。"
private def inserted := "中华人民共和国实行依法治国，建设社会主义法治国家。"
-- Minimal fixture for the compatibility string lookup.
private def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 5, [
    (oldClause, [(["1982-12-04", "1988-04-12", "1993-03-29"], "1"),
                 (["1999-03-15", "2004-03-14", "2018-03-11"], "2")]),
    (inserted, [(["1999-03-15", "2004-03-14", "2018-03-11"], "1")])
  ])]⟩

private def uniqueSentenceSource? := sentenceIndex.find?

private def source (edition : Edition) (quotation : String) :=
  (editionFamily.reference? edition).bind fun ref => uniqueSentenceSource? ref 5 quotation

#guard [Edition.enacted1982, .amended1988, .amended1993].all fun e =>
  (source e oldClause).any (·.provision.paragraph == "1") && (source e inserted).isNone
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  (source e oldClause).any (·.provision.paragraph == "2") &&
  (source e inserted).any (·.provision.paragraph == "1")
#guard (uniqueSentenceSource? ⟨"another-law", "2018-03-11"⟩ 5 oldClause).isNone
#guard (uniqueSentenceSource? ⟨"cn_01_001", "2018-03-11"⟩ 5 (oldClause ++ "。")).isNone
#guard (uniqueSentenceSource? ⟨"cn_01_001", "2018-03-11"⟩ 3
  "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。").isNone

-- An ambiguous archive cannot acquire a default printed location by row order.
private def duplicate2018 := { sentenceIndex with rows := sentenceIndex.rows ++
    [(CnLaw.ArticleId.ordinary 5, [(oldClause, [(["2018-03-11"], "999")])])] }
#guard (duplicate2018.find? ⟨"cn_01_001", "2018-03-11"⟩ 5 oldClause).isNone

-- The author entry requires archive data, not a custom callback.
example : True := by
  fail_if_success
    let _index : CnLaw.LawSource.PrintedSentenceIndex :=
      fun ref article quote => some (CnLaw.LawSource.SourceText.inEdition ref article "999" quote)
  trivial

private def model : LegalModel String :=
  ⟨{ source := editionFamily.source .enacted1982 5 "1" oldClause
     methods := [.literal], conclusion := "国家维护社会主义法制的统一和尊严。"
     scopeNote := "迁移法源定位不改已声明的价值。" },
   "same-model-value"⟩
private def byPrintedAddress : RetainedSource Edition ReviewTypeBinding String :=
  RetainedSource.atPrintedAddress editionFamily model (fun ref _ text => uniqueSentenceSource? ref 5 text)

#guard (byPrintedAddress.readingAt .enacted1982).any (·.source.provision.paragraph == "1")
#guard (byPrintedAddress.readingAt .amended2018).any (·.source.provision.paragraph == "2")
#guard (byPrintedAddress.evaluate .amended2018 (ClauseTree.writtenToken .NOUN "国家")) ==
  some model.expected

private def wrongArticle : RetainedSource Edition ReviewTypeBinding String :=
  RetainedSource.atPrintedAddress editionFamily model fun ref _ quote =>
    some (CnLaw.LawSource.SourceText.inEdition ref (.ordinary 6) "2" quote)
#guard (wrongArticle.readingAt .amended2018).isNone

-- This fixture checks the author entry and the index. The same export is
-- selectable at the actual printed position, without an alias at the old address.
formalized_article relocationIndexFixture retained_from .enacted1982 source 5 where
  | S sameWords source "1" retained_from .enacted1982 through .amended1993
      source "2" retained_from .amended1999
    | NOUN "国家"
    | VERB "维护"
    | NOUN export_term fixtureLegalSystem
      | NOUN "社会主义"
      | NOUN "法制" =>
          model root_field value : String := "unchanged-type-value" =>
            { explanation := "定位回归，不产生新的法律解释。", value := .term value }
    | PART "的"
    | NOUN "统一"
    | CCONJ "和"
    | NOUN "尊严"
    | PUNCT "。"

#guard sameWords.termEntries.length == 6
#guard sameWords.termEntries.all (fun entry => entry.term == sameWords.fixtureLegalSystem)
#guard (sameWords.termEntries.map (·.source.provision.paragraph)) == ["1", "1", "1", "2", "2", "2"]

private def wrongPrintedStart : RetainedSource Edition ReviewTypeBinding String :=
  RetainedSource.atPrintedAddress editionFamily model fun ref article quote =>
    some (CnLaw.LawSource.SourceText.inEdition ref article "2" quote)
#guard (wrongPrintedStart.readingAt .enacted1982).isNone

-- Synthetic archive only. Identical words in a different article do not
-- establish a link. An explicit retained link changes the printed number.
private def movedIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(5, [(oldClause, [(["1982-12-04", "1988-04-12", "1993-03-29",
      "1999-03-15", "2004-03-14"], "1")])]), (6, [(oldClause, [(["2018-03-11"], "3")])])]⟩
private def movedArchive : RetainedArchive :=
  ⟨movedIndex, [(5, "2018-03-11", 6)]⟩

private def linked (archive : RetainedArchive) : RetainedSource Edition ReviewTypeBinding String :=
  RetainedSource.atPrintedAddress editionFamily model archive.index.find? archive.renumberings

#guard ((linked movedIndex).readingAt .amended2018).isNone
#guard ((linked movedArchive).readingAt .amended2018).any fun r =>
  decide (r.source = editionFamily.source .amended2018 6 "3" oldClause)
#guard [[(5, "2018-03-11", 6), (5, "2018-03-11", 6)], [(5, "2018-03-11", 7)],
    [(5, "2004-03-14", 6)], [(4, "2018-03-11", 6)]].all fun links =>
  ((linked ⟨movedIndex, links⟩).readingAt .amended2018).isNone

formalized_article renumberedFixture retained_from .enacted1982
  source 5 retained_from .enacted1982 through .amended2004
  source 6 retained_from .amended2018 where
  | S renumberedWords source "1" retained_from .enacted1982 through .amended2004
      source "3" retained_from .amended2018
    | NOUN "国家"
    | VERB "维护"
    | NOUN export_term renumberedTerm
      | NOUN "社会主义"
      | NOUN "法制" =>
          model root_field value : String := "unchanged-type-value" =>
            { explanation := "定位回归，不产生新的法律解释。", value := .term value }
    | PART "的"
    | NOUN "统一"
    | CCONJ "和"
    | NOUN "尊严"
    | PUNCT "。"

#guard (renumberedWords.modelAt .enacted1982).map (·.expected.value) ==
  (renumberedWords.modelAt .amended2018).map (·.expected.value)
#guard (renumberedWords.modelAt .amended2018).any fun m =>
  m.expected.value == "unchanged-type-value" &&
  decide (m.reading.source = editionFamily.source .amended2018 6 "3" oldClause)
#guard (editionFamily.reference? .enacted1982).any fun ref =>
  (renumberedFixture.reviewProjection.findSource? ref (.ordinary 5) "").any
    (·.quotation == oldClause)
#guard (editionFamily.reference? .amended2018).any fun ref =>
  (renumberedFixture.reviewProjection.findSource? ref (.ordinary 6) "").any
    (·.quotation == oldClause) &&
  (renumberedFixture.reviewProjection.findSource? ref (.ordinary 6) "3[1]").any
    (·.quotation == oldClause) &&
  (renumberedFixture.reviewProjection.findSource? ref (.ordinary 5) "3[1]").isNone

#guard renumberedWords.termEntries.length == 6
#guard (Terminology.lookup renumberedWords.termEntries "社会主义法制").map
  (fun (entry, _) => entry.recordedWindows.length) == [6]

private def transition := Article.compareFragmentAcross? renumberedFixture
  `renumberedWords .enacted1982 .amended2018 [] []

#guard transition.any fun item =>
  item.syntaxChange.sameWording && item.syntaxChange.sameShape &&
    item.syntaxChange.priorSource.provision.article == 5 &&
    item.syntaxChange.nextSource.provision.article == 6
-- No implicit correspondence for two unlinked trees or duplicate clause keys.
#guard match (renumberedFixture .enacted1982).head?, (renumberedFixture .amended2018).head? with
  | some first, some last => (first.tree.compareFragment? last.tree [] []).isNone
  | _, _ => false
#guard (Article.compareFragmentAcross? (fun e => renumberedFixture e ++ renumberedFixture e)
  `renumberedWords .enacted1982 .amended2018 [] []).isNone

private def moving : ClauseAddress := (5, `renumberedWords)
private def moved : ClauseAddress := (6, `renumberedWords)
private def checkLinks (ps : List ArticleProjection) :=
  ClauseLineage.complete ps ⟨"cn_01_001", "1982-12-04"⟩ ⟨"cn_01_001", "2018-03-11"⟩
private def oneMove := checkLinks [renumberedFixture.reviewProjection]
#guard oneMove [.retained moving moved]
#guard !oneMove []
#guard !oneMove [.retained moved moving]
#guard !oneMove [.retained moving moved, .inserted moved]

-- A second clause exists on just one side of each synthetic event.
private def extra (edition : String) : ArticleProjection :=
  ⟨relocationIndexFixture.reviewProjection.sentences.filter
    (·.source.provision.edition == edition)⟩
private def extraKey : ClauseAddress := (5, `sameWords)
private def division := checkLinks [renumberedFixture.reviewProjection, extra "2018-03-11"]
private def merger := checkLinks [renumberedFixture.reviewProjection, extra "1982-12-04"]
#guard division [.split moving moved extraKey]
#guard merger [.merged moving extraKey moved]
#guard !division [.retained moving moved]
#guard !merger [.retained moving moved]
#guard !division [.split moving moved moved]
#guard !merger [.merged moving moving moved]

#guard !ClauseLineage.complete [renumberedFixture.reviewProjection]
  ⟨"cn_01_001", "missing"⟩ ⟨"cn_01_001", "2018-03-11"⟩ [.inserted moved]
#guard !checkLinks [renumberedFixture.reviewProjection, renumberedFixture.reviewProjection]
  [.retained moving moved]
#guard !oneMove [.retained moving moved, .removed moving]

-- Synthetic geometry, not a statement about any constitutional amendment.
private def earlierSide : LineageSide :=
  ⟨⟨"cn_01_001", "1982-12-04"⟩, some [editionFamily.source .enacted1982 5 "1" oldClause],
    [renumberedFixture.reviewProjection]⟩
private def laterSide : LineageSide :=
  ⟨⟨"cn_01_001", "2018-03-11"⟩, some [editionFamily.source .amended2018 6 "3" oldClause],
    [renumberedFixture.reviewProjection]⟩
private def oldNode (path : ChildPath := []) : LineageNode := ⟨5, `renumberedWords, path⟩
private def newNode (path : ChildPath := []) : LineageNode := ⟨6, `renumberedWords, path⟩

private def changeNumber : LineagePlan :=
  ⟨earlierSide, laterSide, [.retained (oldNode []) (newNode [])]⟩
#guard changeNumber.complete

private def absentBefore : LineageSide := { earlierSide with archive := some [], projections := [] }
private def absentAfter : LineageSide := { laterSide with archive := some [], projections := [] }

private def addedArticle : LineagePlan :=
  ⟨absentBefore, laterSide, [.inserted (newNode [])]⟩
#guard addedArticle.complete
private def deletedArticle : LineagePlan :=
  ⟨earlierSide, absentAfter, [.removed (oldNode [])]⟩
#guard deletedArticle.complete

formalized_article secondOrigin retained_from .enacted1982 through .amended1993 where
  | S secondSentence source 7 "1"
    | NOUN "甲" =>
        model root_field label : String := "甲" =>
          { explanation := "合并测试的另一个来源。", value := .term label }
    | PUNCT "。"

private def twoOld : LineageSide :=
  { earlierSide with
    projections := earlierSide.projections ++ [secondOrigin.reviewProjection]
    archive := some [editionFamily.source .enacted1982 5 "1" oldClause,
      editionFamily.source .enacted1982 7 "1" "甲。"] }
private def twoNew : LineageSide :=
  { laterSide with
    projections := laterSide.projections ++ [extra "2018-03-11"]
    archive := some [editionFamily.source .amended2018 6 "3" oldClause,
      editionFamily.source .amended2018 5 "2" oldClause] }
private def secondRoot : LineageNode := ⟨5, `sameWords, []⟩
private def joined : LineagePlan :=
  ⟨twoOld, laterSide, [.merged (oldNode []) ⟨7, `secondSentence, []⟩ (newNode [])]⟩
#guard joined.complete
private def separated : LineagePlan :=
  ⟨earlierSide, twoNew, [.split (oldNode []) (newNode []) secondRoot]⟩
#guard separated.complete

-- The first two branches merge, the third splits. All remaining branches
-- stay paired. No branch can also inherit a whole-sentence mark.
private def unchangedBranches : List (Lineage LineageNode) :=
  [3,4,5,6,7].map fun i => .retained (oldNode [i]) (newNode [i])
private def mixed : LineagePlan :=
  ⟨earlierSide, laterSide, [.merged (oldNode [0]) (oldNode [1]) (newNode [0]),
   .split (oldNode [2]) (newNode [1]) (newNode [2])] ++ unchangedBranches⟩
#guard mixed.complete

#guard [changeNumber, addedArticle, deletedArticle, joined, separated, mixed].all fun plan =>
  !{ plan with changes := plan.changes.drop 1 }.complete
#guard !{ mixed with changes := mixed.changes ++ changeNumber.changes }.complete
#guard !{ mixed with changes := [.retained (oldNode [99]) (newNode [])] }.complete
#guard !{ mixed with prior := { earlierSide with archive := none } }.complete
#guard !{ addedArticle with prior := { absentBefore with archive := none } }.complete
#guard !{ deletedArticle with next := { absentAfter with archive := none } }.complete
#guard !{ deletedArticle with next := { laterSide with projections := [] } }.complete
#guard !{ joined with changes := [.merged (oldNode []) (oldNode []) (newNode [])] }.complete
#guard !{ separated with changes := [.split (oldNode []) (newNode []) (newNode [])] }.complete

-- The interval selects actual trees. The separate boundary check reads them
-- without manufacturing a sentence on either side of the interval.
formalized_article successorFixture retained_from .amended1999 through .amended2004 where
  | S successorSentence source 8 "1"
    | NOUN "甲" =>
        model root_field label : String := secondSentence.label =>
          { explanation := "测试中沿用旧树的值。", value := .term label }
    | PUNCT "。"

#guard (secondOrigin .amended1993).length == 1 && (secondOrigin .amended1999).isEmpty
#guard (successorFixture .amended1993).isEmpty && (successorFixture .amended1999).length == 1
#guard (successorFixture .amended2004).length == 1 && (successorFixture .amended2018).isEmpty
private def intervalTrees := [secondOrigin.reviewProjection, successorFixture.reviewProjection]
private def lastOld : LineageSide :=
  ⟨⟨"cn_01_001", "1993-03-29"⟩, some [editionFamily.source .amended1993 7 "1" "甲。"], intervalTrees⟩
private def firstNew : LineageSide :=
  ⟨⟨"cn_01_001", "1999-03-15"⟩, some [editionFamily.source .amended1999 8 "1" "甲。"], intervalTrees⟩
private def boundary : LineagePlan :=
  ⟨lastOld, firstNew, [.retained ⟨7, `secondSentence, []⟩ ⟨8, `successorSentence, []⟩]⟩
#guard boundary.complete
#guard !{ boundary with changes := [] }.complete
#guard !{ boundary with next := { firstNew with projections := [secondOrigin.reviewProjection] } }.complete

-- Same words, slot and phrase boundaries, but a changed dependency.
private def reattach (projection : ArticleProjection) : ArticleProjection :=
  ⟨projection.sentences.map fun row =>
    if row.source.provision.edition != "2018-03-11" then row else
    { row with tree := RoseTree.map (fun label => match label with
        | .terminal cat "尊严" => .terminal { cat with dependency := some .conj } "尊严"
        | other => other) row.tree }⟩
private def revisedProjection := reattach renumberedFixture.reviewProjection
#guard !checkLinks [revisedProjection] [.retained moving moved]
#guard checkLinks [revisedProjection] [.revised moving moved]
#guard !checkLinks [reattach relocationIndexFixture.reviewProjection] []
private def revisedTarget : LineageSide := { laterSide with projections := [revisedProjection] }
#guard !{ changeNumber with next := revisedTarget }.complete
#guard { changeNumber with
    next := revisedTarget
    changes := [.revised (oldNode []) (newNode [])] }.complete

-- Two old articles contribute to the new predicate. The second branch of
-- the first sentence also splits across two new articles. Synthetic only.
namespace MixedInTree
formalized_article leftA retained_from .amended1993 through .amended1993 where
  | S firstPart source 7 "1"
    | NOUN "甲" =>
        model root_field label : String := "甲" =>
          { explanation := "第一项。", value := .term label }
    | NOUN "乙"
    | PUNCT "。"

formalized_article leftB retained_from .amended1993 through .amended1993 where
  | S secondPart source 8 "1"
    | NOUN "丙" =>
        model root_field label : String := "丙" =>
          { explanation := "另一个来源。", value := .term label }
    | PUNCT "。"

formalized_article rightA retained_from .amended1999 through .amended1999 where
  | S firstResult source 9 "1"
    | NOUN "甲丙" =>
        model root_field label : String := "甲丙" =>
          { explanation := "合并结果。", value := .term label }
    | NOUN "乙"
    | PUNCT "。"

formalized_article rightB retained_from .amended1999 through .amended1999 where
  | S secondResult source 10 "1"
    | NOUN "乙" =>
        model root_field label : String := "乙" =>
          { explanation := "拆分结果。", value := .term label }
    | PUNCT "。"

private def leftAMarked :=
  Article.projectForReview leftA editionFamily []
    [(`firstPart, [(.amended1993, .amended1999, [⟨`combine, .merged, [0]⟩, ⟨`divide, .split, [1]⟩,
        ⟨`stopA, .retained, [2]⟩])])]

private def leftBMarked :=
  Article.projectForReview leftB editionFamily []
    [(`secondPart, [(.amended1993, .amended1999, [⟨`combine, .merged, [0]⟩, ⟨`stopB, .retained, [1]⟩])])]

private def rightAMarked :=
  Article.projectForReview rightA editionFamily []
    [(`firstResult, [(.amended1999, .amended1993, [⟨`combine, .merged, [0]⟩, ⟨`divide, .split, [1]⟩,
        ⟨`stopA, .retained, [2]⟩])])]

private def rightBMarked :=
  Article.projectForReview rightB editionFamily []
    [(`secondResult, [(.amended1999, .amended1993, [⟨`divide, .split, [0]⟩, ⟨`stopB, .retained, [1]⟩])])]

private def beforeSide : LineageSide :=
  ⟨⟨"cn_01_001", "1993-03-29"⟩, some [editionFamily.source .amended1993 7 "1" "甲乙。",
    editionFamily.source .amended1993 8 "1" "丙。"], [leftAMarked, leftBMarked]⟩
private def afterSide : LineageSide :=
  ⟨⟨"cn_01_001", "1999-03-15"⟩, some [editionFamily.source .amended1999 9 "1" "甲丙乙。",
    editionFamily.source .amended1999 10 "1" "乙。"], [rightAMarked, rightBMarked]⟩
#guard (LineagePlan.fromTrees? beforeSide afterSide).any fun plan => plan.changes.length == 4
private def mutate (f : List (CnLaw.Edition.Reference × BranchMark) →
    List (CnLaw.Edition.Reference × BranchMark)) : LineageSide :=
  { afterSide with projections := [rightAMarked,
      ⟨rightBMarked.sentences.map fun row => { row with branches := f row.branches }⟩] }
#guard (LineagePlan.fromTrees? beforeSide (mutate (·.drop 1))).isNone
#guard (LineagePlan.fromTrees? beforeSide (mutate fun ms => ms ++ ms)).isNone
#guard (LineagePlan.fromTrees? beforeSide (mutate fun ms =>
  ms.map fun (ref, mark) => (ref, { mark with change := .merged }))).isNone
#guard (LineagePlan.fromTrees? beforeSide (mutate fun ms =>
  ms.map fun (_, mark) => (⟨"cn_01_001", "1988-04-12"⟩, mark))).isNone
end MixedInTree

-- A moved parent relation changes both children's context even if the
-- selected fragment and every sibling keep their words and shape.
private def parentChange (e : Edition) :=
  (renumberedFixture e).map fun row => Id.run do
    if e != .amended2018 then return row
    let tree := row.tree.tree
    let some fragment := tree.locate? [2] | return row
    let RoseTree.node (.phrase cat kind) children := fragment.fragment | return row
    let replacement : Tree := RoseTree.node (.phrase { cat with dependency := some .conj } kind) children
    let some updated := tree.replaceAt? replacement [2] | return row
    if h : String.join updated.tokens = row.tree.reading.source.quotation then
      return { row with tree := { row.tree with tree := updated, exactText := h } }
    return row

#guard [0,1].all fun i =>
  let check := fun (article : Article Edition) changed =>
    (Article.compareFragmentAcross? article `renumberedWords .enacted1982 .amended2018
      [2,i] [2,i]).any fun item =>
        item.syntaxChange.sameShape && item.syntaxChange.contextChanged == changed
  check renumberedFixture false && check parentChange true

namespace SentenceSourceCoordinates

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations

#guard (editionFamily.reference? .amended2018).any fun edition =>
  (article4.reviewProjection.findSentenceSource? edition (.ordinary 4) "1[2]").any fun row =>
    row.provision.paragraph == "1" &&
    row.quotation.startsWith "国家保障各少数民族的合法的权利和利益" &&
    (article4.reviewProjection.findSentenceSource? edition (.ordinary 4) "1.2").isNone

-- Distinct sentences cannot claim the same numbered source address.
#guard
  let firstParagraph := article4.reviewProjection.sentences.filter fun row =>
    row.source.provision.edition == "2018-03-11" && row.source.provision.paragraph == "1"
  match firstParagraph with
  | first :: second :: _ =>
    (ArticleProjection.mk [first, {second with key := first.key}]).sentenceSources?.isNone
  | _ => false

end SentenceSourceCoordinates
