-- @audit-tag retained-tree
import CnLaw.Syntax.SentenceSource
import CnLaw.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

open CnLaw CnLaw.Syntax CnLaw.LegalModel CnLaw.Organization CnLaw.Semantics.Constitution
open CnLaw.Semantics.OrganizationAuthority

private def fixed (pos : UD.UPOS) (text : String) : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.fixed (ClauseTree.writtenToken pos text)

private def namedNode (text : String) (slot : Lean.Name) : ClauseTree ReviewTypeBinding :=
  let plain := ClauseTree.writtenToken .NOUN text
  match plain.components with
  | [payload] => ClauseTree.writtenTokenUsing .NOUN text (fun _ =>
      ClauseTree.named ⟨slot, .nominal⟩ payload)
  | _ => plain

private def older := "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def newer := "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"

private def evidence (e : Edition.Reference) : ConceptReading :=
  let q := if e.key == "2018-03-11" then newer else older
  { source := LawSource.SourceText.inEdition e 3 "3" q,
    methods := [.literal], conclusion := q, scopeNote := "句内沿革样例" }

private def readingAt (e : Edition) : Option ConceptReading :=
  (editionFamily.reference? e).map evidence

-- The selected tree drives typed identity membership; mere spelling is not used.
private def organizationAt (node : ClauseTree ReviewTypeBinding) : Option (List OrgType) :=
  ((node.subtrees.filterMap fun part => part.value.cat.anchor.map (·.slot)).mapM fun
    | `administration => some stateAdministrativeType
    | `supervision => some supervisionType
    | `court => some peopleCourtType
    | `procuratorate => some peopleProcuratorateType
    | _ => none)

private def article3Plan : RetainedInterpretation Edition ReviewTypeBinding (List OrgType) :=
  ⟨"选择机关类型", "检验逐版的实际节点。", fun _ => organizationAt, [.literal]⟩

formalized_article article3Prototype retained_from .enacted1982 where
  | S organsPrototype source 3 "3" article3Plan
    | NOUN
      | (namedNode "国家行政机关" `administration)
      | PUNCT "、"
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            (| NOUN
              | (namedNode "监察机关" `supervision)
              | PUNCT "、")])
      | (namedNode "审判机关" `court)
      | PUNCT "、"
      | (namedNode "检察机关" `procuratorate)
    | ADV "都"
    | ADP "由"
    | PROPN "人民代表大会"
    | VERB "产生"
    | PUNCT "，"
    | ADP "对"
    | PRON "它"
    | VERB "负责"
    | PUNCT "，"
    | ADP "受"
    | PRON "它"
    | VERB "监督"
    | PUNCT "。"

private def tree := organsPrototype.retainedSyntax

-- This fixture checks which structured conjunct is present, not legal power.
private def selectedConjuncts (node : ClauseTree ReviewTypeBinding) : Option (List String) :=
  match node.children.head? with
  | none => none
  | some scope =>
    let acts := scope.children.filter (fun t => t.value.cat.linguistic == some (.lex .NOUN))
    some (acts.map fun t => String.join (((ClauseTree.components t).map (·.text)).filter (· != "、")))

private def atEdition :=
  ArticleSentence.atRetainedTreeWith? `article3Trial editionFamily tree readingAt
    (fun _ => selectedConjuncts)

#guard ([Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all fun e =>
  (atEdition e).any fun s => String.join s.reviewTokens == older)
#guard (atEdition .amended2018).any fun s => String.join s.reviewTokens == newer
#guard (atEdition .amended1980).isNone

#guard ((tree .enacted1982).join.bind selectedConjuncts) ==
  some ["国家行政机关", "审判机关", "检察机关"]
#guard ((tree .amended2018).join.bind selectedConjuncts) ==
  some ["国家行政机关", "监察机关", "审判机关", "检察机关"]

#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily tree
  (fun _ => readingAt .amended2018) (fun _ => selectedConjuncts) .enacted1982).isNone
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily tree
  (fun e => (readingAt e).map fun r => { r with source := { r.source with quotation := "" } })
  (fun _ => selectedConjuncts) .enacted1982).isNone

#guard (atEdition .enacted1982).any fun s =>
  s.tree.tree.anchors.map (·.slot) == [`administration, `court, `procuratorate]
#guard (atEdition .amended2018).any fun s =>
  s.tree.tree.anchors.map (·.slot) == [`administration, `supervision, `court, `procuratorate]

private def overlapping : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.byEdition articleEditionDefaults [
    node_version retained_from .enacted1982 absent,
    node_version retained_from .amended2018 => ClauseTree.writtenToken .NOUN "监察机关"]
#guard ((RetainedNode.assemble [fixed .NOUN "甲", overlapping]
  (ClauseTree.nativePhrase .NOUN .projection)) .amended2018).isNone

#guard ((tree .enacted1982).join.bind organizationAt) ==
  some [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
#guard ((tree .amended2018).join.bind organizationAt) ==
  some [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
#guard (ArticleSentence.atRetainedTreeWith? `organs editionFamily tree readingAt
  (fun _ => organizationAt) .amended2018).isSome

-- Article 4 replaces a complete phrase, including punctuation; not every
-- textual amendment can be modelled as a positive-only leaf insertion.
private def article4Older :=
  "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。"
private def article4Newer :=
  "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等团结互助和谐关系。"

private def article4Evidence (e : Edition) : Option ConceptReading := do
  let ref ← editionFamily.reference? e
  let q := if e == .amended2018 then article4Newer else article4Older
  pure {
    source := LawSource.SourceText.inEdition ref 4 "1" q
    methods := [.literal]
    conclusion := q
    scopeNote := "只测原文，不作解释。" }

private def auditEditions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def fixtureTerm (key : Lean.Name) (text : String) : ClauseTree ReviewTypeBinding :=
  ClauseTree.terminology (ClauseTree.writtenToken .NOUN text) ⟨key⟩ true []

formalized_article article4Prototype retained_from .enacted1982 where
  | S relationsPrototype source 4 "1"
      ({ conclusion := "各版原文只由正式树产生。", scopeNote := "独立回归校对档案。", value := some () })
    | NOUN "国家保障各少数民族的合法的权利和利益"
    | PUNCT "，"
    | VERB "维护和发展"
    | NOUN "各民族"
    | PART "的"
    | NOUN
      | ([node_version retained_from .enacted1982 through .amended2004 =>
            (| NOUN
              | NOUN "平等"
              | PUNCT "、"
              | NOUN "团结"
              | PUNCT "、"
              | NOUN "互助"),
          node_version retained_from .amended2018 =>
            (| NOUN
              | NOUN "平等"
              | NOUN "团结"
              | NOUN "互助"
              | (fixtureTerm `harmony "和谐"))])
      | (fixtureTerm `relation "关系")
    | PUNCT "。"

private def article4Check (e : Edition) := (article4Prototype e).head?
#guard ([Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all fun e =>
  (article4Check e).any fun s => String.join s.reviewTokens == article4Older &&
    s.reviewTokens.count "、" == 2 && !s.reviewTokens.contains "和谐")
#guard (article4Check .amended2018).any fun s => String.join s.reviewTokens == article4Newer &&
  s.reviewTokens.count "、" == 0 && s.reviewTokens.contains "和谐"
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily relationsPrototype.retainedSyntax
  (fun e => (article4Evidence e).map fun r => { r with source := { r.source with
    quotation := article4Older } }) (fun _ _ => some ()) .amended2018).isNone

-- The public author-command projection uses the same key and exact versioned
-- source, rather than reshaping one copied sentence per edition.
#guard article4Prototype.reviewProjection.sentences.length == 6
#guard article4Prototype.reviewProjection.sentences.all fun row =>
  String.join row.tree.tokens == row.source.quotation
#guard (article4Prototype .amended1980).isEmpty

private def editionOccurrences (e : Edition) :=
  (relationsPrototype.termOccurrencesAt e).map fun row =>
    (row.term.declaration, row.spelling, row.firstToken, row.source.provision.edition)

#guard editionOccurrences .enacted1982 == [(`relation, "关系", 10, "1982-12-04")]
#guard editionOccurrences .amended2018 ==
  [(`harmony, "和谐", 8, "2018-03-11"), (`relation, "关系", 9, "2018-03-11")]
#guard (editionOccurrences .amended1980).isEmpty

#guard article3Prototype.reviewProjection.sentences.length == 6

#guard (organsPrototype.modelAt .enacted1982).map (·.expected) ==
  some [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
#guard (organsPrototype.modelAt .amended2018).map (·.expected) ==
  some [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
#guard (organsPrototype.modelAt .amended1980).isNone
#guard (organsPrototype.modelAt .amended2018).any (fun model =>
  model.reading.source.quotation == newer)

-- A formal-tree lookup stays within its declared law, edition, and paragraph.
private def corpusSource (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (paragraph : Nat) :=
  article3Prototype.reviewProjection.findSource? edition article s!"{paragraph}[1]"
#guard (corpusSource ⟨"cn_01_001", "1982-12-04"⟩ 3 3).any (·.quotation == older)
#guard (corpusSource ⟨"cn_01_001", "2018-03-11"⟩ 3 3).any (·.quotation == newer)
#guard (corpusSource ⟨"different-instrument", "2018-03-11"⟩ 3 3).isNone
#guard (corpusSource ⟨"cn_01_001", "1978-03-05"⟩ 3 3).isNone
#guard (corpusSource ⟨"cn_01_001", "2018-03-11"⟩ 3 4).isNone

-- Synthetic: a target that only exists in the later retained branch must
-- not silently disappear in an earlier review of a common parent.
private def candidatePlan : RetainedInterpretation Edition ReviewTypeBinding Unit :=
  ⟨"此处只检查句法引用。", "隔离回归。", fun _ _ => some (), [.literal]⟩

/-- error: candidateSentence: 2004-03-14: missing syntax candidate reference `harmony` -/
#guard_msgs in
formalized_article invalidCandidate retained_from .amended2004 where
  | S candidateSentence source 4 "1" candidatePlan
    | NOUN
      | ([node_version retained_from .amended2004 through .amended2004 absent,
          node_version retained_from .amended2018 => fixtureTerm `harmony "和谐"])
      | (fixtureTerm `society "社会")
      | (fixtureTerm `relation "关系")
      , { description := "错误：两版共用的说明引用晚版节点。"
          syntaxCandidates := [{ key := some `lateAttachment, modifiers := [[`society]], fromTargets := [`relation], target := `harmony, reason := "测试" }] }
    | PUNCT "。"

-- A retained clause keeps its native category and attachment in both editions.
formalized_article attachedClause retained_from .amended2004 where
  | S clauseSentence source 4 "1" candidatePlan
    | S .adjunction
      | ([node_version retained_from .amended2004 through .amended2004 absent,
          node_version retained_from .amended2018 => fixtureTerm `harmony "和谐"])
      | NOUN export_term socialRelation ["社会", "关系"]
        | NOUN "社会"
        | NOUN "关系"
    | PUNCT "。"

#guard [Edition.amended2004, .amended2018].all fun edition =>
  ((clauseSentence.retainedSyntax edition).join).any fun tree =>
    tree.children.any fun child => match child.value with
    | .phrase { linguistic := some .S, .. } .adjunction => true
    | _ => false
#guard [Edition.amended2004, .amended2018].all fun edition =>
  (clauseSentence.termOccurrencesAt edition).any fun row =>
    row.term == clauseSentence.socialRelation && row.spelling == "社会关系"

-- An invalid selector on a fixed child must not disappear during edition selection.
/-- error: segmentSentence: 2004-03-14: segmentSentence.broken: part `错误` must identify one direct constituent or explicit shared-head member; 2018-03-11: segmentSentence.broken: part `错误` must identify one direct constituent or explicit shared-head member -/
#guard_msgs in
formalized_article invalidSegments retained_from .amended2004 where
  | S segmentSentence source 4 "1" candidatePlan
    | S .projection
      | ([node_version retained_from .amended2004 through .amended2004 absent,
          node_version retained_from .amended2018 => fixtureTerm `harmony "和谐"])
      | NOUN export_term broken ["社会", "错误"]
        | NOUN "社会"
        | NOUN "关系"
    | PUNCT "。"

-- Per-edition occurrences must reach the actual global discovery path too.
-- The shared term moves when the preceding modifier appears in 2018.
private def discoveredRelation := (terminology_index).filter fun entry =>
  entry.term == clauseSentence.socialRelation
#guard discoveredRelation.map (fun e => (e.source.provision.edition, e.firstToken)) ==
  [("2004-03-14", 0), ("2018-03-11", 1)]
#guard (Terminology.lookup discoveredRelation "社会关系").map (fun (e, _) =>
  e.recordedWindows.map Prod.fst) == [["2004-03-14", "2018-03-11"]]

namespace ProjectedWordChecks
-- A field projection needs its named child even without parentheses.
formalized_article projections retained_from .enacted1982 where
  -- AI 层级原文：句子｜机关标识。
  | S identifier source 1 "1"
    | NOUN "机关" =>
        model_word view : TemporalOrganization := ⟨⟨"fixture.organization"⟩⟩ =>
          { explanation := "测试组织", value := .term view }
    | NOUN "标识" =>
        model_word root_field direct : CnLaw.Objects.ObjectId := identifier.view.id =>
          { explanation := "直接投影", value := .term direct }
    | PUNCT "。"
#guard identifier.model.expected.direct == identifier.view.id

/-- error: cyclic dependency between typed sentence nodes -/
#guard_msgs in
formalized_article badProjection retained_from .enacted1982 where
  -- AI 层级原文：句子｜机关标识。
  | S invalidIdentifier source 1 "1"
    | NOUN "机关" =>
        model_word view : TemporalOrganization := ⟨invalidIdentifier.direct⟩ =>
          { explanation := "循环引用", value := .term view }
    | NOUN "标识" =>
        model_word root_field direct : CnLaw.Objects.ObjectId := invalidIdentifier.view.id =>
          { explanation := "直接投影", value := .term direct }
    | PUNCT "。"
end ProjectedWordChecks

-- Only actual references to an out-of-phrase local fail. A nested binder may shadow it.
example (neighbor : Nat) : Nat := neighbor + selected_scope% [neighbor] ((fun neighbor => neighbor + 1) 2)

/-- error: bind_selected cannot read neighbor outside this phrase -/
#guard_msgs in
example (neighbor : Nat) : Nat := selected_scope% [neighbor] (neighbor + 1)

/-- error: a relative sentence source needs an article source -/
#guard_msgs in
formalized_article missingAnchor retained_from .amended2004 where
  | S variation source "1" ({ conclusion := "测试", scopeNote := "锚点", value := some () })
    | PUNCT "。"

/-- error: declare the article number on the article source, then give the sentence's relative position -/
#guard_msgs in
formalized_article mixedAnchors retained_from .amended2004 source 4 where
  | S variation source 5 "1" ({ conclusion := "测试", scopeNote := "锚点", value := some () })
    | PUNCT "。"

-- An omitted endpoint is the corresponding sentence boundary. Bad ranges are
-- unresolved rather than treated as a lawfully absent printed token.
private def duringTest (start stop : Option Edition) : RetainedNode Edition ReviewTypeBinding :=
  RetainedNode.during articleEditionDefaults [.amended2004, .amended2018]
    start stop (ClauseTree.writtenToken .PUNCT "、")
#guard ((duringTest none (some .amended2004) .amended2004).join).isSome
#guard (duringTest none (some .amended2004) .amended2018).any Option.isNone
#guard (duringTest (some .amended2018) none .amended2004).any Option.isNone
#guard ((duringTest (some .amended2018) none .amended2018).join).isSome
#guard (duringTest (some .amended2018) (some .amended2004) .amended2004).isNone
#guard (duringTest (some .enacted1982) none .amended2018).isNone
#guard (duringTest none (some .amended2004) .amended1999).isNone

/-- error: bind_selected cannot read neighbor outside this phrase -/
#guard_msgs in
example (neighbor : Nat) : Nat :=
  selected_scope% [neighbor] (show Nat from by exact neighbor)

example (neighbor : Nat) : Nat :=
  neighbor + selected_scope% [neighbor] (show Nat from by
    let neighbor := 2
    exact neighbor)

-- A postfix edition bound must not reserve the identifier used by Article 15.
example (through : Nat) : Nat := through

namespace IndexShadow

-- Neither author namespace owns the archive of the registered edition family.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"cn_01_001", []⟩
private def varied.articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"cn_01_001", []⟩

formalized_article archived retained_from .amended2004 where
  | S anchorClause source 4 "1"
    | NOUN "中华人民共和国各民族一律平等" =>
        model_word root_field marker : String := "anchor" =>
          { explanation := "只核对地址。", value := .term marker }
    | PUNCT "。"
  | S varied source 4 "1" ({ conclusion := "档案定位", scopeNote := "测试", value := some qualities })
    | NOUN "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等"
    | PUNCT "、" through .amended2004
    | NOUN "团结"
    | PUNCT "、" through .amended2004
    | NOUN collect_selected qualities
      | NOUN "互助" =>
          model_word aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "旧版已有。", value := .term aid }
      | ADJ "和谐" .conj retained_from .amended2018 =>
          model_word harmony : CnLaw.Objects.ObjectId := ⟨"harmony"⟩ =>
            { explanation := "新版新增。", value := .term harmony }
    | NOUN "关系"
    | PUNCT "。"

#guard [Edition.amended2004, .amended2018].all fun edition =>
  (varied.readingAt edition).any (·.source.provision.paragraph == "1")

-- The stable identifier survives the change from a single nominal to a
-- coordination. Removing the dependency from the selected tree alone is invalid.
#guard (varied.modelAt .amended2004).any (·.expected == [⟨"aid"⟩])
#guard (varied.modelAt .amended2018).any (·.expected == [⟨"aid"⟩, ⟨"harmony"⟩])
#guard (varied.retainedSyntax .amended2004).join.any fun tree =>
  tree.layout.requiredAnchors == [⟨`aid, .nominal⟩] &&
  varied.aidAtNode tree == some (some ⟨"aid"⟩) && varied.harmonyAtNode tree == some none
#guard (varied.retainedSyntax .amended2018).join.any fun tree =>
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.anchor.any (·.slot == `harmony) then node.withDependency .obj else node
  tree.layout.requiredAnchors == [⟨`aid, .coordination⟩, ⟨`harmony, .coordination⟩] &&
  varied.aidAtNode tree == some (some ⟨"aid"⟩) && varied.harmonyAtNode tree == some (some ⟨"harmony"⟩) &&
  (varied.aidAtNode changed).isNone && (varied.retainedSource.evaluate .amended2018 changed).isNone

end IndexShadow

namespace ReorderedModifiers

-- Synthetic readings on two registered test dates only. No constitutional text is changed.
private def evidenceAt (e : Edition) : Option ConceptReading := do
  let ref ← editionFamily.reference? e
  let text := if e == .amended2004 then "平等团结互助和谐关系。" else "平等互助团结和谐关系。"
  pure { source := LawSource.SourceText.inEdition ref 4 "1" text
         methods := [.literal], conclusion := "测试换序", scopeNote := "隔离示例" }

private def plan : RetainedInterpretation Edition ReviewTypeBinding (List Terminology.TermId) where
  conclusion := "比较两版的词序。"
  scopeNote := "隔离示例"
  evaluate := fun e tree => do
    let reading ← evidenceAt e
    let [noun, _] := tree.children | none
    let [modifier, _] := noun.children | none
    let .phrase { linguistic := some (.lex .NOUN), .. } .adjunction := modifier.value | none
    return (ClauseTree.termEntries reading.source 0 modifier).2.map (·.term)

formalized_article reordered retained_from .amended2004 where
  | S qualities source 4 "1" plan
    | NOUN
      | NOUN .adjunction through .amended2004
        | ADJ "平等" export_term equal =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.equal }
        | NOUN "团结" .conj export_term unity =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.unity }
        | NOUN "互助" .conj export_term aid =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.aid }
        | ADJ "和谐" .conj export_term harmony =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.harmony }
      | NOUN .adjunction retained_from .amended2018
        | ADJ "平等" => use_term qualities.equal =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.equal }
        | NOUN "互助" .conj => use_term qualities.aid =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.aid }
        | NOUN "团结" .conj => use_term qualities.unity =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.unity }
        | ADJ "和谐" .conj => use_term qualities.harmony =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.harmony }
      | NOUN "关系"
    | PUNCT "。"

-- Compare the declared window, the selected tree and the independent test printing.
#guard reordered.retainedEditions == [.amended2004, .amended2018] &&
  (qualities.modelAt .amended2004).map (·.expected) ==
    some [qualities.equal, qualities.unity, qualities.aid, qualities.harmony] &&
  (qualities.modelAt .amended2018).map (·.expected) ==
    some [qualities.equal, qualities.aid, qualities.unity, qualities.harmony] &&
  (qualities.readingAt .amended2004).map (·.source.quotation) ==
    (evidenceAt .amended2004).map (·.source.quotation) &&
  (qualities.readingAt .amended2018).map (·.source.quotation) ==
    (evidenceAt .amended2018).map (·.source.quotation) &&
  (qualities.termOccurrencesAt .amended2004).all (·.declaresTerm) &&
  (qualities.termOccurrencesAt .amended2018).all (!·.declaresTerm)

end ReorderedModifiers

namespace ResolvedPrintedLocations

abbrev family := editionFamily
def articleSentenceIndex : LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001",
    [(4, [("档案文字。", [(["1999-03-15"], "3"), (["2004-03-14"], "1"), (["2018-03-11"], "2")])])]⟩

-- 同文异款仍按对应版次保留各自的档案位置。
formalized_article differentPositions retained_from .amended2004 in family with_windows articleEditionDefaults.windows where
  | S sameText source 4 "3" retained_from .amended1999 through .amended1999
      source "1" retained_from .amended2004 through .amended2004
      source "2" retained_from .amended2018
      ({ conclusion := "同文异款。", scopeNote := "档案定位回归。", value := some () })
    | NOUN "档案文字"
    | PUNCT "。"

#guard (sameText.readingAt .amended2004).any fun r => r.source.provision.paragraph == "1"
#guard (sameText.readingAt .amended2018).any fun r => r.source.provision.paragraph == "2"
-- 非建模版仍可查档案引文，不能取得适用该版的模型。
#guard (sameText.readingAt .amended1999).any fun r => r.source.provision.paragraph == "3"
#guard (sameText.modelAt .amended1999).isNone
#guard (sameText.readingAt .amended1993).isNone
#guard ([Edition.amended1999, .amended2004, .amended2018]).all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    (sameText.readingAt edition).map (·.source) ==
      articleSentenceIndex.find? ref (.ordinary 4) "档案文字。"

end ResolvedPrintedLocations
