import CnLaw.Syntax.SentenceSource
import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.LegalModel

edition_family for registered "fixture-edition-windows" titled "合成版本夹具" where
  enacted ("2000-01-01", 20000101)
  amended ("2003-03-29", 20030329)
  amended ("2004-03-14", 20040314)
  amended ("2018-03-11", 20180311)

namespace IndexShadow

-- The phrase keyword must not reserve ordinary Lean identifiers.
#guard (let collect := fun (x : Nat) => x + 1; collect 1) == 2

-- Neither author namespace owns the archive of the registered edition family.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩
private def varied.articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩

formalized_article archived retained_from .amended2004 where
  | S anchorClause source 4 "1"
    | NOUN "列明事项" =>
        model root_field marker : String := "anchor" =>
          { explanation := "只核对地址。", value := .term marker }
    | PUNCT "。"
  | S varied source 4 "1" ({ conclusion := "档案定位", scopeNote := "测试", value := some qualities })
    | NOUN "例示平等"
    | PUNCT "、" through .amended2004
    | NOUN "团结"
    | PUNCT "、" through .amended2004
    | NOUN collect qualities
      | NOUN "互助" =>
          model aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "旧版已有。", value := .term aid }
      | ADJ "和谐" .conj retained_from .amended2018 =>
          model harmony : CnLaw.Objects.ObjectId := ⟨"harmony"⟩ =>
            { explanation := "新版新增。" }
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

-- Synthetic readings on two registered test dates only. The text is fictional.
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
      | NOUN .adjunction retained_from .amended2004 through .amended2004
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
