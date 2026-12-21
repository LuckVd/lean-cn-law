import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry

/-! Explicit term exports can share real phrase constituents without creating
a second quotation, tree, or interpretation. -/
namespace CnLaw.DerivedTerminologyChecks
open CnLaw.Syntax CnLaw.Syntax.Terminology CnLaw.LawSource CnLaw.LegalModel
open CnLaw.InterpretiveAuthority

private def term : TermId := ⟨`fixture.testAffairs⟩
private def source : SourceText :=
  ⟨⟨.registered "fixture-law", "v1", .ordinary 1, "1"⟩, "经济和文化事业"⟩

private def leaf (text : String) : ClauseTree ReviewTypeBinding :=
  ClauseTree.word ⟨text, "", "", .fromSyntax, [], []⟩

private def tree := ClauseTree.phrase .nominal ""
  [leaf "经济", leaf "和", leaf "文化", leaf "事业"]

private def absent (parts : List String) :=
  ((tree.withTermParts term parts).termEntries source 0).2.isEmpty

#guard absent ["经济", "不存在"]
#guard absent ["事业", "经济"]
#guard absent ["经济", "经济"]
#guard absent ["经济"]
#guard ((ClauseTree.phrase .nominal "" [leaf "经济", leaf "经济", leaf "事业"]
  ).withTermParts term ["经济", "事业"] |>.termEntries source 0).2.isEmpty

-- Token shape is not guessed by spelling: separators are known from UPOS.
private def markedTree := ClauseTree.nativePhrase .NOUN .projection
  [ClauseTree.writtenToken .NOUN "经济", ClauseTree.writtenToken .CCONJ "和",
    ClauseTree.writtenToken .NOUN "文化", ClauseTree.writtenToken .NOUN "事业"]

#guard ((markedTree.withTermParts term ["经济", "和"]).termEntries source 0).2.isEmpty
#guard (markedTree.withTermParts term ["经济", "和"]).termPartProblems ==
  ["fixture.testAffairs: part `和` is a standalone separator"]

-- An ordinary constituent with an internal conjunction is still a valid part.
private def groupedTree := ClauseTree.nativePhrase .NOUN .projection [
  ClauseTree.nativePhrase .NOUN .projection
    [ClauseTree.writtenToken .NOUN "经济", ClauseTree.writtenToken .CCONJ "和",
      ClauseTree.writtenToken .NOUN "文化"],
  ClauseTree.writtenToken .NOUN "事业"]
#guard ((groupedTree.withTermParts term ["经济和文化", "事业"]).termEntries source 0).2.map
  (·.spelling) == ["经济和文化事业"]

-- Only a direct, explicitly coordinated modifier can provide shared-head parts.
private def sharedHeadTree (coordinated : Bool) := ClauseTree.nativePhrase .NOUN .projection [
  ClauseTree.nativePhrase .NOUN .adjunction
    [ClauseTree.writtenToken .NOUN "经济", ClauseTree.writtenToken .CCONJ "和",
      if coordinated then (ClauseTree.writtenToken .NOUN "文化").withDependency .conj
      else ClauseTree.writtenToken .NOUN "文化",
      ClauseTree.writtenToken .PART "的"],
  ClauseTree.writtenToken .NOUN "事业"]

#guard (((sharedHeadTree true).withTermParts term ["文化", "事业"]).termEntries source 0).2.map
  (fun entry => (entry.spelling, entry.sourceSegments.map (·.firstToken))) == [("文化事业", [2, 4])]
#guard ((sharedHeadTree false).withTermParts term ["文化", "事业"]).termPartProblems.length == 1
#guard (groupedTree.withTermParts term ["文化", "事业"]).termPartProblems.length == 1
#guard ((sharedHeadTree true).withTermParts term ["经济和文化的", "文化", "事业"]
  ).termPartProblems.length == 1

edition_family for registered "fixture-author-syntax" titled "Synthetic phrase fixture" where
  enacted ("2020-01-01", 20200101)

formalized_article fixtureArticle retained_from .enacted2020 where
  | S fixtureClause source 1 "1"
    | NOUN export_term economyAffairs ["经济", "事业"] export_term culturalAffairs ["文化", "事业"]
      | NOUN "经济"
      | CCONJ "和"
      | NOUN "文化"
      | NOUN "事业" =>
          model root_field head : String := "事业" =>
            { explanation := "仅测试术语导出，不认定事实。", value := .fromSyntax }
    | PUNCT "。"

#guard String.join (fixtureClause.syntax.components.map (·.text)) == "经济和文化事业。"
#guard fixtureClause.termEntries.map (·.term) ==
  [fixtureClause.economyAffairs, fixtureClause.culturalAffairs]
#guard (Terminology.lookup terminology_index "经济事业").any (fun (row, offers) =>
  row.term == fixtureClause.economyAffairs && row.source.quotation == "经济和文化事业。" &&
  row.sourceSegments.map (·.firstToken) == [0, 3] && offers.isEmpty)
#guard (Terminology.lookup terminology_index "文化事业").any (fun (row, offers) =>
  row.term == fixtureClause.culturalAffairs && row.source.quotation == "经济和文化事业。" &&
  row.sourceSegments.map (·.firstToken) == [2, 3] && offers.isEmpty)
#guard (Terminology.lookup terminology_index "经济和文化事业").isEmpty

end CnLaw.DerivedTerminologyChecks
