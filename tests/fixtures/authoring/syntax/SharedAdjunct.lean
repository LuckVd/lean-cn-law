import CnLaw.Syntax.SharedAdjunct

open CnLaw.Syntax CnLaw.LegalModel

private def compile (tree : ClauseTree ReviewTypeBinding) : Tree :=
  (tree.layout.tree? (tree.components.map (·.text))).getD (Tree.word "invalid")

private def verb := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .VERB .projection
private def adjunct (text : String) (distribution : AdjunctDistribution := .unresolved) :
    ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.adjoin
    { linguistic := some (.lex .ADP), note := some { description := "", adjunctDistribution := distribution } }
    [ClauseTree.writtenToken .ADP text]
private def predicate (text : String) := verb [ClauseTree.writtenToken .VERB text]
private def comma := ClauseTree.writtenToken .PUNCT "，"
private def first := predicate "甲"
private def second := (predicate "乙").withDependency .conj
private def third := (predicate "丙").withDependency .conj
private def coordinated := verb [first, comma, second, comma, third]
private def sentence := verb [adjunct "分项" .distributive, comma, adjunct "共同" .collective,
  comma, coordinated]

#guard (compile sentence).sharedAdjunctAttachments ==
  [⟨[0], [4, 0], .distributive⟩, ⟨[0], [4, 2], .distributive⟩,
   ⟨[0], [4, 4], .distributive⟩, ⟨[2], [4], .collective⟩]
#guard (compile (verb [adjunct "未定", coordinated])).sharedAdjunctAttachments ==
  [⟨[0], [1], .unresolved⟩]
#guard (compile (verb [verb [adjunct "局部" .distributive, first], comma, second, comma, third]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive, verb [first, comma, predicate "乙"]]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive, ClauseTree.writtenToken .PUNCT "。", coordinated]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive,
  verb [first, ClauseTree.writtenToken .CCONJ "和", second]])).sharedAdjunctAttachments ==
  [⟨[0], [1, 0], .distributive⟩, ⟨[0], [1, 2], .distributive⟩]
#guard (compile sentence).tokens == ["分项", "，", "共同", "，", "甲", "，", "乙", "，", "丙"]

private def twoOccurrences :=
  ClauseTree.nativePhrase .NOUN .projection [sentence, comma, sentence]
#guard (compile twoOccurrences).sharedAdjunctAttachments.map (fun e => (e.source, e.target)) ==
  [([0, 0], [0, 4, 0]), ([0, 0], [0, 4, 2]), ([0, 0], [0, 4, 4]), ([0, 2], [0, 4]),
   ([2, 0], [2, 4, 0]), ([2, 0], [2, 4, 2]), ([2, 0], [2, 4, 4]), ([2, 2], [2, 4])]

-- A repeated subtree has equal content at distinct Linglib addresses.
#guard (compile twoOccurrences).positionedSubtrees.all fun (path, node) =>
  ((compile twoOccurrences).atPath? path.toList).any fun found => found.tokens == Tree.tokens node
#guard ((compile twoOccurrences).atPath? [2, 4, 5]).isNone
