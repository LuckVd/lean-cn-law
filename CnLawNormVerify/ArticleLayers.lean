import CnLaw.Syntax.Article
open Lean Elab Command CnLaw.Syntax
private def leaves := [
  `CnLaw.Syntax.articleCollectedTerm,
  `CnLaw.Syntax.articleWrittenLeaf, `CnLaw.Syntax.articleWrittenReviewedLeaf,
  `CnLaw.Syntax.articleWrittenFieldsLeaf, `CnLaw.Syntax.articleWrittenLinkedLeaf,
  `CnLaw.Syntax.articleWrittenBoundLeaf,
  `CnLaw.Syntax.articleWrittenReferenceLeaf, `CnLaw.Syntax.articleParentRelationLeaf,
  `CnLaw.Syntax.articleAncestorRelationLeaf]
private def retainedBranch (s : TSyntax `term) : Option (Option Syntax) :=
  match s with
  | `(node_version retained_from $_:term $[through $_:term]? => $tree:term) => some (some tree.raw)
  | `(node_version retained_from $_:term $[through $_:term]? absent) => some none
  | _ => none

private partial def quotation (s : Syntax) : String :=
  if leaves.contains s.getKind then s[2].isStrLit?.getD ""
  else if let `(ClauseTree.writtenToken $_:term $word:str) := (⟨s⟩ : TSyntax `term) then
    word.getString
  else if let `([$branches:term,*]) := (⟨s⟩ : TSyntax `term) then
    match branches.getElems.toList.mapM retainedBranch with
    -- Labels show the first authored alternative. Each realized edition is
    -- verified independently; never concatenate mutually exclusive source words.
    | some (some first :: _) => quotation first
    | some (none :: _) => ""
    | _ => String.join (s.getArgs.toList.map quotation)
  else String.join (s.getArgs.toList.map quotation)
private partial def layers (f : FileMap) (s : Syntax) : List Json :=
  let nested := s.getArgs.toList.flatMap (layers f)
  let kind := s.getKind
  let sentence := [`CnLaw.Syntax.articleSourceAddressInForce, `CnLaw.Syntax.articleSourceAddressAtRoot,
    `CnLaw.Syntax.articleDeclaredSourceModel, `CnLaw.Syntax.articleSourceAtRoot].contains kind
  if sentence || [`CnLaw.Syntax.articleIndentedPhrase, `CnLaw.Syntax.articleIndentedTerm].contains kind then
    let role := if sentence then "句子" else
      match s[1].getId.toString with
      | "S" => "从句"
      | "ADP" => "介词短语"
      | "NOUN" => "名词短语"
      | "VERB" => "动词短语"
      | "PROPN" => "专名短语"
      | "ADJ" => "形容词短语"
      | other => other
    let role := if (s[2].getArgs.any fun t => t.getArgs.any fun x => x.getId == `adjunction) then
      role ++ "·修饰" else role
    let pos := f.toPosition (s.getPos?.getD ⟨0⟩)
    Json.mkObj [("line",toJson pos.line),("role",toJson role),("quotation",toJson (quotation s))] :: nested
  else nested
private partial def requestsInheritance (rhs : TSyntax `term) : Bool :=
  match rhs with
  | `(($inner:term)) => requestsInheritance inner
  | `(.fromSyntax) => true
  | _ => false

private def inheritedField (field : TSyntax `Lean.Parser.Term.structInstField) : Bool :=
  match field with
  | `(Lean.Parser.Term.structInstField| $name:ident := $rhs:term) =>
    name.getId.eraseMacroScopes == `value && requestsInheritance rhs
  | _ => false

-- The advisory runs on raw syntax. Parentheses must not hide an explicit request
-- for inheritance, and a different field or a bound value is not such a request.
run_cmd do
  let direct ← `(Lean.Parser.Term.structInstField| value := .fromSyntax)
  let wrapped ← `(Lean.Parser.Term.structInstField| value := ((.fromSyntax)))
  let other ← `(Lean.Parser.Term.structInstField| other := .fromSyntax)
  let bound ← `(Lean.Parser.Term.structInstField| value := .term x)
  unless inheritedField direct && inheritedField wrapped &&
      !inheritedField other && !inheritedField bound do
    throwError "unexpected classification of a source field"

-- An authored spelling and POS alone is not a semantic binding.
-- This is a finding list, not a proof of coverage or of rule consumption.
private partial def bareLeaves (f : FileMap) (s : Syntax)
    (owner : Option (Nat × String) := none) (windows : List (String × Option String) := [])
    (directSourceTerm : Bool := false) (parent : Syntax := .missing) : List Json :=
  let owner := if [`CnLaw.Syntax.articleIndentedPhrase, `CnLaw.Syntax.articleIndentedTerm,
      `CnLaw.Syntax.articleSourceAddressInForce, `CnLaw.Syntax.articleSourceAddressAtRoot,
      `CnLaw.Syntax.articleSourceAtRoot].contains s.getKind then
    some ((f.toPosition (s.getPos?.getD ⟨0⟩)).line, quotation s)
    else owner
  let finding := fun (tag quote reason : String) =>
    let pos := f.toPosition (s.getPos?.getD ⟨0⟩)
    if quote.isEmpty then [] else
      [Json.mkObj [("line", toJson pos.line), ("role", toJson tag), ("quotation", toJson quote),
        ("reason", toJson reason), ("ownerLine", toJson (owner.map Prod.fst)), ("ownerText", toJson (owner.map Prod.snd)),
        ("versionWindows", toJson (windows.reverse.map fun (first, last) =>
          Json.mkObj [("from", toJson first), ("through", toJson last)]))]]
  if s.isOfKind `CnLaw.Syntax.articleWrittenLeaf then
    -- An unresolved collection must never fall back to grammar-only coverage.
    let collected := s[1].getId == `CCONJ && parent.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      parent[4].getArgs.any (fun spec => spec[0].getAtomVal == "collect")
    let covered := if collected then (collectionLink? ⟨parent⟩ ⟨s⟩).isSome
      else s[3].getArgs.isEmpty && directGrammarMarker parent s[1].getId
    if covered then [] else
    finding s[1].getId.toString (s[2].isStrLit?.getD "") "spelling-only"
  else if s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then
    match (⟨s⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $tag:ident $word:str $[. $_:ident]? $_:articleNodeWindow $[=> $body:term]?) =>
      if body.isNone then finding tag.getId.toString word.getString "windowed-spelling-only" else []
    | _ => []
  else if s.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf then
    match (⟨s⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $tag:ident $word:str $[. $_:ident]? , { $fields:structInstField,* }) =>
      if fields.getElems.any inheritedField then
        finding tag.getId.toString word.getString "unverified-inheritance"
      else []
    | _ => []
  else
    match (⟨s⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | ($body:term)) => bareLeaves f body.raw owner windows true
    | _ => match (⟨s⟩ : TSyntax `term) with
      | `(node_version retained_from $first:term $[through $last:term]? => $body:term) =>
        let source := fun (term : TSyntax `term) => (term.raw.reprint.getD "").trimAscii.toString
        bareLeaves f body.raw owner ((source first, last.map source) :: windows) true
      | `(node_version retained_from $_:term $[through $_:term]? absent) => []
      | `(ClauseTree.writtenToken $tag:term $word:str) =>
        if directSourceTerm then
          finding ((tag.raw.reprint.getD "").trimAscii.toString.splitOn "." |>.getLast!) word.getString "spelling-only"
        else []
      | _ =>
        -- Only transparent parser containers may separate the two lines.
        let direct := if s.isOfKind nullKind then parent else s
        s.getArgs.toList.flatMap (fun child => bareLeaves f child owner windows false direct)

/-- The body of a scoped command remains subject to the same layer audit. -/
private partial def scopedCommandBody (command : Syntax) : Syntax :=
  if command.isOfKind `Lean.Parser.Command.in then scopedCommandBody command[2]
  else command

private def styleFinding (f : FileMap) (kind : String) (s : Syntax) : Json :=
  let position := f.toPosition (s.getPos?.getD ⟨0⟩)
  Json.mkObj [("line", toJson position.line), ("kind", toJson kind),
    ("text", toJson (s.reprint.getD "").trimAscii.toString)]

/-- Match authored attribute syntax, before any article macro generates declarations. -/
private partial def handwrittenModelAttributes (f : FileMap) (s : Syntax) : List Json :=
  let name :=
    if s.isOfKind `Lean.Parser.Term.attrInstance then
      let attr := s[1]
      if attr.isOfKind `CnLaw.LegalModel.legal_auxiliary then `legal_auxiliary
      else if attr.isOfKind `Lean.Parser.Attr.simple then attr[0].getId
      else .anonymous
    else if s.isOfKind `Lean.Parser.Command.eraseAttr then s[1].getId
    else .anonymous
  if [`legal_model, `legal_auxiliary].contains name then
    [styleFinding f s!"handwritten {name} attribute in formalized article file" s]
  else
    s.getArgs.toList.flatMap (handwrittenModelAttributes f)

/-- A direct literal already supplies the token. Grammar-only retained markers
can inherit their real relation without a handwritten token constructor. -/
private partial def literalWordWrappers (f : FileMap) (s : Syntax) : List Json :=
  match (⟨s⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_rel:ident]? => $body:term) =>
    if directReview body then
      [styleFinding f "redundant ClauseTree.word wrapper; write a comma annotation on the word node" s]
    else []
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_rel:ident]? $_window:articleNodeWindow
      => $body:term) =>
    if directReview body (grammarOnly := true) then
      [styleFinding f "redundant ClauseTree.word wrapper; keep the edition range and inherit the relation with []" s]
    else []
  | _ => s.getArgs.toList.flatMap (literalWordWrappers f)
where
  directReview (body : TSyntax `term) (grammarOnly : Bool := false) : Bool :=
    match body with
    | `(($value:term)) => directReview value grammarOnly
    | `($constructor:ident { $fields:structInstField,* }) =>
      ([`ClauseTree.word, `CnLaw.Syntax.ClauseTree.word, `_root_.CnLaw.Syntax.ClauseTree.word]
        |>.contains constructor.getId) &&
      (!grammarOnly || fields.getElems.any fun field =>
        match field with
        | `(Lean.Parser.Term.structInstField| value := .fromSyntax) => true
        | _ => false)
    | _ => false

private partial def suppressedDeprecations (f : FileMap) (s : Syntax) : List Json :=
  if [`Lean.Parser.Command.set_option, `Lean.Parser.Term.set_option,
      `Lean.Parser.Tactic.set_option].contains s.getKind &&
      [`linter.deprecated, `linter.deprecated.syntax, `linter.deprecated.module].contains s[1].getId &&
      (s[3] matches .atom _ "false") then
    [styleFinding f "disabled deprecation diagnostic" s]
  else
    s.getArgs.toList.flatMap (suppressedDeprecations f)

private partial def usesLet (s : Syntax) : Bool :=
  s.isOfKind `Lean.Parser.Term.let || s.getArgs.any usesLet

private partial def manualSentenceValues (f : FileMap) (s : Syntax) : List Json :=
  if s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel then
    match (⟨s[6]⟩ : TSyntax `term) with
    | `(($body:term)) => scan body.raw
    | _ => scan s[6]
  else s.getArgs.toList.flatMap (manualSentenceValues f)
where
  scan (s : Syntax) : List Json :=
    match (⟨s⟩ : TSyntax `Lean.Parser.Term.structInstField) with
    | `(Lean.Parser.Term.structInstField| $name:ident := $rhs:term) =>
      if name.getId == `value && usesLet rhs.raw then
        [styleFinding f "hand-built sentence value" s]
      else []
    | _ => s.getArgs.toList.flatMap scan

private def articleLayers (env : Environment) (path : String) (includeStyle : Bool) : IO Json := do
  let input ← IO.FS.readFile path
  let context := Parser.mkInputContext input path
  let (_, initial, messages) ← Parser.parseHeader context
  let mut state := initial
  let mut messages := messages
  let mut result := []
  let mut style := []
  repeat
    let (command, next, log) := Parser.parseCommand context { env, options := {} } state messages
    if Parser.isTerminalCommand command then break
    state := next
    messages := log
    if includeStyle then
      style := (suppressedDeprecations context.fileMap command).reverse ++ style
      style := (handwrittenModelAttributes context.fileMap command).reverse ++ style
    let command := scopedCommandBody command
    if command.isOfKind `CnLaw.Syntax.formalizedArticleCmd then
      let lines := layers context.fileMap command
      if includeStyle then
        style := (manualSentenceValues context.fileMap command).reverse ++ style
        style := (literalWordWrappers context.fileMap command).reverse ++ style
      let start := (context.fileMap.toPosition (command.getPos?.getD ⟨0⟩)).line
      let stop := (context.fileMap.toPosition (command.getTailPos?.getD ⟨0⟩)).line
      result := Json.mkObj [("article", toJson command[1].getId.toString),
        ("start", toJson start), ("end", toJson stop),
        ("layers", toJson lines), ("bareLeaves", toJson (bareLeaves context.fileMap command))] :: result
    else if includeStyle && command.isOfKind `Lean.Parser.Command.declaration then
      style := styleFinding context.fileMap "declaration outside formalized_article" command :: style
  if includeStyle then
    return Json.mkObj [("articles", toJson result.reverse), ("style", toJson style.reverse),
      ("parseError", toJson messages.hasErrors)]
  return toJson result.reverse

elab "#articleLayers" : command => do
  let some manifest ← IO.getEnv "CNLAW_ARTICLE_LAYER_INPUT" |
    throwError "set CNLAW_ARTICLE_LAYER_INPUT to a list of source files"
  let paths := (← IO.FS.readFile manifest).splitOn "\n" |>.filterMap fun line =>
    let path := if line.endsWith "\r" then (line.dropEnd 1).toString else line
    if path.isEmpty then none else some path
  let env ← getEnv
  let includeStyle := (← IO.getEnv "CNLAW_ARTICLE_STYLE") == some "1"
  let results ← paths.mapM fun path => do
    return (path, ← articleLayers env path includeStyle)
  liftIO <| IO.println (Json.mkObj results).compress
