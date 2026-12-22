import Lean.Elab.Command
import Lean.Parser.Syntax
import Lean.DeclarationRange
import Lean.Parser.Module

/-!
Inventory standard explicit theorem declarations from the compiled environment.

The Python verifier imports this tool and every project source module before
running `collectInventory`. Lean supplies the canonical declaration names and
source ranges; its own parser identifies `theorem` commands. Compiler-generated
theorems without declaration ranges and structure projections are outside this
explicit-declaration inventory. Arbitrary theorem-generating command macros are
not part of the supported source format.
-/

namespace CnLawAudit

open Lean Elab Command

/-- AI: Read only the known grammar's explicit command slots. The fixture
inventory imports Lean alone, so these parser names are data rather than imports.
An unknown article shape fails closed; term quotations are never traversed. -/
private def articleSourceCommands? (cmd : Syntax) : Option (Array Syntax) := do
  guard (cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd &&
    cmd[0].getAtomVal == "formalized_article")
  let whereIndex ← match cmd.getArgs.size with
    | 6 => some 4
    | 7 => some 5
    | _ => none
  guard (cmd[whereIndex].getAtomVal == "where")
  for item in cmd[whereIndex + 1].getArgs do
    let (expectedArgs, name) := match item.getKind with
      | `CnLaw.Syntax.articleSourceAddressInForce => (8, "source")
      | `CnLaw.Syntax.articleSourceAddressAtRoot => (9, "source")
      | `CnLaw.Syntax.articleSourceAtRoot => (7, "source")
      | _ => (0, "")
    guard (expectedArgs != 0 && item.getArgs.size == expectedArgs &&
      item[0].getAtomVal == "|" && item[1].getAtomVal == "S" && item[3].getAtomVal == name)
  return #[]

private partial def namesSyntax (needle : Name) (stx : Syntax) : Bool :=
  stx.getId == needle || stx.getArgs.any (namesSyntax needle)

/-- Track the option scope of supported commands. A `mutual` block handles its own options. -/
private partial def checkRecDepthCommand (path : System.FilePath) (fileMap : FileMap)
    (depth : Nat) (cmd : Syntax) : IO Nat := do
  if let some children := articleSourceCommands? cmd then
    let mut localDepth := depth
    for child in children do
      localDepth ← checkRecDepthCommand path fileMap localDepth child
    return depth
  match cmd.getKind with
  | ``Parser.Command.set_option =>
    if depth == 0 && cmd[1].getId == `maxRecDepth then
      let some start := cmd.getPos?
        | throw <| IO.userError s!"{path}: module-level set_option maxRecDepth has no source position"
      let pos := fileMap.toPosition start
      throw <| IO.userError
        s!"{path}:{pos.line}:{pos.column + 1}: module-level set_option maxRecDepth is forbidden"
    return depth
  | ``Parser.Command.namespace => return depth + cmd[1].getId.getNumParts
  | ``Parser.Command.section => return depth + max 1 cmd[2][0].getId.getNumParts
  | ``Parser.Command.end => return depth - max 1 cmd[1][0].getId.getNumParts
  | ``Parser.Command.in =>
    -- Lean expands `a in b` to an unnamed section containing both commands.
    let depth ← checkRecDepthCommand path fileMap (depth + 1) cmd[0]
    let depth ← checkRecDepthCommand path fileMap depth cmd[2]
    return depth - 1
  | _ => return depth

private def checkedCommands (path : System.FilePath) (source : String) (parsed : Syntax) :
    IO (Array Syntax) := do
  let commands := parsed[1].getArgs
  let fileMap := source.toFileMap
  let mut depth := 0
  for cmd in commands do
    depth ← checkRecDepthCommand path fileMap depth cmd
  return commands

/-- Parse the audit and replay files under the restricted command subset. -/
private def parseCheckedFile (env : Environment) (path : System.FilePath) :
    IO (FileMap × Array Syntax) := do
  let source := (← IO.FS.readFile path).replace "\r\n" "\n"
  let parsed ← Parser.testParseModule env path.toString source
  return (source.toFileMap, ← checkedCommands path source parsed)

/-- AI: Rebuild only parser state from the compiled module's ordered import
closure. Do not load or execute any additional environment initializers. -/
private def sourceParserEnv (env : Environment) (mod : Name) : IO Environment := do
  let imports ← Lean.importModules #[{ module := mod }] {} (loadExts := false)
  let ext := Parser.parserExtension.ext
  let entries ← imports.header.moduleNames.mapM fun dep => do
    let some idx := env.getModuleIdx? dep
      | throw <| IO.userError s!"Missing parser dependency {dep} for {mod}"
    pure (ext.getModuleEntries env idx)
  let state ← (ext.addImportedFn entries).run { env, opts := {} }
  return ext.setState env state

/-- AI: Keep the shared fast parser when it succeeds. On a syntax conflict,
retry with only the compiled module's grammar; all subsequent gates are unchanged. -/
private def parseInventoryFile (env : Environment) (mod : Name) (path : System.FilePath) :
    IO (String × Array Syntax × Option Environment) := do
  let source := (← IO.FS.readFile path).replace "\r\n" "\n"
  let (diagnostics, result) ← IO.FS.withIsolatedStreams do
    try
      pure (.ok (← Parser.testParseModule env path.toString source) : Except IO.Error Syntax)
    catch error =>
      pure (.error error)
  match result with
  | .ok parsed => return (source, ← checkedCommands path source parsed, none)
  | .error _ =>
    let ownEnv ← sourceParserEnv env mod
    let parsed ← try Parser.testParseModule ownEnv path.toString source catch error =>
      throw <| IO.userError s!"{mod}: source did not parse under its own imports ({error}).\nShared parser diagnostics:\n{diagnostics}"
    return (source, ← checkedCommands path source parsed, some ownEnv)

/-- The supported command subset contains no user-defined command elaborators. -/
private partial def theoremSpans (cmd : Syntax) (replay : Bool := false) (attributeMetadata : Bool := false)
    (compatibilityMetadata : Bool := false) (syntaxModule : Name := .anonymous) :
    Except String (Array (Nat × Nat)) := do
  let kind := cmd.getKind
  if attributeMetadata && kind == ``Parser.Command.initialize then return #[]
  -- AI: Recognize only the project-owned grammar registrations and rule targets.
  let articleGrammar := syntaxModule == `CnLaw.Syntax.Article
  let clauseGrammar := syntaxModule == `CnLaw.Syntax.Sentence
  let editionGrammar := syntaxModule == `CnLaw.Syntax.EditionRegistry
  let actionGrammar := syntaxModule == `CnLaw.Semantics.Shared.ActionVocabulary
  let organizationMetadata := syntaxModule == `CnLaw.Kernel.TemporalOrganization
  -- AI: This one parametric attribute records lookup strings on existing
  -- declarations. Other grammar or initializers remain unsupported here.
  if organizationMetadata && kind == ``Parser.Command.initialize &&
      cmd[2][0].getId == `indexedOrganizationName &&
      cmd[2][1][1][0].getId == `ParametricAttribute &&
      cmd[2][1][1][1][0].getId == `String &&
      cmd[3][0].getArgs.size == 1 &&
      cmd[3][0][0][0][0][0].getId == `registerParametricAttribute then return #[]
  if kind == ``Parser.Command.syntax then
    let keyword := ((cmd[7][0][0].isStrLit?).getD "").trimAscii.toString
    let category := cmd[9].getId
    if (organizationMetadata && category == `attr &&
        keyword == "indexed_organization_name" &&
        cmd[5][0][3].getId == `indexed_organization_name) ||
      (articleGrammar && ((category == `articleSentenceSpec &&
        ([`articleSourceAtRoot, `articleSourceAddressAtRoot, `articleSourceAddressInForce].any
          (fun name => namesSyntax name cmd))) ||
        (category == `articleIndentedLine && (keyword == "|" ||
          namesSyntax `withPosition cmd)) ||
        (category == `articleNodeRole && ["root_field", "root_time_field"].contains keyword) ||
        (category == `articlePhraseExport &&
          (cmd[7][0][1].isStrLit? == some "export_term " || keyword == "export_term" ||
           (keyword == "use_term" && cmd[7].getArgs.size == 2 && namesSyntax `ident cmd[7][1]))) ||
        (category == `command && keyword == "formalized_article") ||
        (category == `term && (namesSyntax `articleIndentedTerm cmd ||
          namesSyntax `articleNodeModel cmd || ["node_version", "owned_organization_word%", "index_shared_organization%",
          "export_term", "register_term_models", "use_term"].contains keyword)))) ||
      (articleGrammar && category == `articleEditionScope && ["at", "retained_from"].contains keyword) ||
      (clauseGrammar && category == `command && keyword == "reviewed_clause") ||
      (actionGrammar && ((category == `actionNamingRow && keyword == "") ||
        (category == `command && keyword == "shared_action_names"))) ||
      (editionGrammar && ((category == `editionIdentityRow && keyword == "|") ||
        (category == `editionHistoryAlias && keyword == "legacy_suffix") ||
        (category == `editionDatePair && keyword == "(") ||
        (category == `editionDateGroup && keyword == "") ||
        (category == `command && ["edition_keys", "edition_family"].contains keyword))) then return #[]
  if kind == ``Parser.Command.syntaxCat &&
      ((actionGrammar && cmd[2].getId == `actionNamingRow) || (articleGrammar && [`articleSentenceSpec, `articleEditionScope, `articleIndentedLine, `articleNodeRole, `articlePhraseExport].contains cmd[2].getId) ||
       (editionGrammar && #[`editionIdentityRow, `editionHistoryAlias, `editionDatePair, `editionDateGroup].contains cmd[2].getId)) then return #[]
  if kind == `Lean.Parser.Command.macro_rules then
    let alternatives := cmd[5][0].getArgs
    if !alternatives.isEmpty && alternatives.all (fun alt =>
      let pattern := alt[1][0]
      let keyword := (Syntax.getQuotContent pattern)[0].getAtomVal
      (articleGrammar && (["formalized_article", "node_version", "use_term", "register_term_models"].contains keyword ||
        (Syntax.getQuotContent pattern).isOfKind `CnLaw.Syntax.articleIndentedTerm)) ||
        (clauseGrammar && keyword == "reviewed_clause") ||
        (actionGrammar && keyword == "shared_action_names") || (editionGrammar && ["edition_keys", "edition_family"].contains keyword)) then
      return #[]
  -- AI: The one inline term macro spells and projects the same ClauseField.
  if syntaxModule == `CnLaw.Kernel.LegalModel.EditionBindings &&
      kind == `Lean.Parser.Command.macro && cmd.getArgs.size == 9 &&
      cmd[7].getArgs.size == 2 && cmd[7][0][1][0].isStrLit? == some "clause_field " &&
      cmd[7][1][0][0].getId == `field && cmd[7][1][1][0].getId == `ident &&
      cmd[8][1].getId == `term &&
      (Syntax.getQuotContent cmd[8][3][0])[0].getId == `ClauseField.mk then return #[]
  -- AI: These named registrations produce lookup metadata or term notation.
  -- The compiled theorem inventory still checks every public proof in this module.
  if articleGrammar && kind == ``Parser.Command.initialize &&
      [`articleProjectionTag, `indexTag, `formalizedNodePayloadTag, `reportTag,
       `articleModelCoverageTag].contains cmd[2][0].getId &&
      cmd[2][1][1].getId == `Lean.TagAttribute && namesSyntax `Lean.registerTagAttribute cmd[3] then
    return #[]
  if articleGrammar && cmd.getArgs.size == 9 then
    let keyword := ((cmd[7][0][1][0].isStrLit?).getD "").trimAscii.toString
    if kind == `Lean.Parser.Command.elab && cmd[8][1].getId == `term &&
        ["term_declaration_id%", "terminology_index", "formalized_node_id%",
         "node_competition_reports", "node_competition_inventory", "lexical_catalogue",
         "article_review_projections", "terminology_authority_citations",
         "article_projected_model_checks"].contains keyword then return #[]
    if kind == `Lean.Parser.Command.macro &&
        ((keyword == "node_competition%" && cmd[8][1].getId == `term) ||
         (keyword == "#lookup_terminology" && cmd[8][1].getId == `command &&
           (Syntax.getQuotContent cmd[8][3][0])[0].getAtomVal == "#eval")) then return #[]
  if let some children := articleSourceCommands? cmd then
    let mut result := #[]
    for child in children do
      result := result ++ (← theoremSpans child replay attributeMetadata compatibilityMetadata syntaxModule)
    return result
  -- AI: Exact DSL command kinds that emit typed definitions/aliases, not proofs.
  if (kind == `CnLaw.LegalModel.«commandReviewed_clause_:_Of_At.Retained_In_As_Aliases_by_edition_With_review_adapter_:=_» &&
      cmd.getArgs.size == 19 && cmd[0].getAtomVal == "reviewed_clause") ||
     (kind == `CnLaw.LegalModel.«commandReviewed_clause_:_Of_temporal_At.Retained_In_As_Aliases_by_edition_Syntax_subject_:=Fun_=>_» &&
      cmd.getArgs.size == 23 && cmd[0].getAtomVal == "reviewed_clause") ||
     (kind == `CnLaw.Edition.commandEdition_keys_For_Deprecated_aliases_Where_ &&
      cmd.getArgs.size == 7 && cmd[0].getAtomVal == "edition_keys") ||
     (kind == `CnLaw.Edition.editionsCmd && cmd[0].getAtomVal == "edition_family") ||
     (actionGrammar && kind == `CnLaw.Semantics.Shared.ActionVocabulary.sharedActionNamesCmd &&
        cmd[0].getAtomVal == "shared_action_names") ||
     kind == ``Parser.Command.guardCmd then return #[]
  -- Lean's built-in module deprecation records metadata only; unlike an
  -- arbitrary command elaborator it cannot introduce a theorem.
  if kind == ``Parser.Command.deprecated_module then return #[]
  -- These two compatibility modules export aliases of canonical declarations,
  -- not new constants/proofs. Keeping actual Lean aliases also preserves the
  -- downstream simplifier's original names rather than inserting reducible wrappers.
  if compatibilityMetadata && kind == ``Parser.Command.export then return #[]
  -- The designated metadata module may declare the argument grammar of its
  -- auxiliary classification, versioned-mapping and deferral request attributes, not new
  -- theorem/command elaborators.
  if attributeMetadata && kind == ``Parser.Command.syntax &&
      #[`legal_auxiliary, `legal_versioned_mapping, `legal_versioned_components, `norm_verify_defer].contains cmd[5][0][3].getId &&
      cmd[9].getId == `attr then return #[]
  if kind == ``Parser.Command.declaration then
    let decl := cmd[1]
    if decl.isOfKind ``Parser.Command.theorem then
      if cmd[0][2][0].isOfKind ``Parser.Command.private then return #[]
      let some span := decl[1][0].getRange?
        | throw "Theorem declaration has no identifier source range"
      return #[(span.start.byteIdx, span.stop.byteIdx)]
    unless #[``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.opaque,
        ``Parser.Command.instance, ``Parser.Command.example, ``Parser.Command.inductive,
        ``Parser.Command.classInductive, ``Parser.Command.structure].contains decl.getKind do
      throw s!"Unsupported declaration command: {decl.getKind}"
    return #[]
  if kind == ``Parser.Command.mutual then
    let mut result := #[]
    for child in cmd[1].getArgs do result := result ++ (← theoremSpans child replay attributeMetadata compatibilityMetadata syntaxModule)
    return result
  if kind == ``Parser.Command.in then
    return (← theoremSpans cmd[0] replay attributeMetadata compatibilityMetadata syntaxModule) ++ (← theoremSpans cmd[2] replay attributeMetadata compatibilityMetadata syntaxModule)
  if replay && #[``Parser.Command.eval, ``Parser.Command.evalBang, ``Parser.Command.check,
      ``Parser.Command.guardCmd].contains kind then
    return #[]
  unless #[``Parser.Command.moduleDoc, ``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.eoi, ``Parser.Command.open,
      ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.set_option,
      ``Parser.Command.attribute, ``Parser.Command.include, ``Parser.Command.omit].contains kind do
    throw s!"Unsupported source command for theorem inventory: {kind} at byte {cmd.getPos?.map (·.byteIdx)}"
  return #[]

/-- Replays may use anonymous assertions and private helpers. Public theorems must be audited. -/
def checkReplayDeclarations (env : Environment) (paths : Array System.FilePath) : IO Unit := do
  for path in paths do
    let (fileMap, commands) ← parseCheckedFile env path
    for cmd in commands do
      match theoremSpans cmd (replay := true) with
      | .error message => throw <| IO.userError s!"{path}: {message}"
      | .ok spans =>
        if let some (start, _) := spans[0]? then
          let pos := fileMap.toPosition ⟨start⟩
          throw <| IO.userError <| s!"{path}:{pos.line}:{pos.column + 1}: public theorem in judgment replay. " ++
            "Move it to an audited module or use an anonymous example."

/-- Read an audit manifest using Lean's parser, without executing its commands. -/
def parseAudit (env : Environment) (auditPath : System.FilePath) : IO (Array Name) := do
  let (_, commands) ← parseCheckedFile env auditPath
  let mut audited := #[]
  for cmd in commands do
    if cmd.isOfKind ``Parser.Command.moduleDoc || cmd.isOfKind ``Parser.Command.eoi then
      continue
    unless cmd.isOfKind ``Parser.Command.printAxioms do
      throw <| IO.userError s!"Unsupported command in axiom audit manifest: {cmd.getKind}"
    let name := cmd[2].getId
    audited := audited.push <| name.replacePrefix `_root_ .anonymous
  return audited

private abbrev ByteSpan := Nat × Nat

/-- Emit one JSON inventory of explicit public theorems and active audit commands. -/
def collectInventory (root : System.FilePath) (modules : Array Name)
    (auditPath : System.FilePath) (replayPaths : Array System.FilePath := #[]) : CommandElabM Unit := do
  let env ← getEnv
  liftIO <| checkReplayDeclarations env replayPaths
  let imported := Std.HashSet.ofArray env.header.moduleNames
  let mut sources : Std.HashMap Name FileMap := {}
  let mut localParsers : Std.HashMap Name Environment := {}
  let mut expectedSpans : Std.HashMap Name (Std.HashMap ByteSpan (Option ByteSpan)) := {}
  for mod in modules do
    unless imported.contains mod do
      throwError "Project source module was not imported for inventory: {mod}"
  -- Source parsing reads the same immutable environment for every module.
  -- Use Lean's worker pool and join in input order, keeping every diagnostic.
  let scans ← liftIO <| modules.mapM fun mod => IO.asTask do
    let path := (mod.components.foldl (fun path part => path / part.getString!) root).addExtension "lean"
    let (source, commands, localParser) ← parseInventoryFile env mod path
    let fileMap := source.toFileMap
    let mut spans : Std.HashMap ByteSpan (Option ByteSpan) := {}
    for cmd in commands do
      match theoremSpans cmd (attributeMetadata := mod == `CnLaw.Kernel.LegalModel.Attributes)
        (compatibilityMetadata := mod == `CnLaw.Kernel.TemporalValidity ||
          mod == `CnLaw.Generated.DatedReferenceData) (syntaxModule := mod) with
      | .error message => throw <| IO.userError s!"{mod}: {message}"
      | .ok found =>
        for id in found do
          -- A top-level theorem already has a complete, error-free command
          -- parse. For wrappers such as `mutual` and `… in`, keep checking
          -- the compiler's inner declaration separately below.
          let whole := if cmd.isOfKind ``Parser.Command.declaration then
            cmd.getRange? |>.map fun r => (r.start.byteIdx, r.stop.byteIdx)
          else none
          spans := spans.insert id whole
    return (fileMap, spans, localParser)
  for mod in modules, scan in scans do
    let (fileMap, spans, localParser) ← liftIO <| IO.ofExcept scan.get
    if let some ownEnv := localParser then
      localParsers := localParsers.insert mod ownEnv
    sources := sources.insert mod fileMap
    expectedSpans := expectedSpans.insert mod spans

  let mut entries : Array (String × String) := #[]
  let mut coveredSpans : Std.HashSet (Name × ByteSpan) := {}
  let mut ignoredWithoutRange := 0
  for (name, ci) in env.constants do
    -- The one attribute-registration module may use initialize, but it must not
    -- produce any theorem or axiom (including private or generated ones).
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `CnLaw.Kernel.LegalModel.Attributes then
        if ci.isTheorem || (match ci with | .axiomInfo _ => true | _ => false) then
          throwError "Attribute metadata module must not produce theorem or axiom: {name}"
    unless ci.isTheorem && !isPrivateName name && !env.isProjectionFn name do
      continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let some fileMap := sources[mod]? | continue
    let some ranges ← findDeclarationRangesCore? name
      | ignoredWithoutRange := ignoredWithoutRange + 1
        continue
    let span := ((fileMap.ofPosition ranges.selectionRange.pos).byteIdx,
      (fileMap.ofPosition ranges.selectionRange.endPos).byteIdx)
    let some whole := expectedSpans[mod]![span]?
      | throwError "Public theorem {name} in {mod} has no corresponding explicit source declaration"
    let start := (fileMap.ofPosition ranges.range.pos).byteIdx
    let stop := (fileMap.ofPosition ranges.range.endPos).byteIdx
    -- Reuse the parsed command only if both the identifier and the full
    -- declaration range agree with the compiled metadata in this module.
    -- Standalone parsing starts at column zero, which can affect layout.
    if ranges.range.pos.column != 0 || whole != some (start, stop) then
      let some snippet := String.fromUTF8? (fileMap.source.toUTF8.extract start stop)
        | throwError "Invalid UTF-8 declaration range for {name} in {mod}"
      match Parser.runParserCategory (localParsers.getD mod env) `command snippet with
      | .error message =>
          throwError "Could not parse declaration range for {name} in {mod}: {message}"
      | .ok stx =>
          unless stx.isOfKind ``Parser.Command.declaration &&
              stx[1].isOfKind ``Parser.Command.theorem do
            throwError "Unsupported public theorem declaration for {name} in {mod}: {stx.getKind}"
    entries := entries.push (name.toString, mod.toString)
    coveredSpans := coveredSpans.insert (mod, span)

  for mod in modules do
    for (span, _) in expectedSpans[mod]! do
      unless coveredSpans.contains (mod, span) do
        throwError "Explicit theorem in {mod} at byte {span.1} is missing from the compiled inventory"

  let sortedEntries := entries.qsort fun a b => a.1 < b.1
  let theorems := sortedEntries.map fun (name, mod) => Json.mkObj [
    ("name", toJson name), ("module", toJson mod)]
  let audited ← liftIO <| parseAudit env auditPath
  let result := Json.mkObj [
    ("theorems", toJson theorems),
    ("audited", toJson <| audited.map Name.toString),
    ("ignored_without_range", toJson ignoredWithoutRange)]
  liftIO <| IO.println result.compress

end CnLawAudit
