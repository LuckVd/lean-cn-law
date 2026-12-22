import CnLawNormVerify.CheckedAspect
import CnLawNormVerify.MeaningReferences
import CnLaw.Syntax.Article
import CnLaw.Kernel.LegalModel.Attributes
import Lean.Meta.Eval
import Lean.Meta.Reduce
import Lean.Meta.PPGoal

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

/-- Keep old numeric JSON for ordinary/inserted identifiers. Dotted identifiers
use the full printed string, so a legacy numeric reader cannot treat them
as ordinary or inserted articles. -/
def articleJson (id : ArticleId) : Json :=
  match id.numberedParts? with
  | some (base, _) => toJson base
  | none => toJson id.key

def articleSuffixJson (id : ArticleId) : Json :=
  toJson (id.numberedParts?.map Prod.snd |>.getD 0)


-- Keep the four existing projections together so the interpreter compiles
-- one expression per direct model. No model value leaves the projection.
private structure ReadingMetadata where
  provision : Provision
  quotation : String
  supporting : List SourceText
  completeness : Option Bool

private def readingMetadata {α : Type} (m : LegalModel α) : ReadingMetadata :=
  ⟨m.provision, m.quotation, m.supporting, m.readingCompleteness⟩

/-- Resolve an independent test reader to its actual compiled production
selection. Unsupported expressions and ambiguous history inputs fail closed. -/
unsafe def discoverCheckedReader (decl : Name) : MetaM Json := do
  let env ← getEnv
  let info ← getConstInfo decl
  let aspect := info.type.isAppOf ``CnLawNormVerify.CheckedAspect.Aspect
  let some model := (if aspect then info.type.getAppArgs[1]?.bind Expr.constName? else some decl)
    | throwError "Expected a named reviewed model: {decl}"
  let some (.defnInfo defn) := env.find? model | throwError "Missing definition: {model}"
  unless defn.type.isAppOf ``LegalModel do throwError "Expected LegalModel: {model}"
  let body := defn.value.consumeMData
  let selection := if body.isAppOf ``Option.get then body.getAppArgs[1]!.consumeMData else body
  let some fn := selection.getAppFn.constName? | throwError "Unsupported selection: {model}"
  let history := fn == ``Versioned.ruleAt || fn == ``Versioned.ruleAt?
  let (origin, reader) ← if history then do
      let [key] := selection.getAppArgs.toList.filterMap fun arg => do
        let id ← arg.constName?
        let c ← env.find? id
        guard (c.type.isAppOf ``Versioned)
        return id
        | throwError "Expected one versioned input: {model}"
      pure (key, key)
    else do
      unless fn.getString! == "modelInEdition" || fn.getString! == "modelAt" do
        throwError "Unsupported reader: {model}"
      pure (fn, fn.getPrefix)
  let some idx := env.getModuleIdxFor? origin | throwError "Missing owner: {origin}"
  let metadataExpr ← Meta.mkAppM ``readingMetadata #[mkConst model]
  let reading ← Meta.evalExpr ReadingMetadata (mkConst ``ReadingMetadata) metadataExpr
  let p := reading.provision
  let mut fields := identityFields p.law ++
    [("kind", toJson "checked_reader"), ("declaration", toJson decl.toString),
     ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
     ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
     ("paragraph", toJson p.paragraph), ("quotation", toJson reading.quotation),
     ("reader", toJson reader.toString), ("edition", toJson p.edition)]
  if aspect then
    let expr ← Meta.mkAppM ``CnLawNormVerify.CheckedAspect.describe #[toExpr decl.toString, mkConst decl]
    let description ← Meta.evalExpr Json (mkConst ``Json) expr
    let .ok terms := description.getObjVal? "terms" | throwError "Missing terms for {decl}"
    fields := ("terms", terms) :: fields
    unless history do fields := ("retained", toJson model.toString) :: fields
  else if fn == ``Versioned.ruleAt? then
    let some (.defnInfo versioned) := env.find? reader | throwError "Missing history: {reader}"
    let [root] := versioned.value.getUsedConstants.toList.filter fun n =>
      n.getString! == "model" && env.getModuleIdxFor? n == some idx &&
      env.contains (n.getPrefix.str "syntax")
      | throwError "Missing or ambiguous selected tree: {reader}"
    fields := ("selected", toJson root.getPrefix.toString) :: fields
  return Json.mkObj fields

-- Keep the size of generated expressions bounded for large modules.
-- A single interpreter compilation can evaluate several projections in
-- their original declaration order, even when the model types differ.
private unsafe def evalRows (α : Type) (type : Expr) (rows : Array Expr) : MetaM (Array α) := do
  let mut values := #[]
  for start in [0:rows.size:32] do
    let chunk := rows.extract start (min (start + 32) rows.size)
    let compiled ← Meta.mkListLit type chunk.toList
    let result ← Meta.evalExpr (List α) (mkApp (mkConst ``List [0]) type) compiled
    unless result.length == chunk.size do
      throwError "NormVerify discovery returned an incomplete batch"
    values := values ++ result.toArray
  return values

/-- AI: Keep positions from the proof of exact concatenation. A literal
writtenToken carries only a String. It cannot certify a semantic binding. -/
private unsafe def reviewPieces (decl : Name) (components : Expr) : MetaM Json := do
  let mut pieces := #[]
  let mut xs := components
  repeat
    let node ← Meta.whnf xs
    if node.isAppOf ``List.nil then break
    unless node.isAppOf ``List.cons do
      throwError "Cannot read ordered components for {decl}"
    let head := node.getAppArgs[1]!
    let spelling ← Meta.whnf (← Meta.mkAppM ``SourceComponent.text #[head])
    let text ← match spelling with
      | .lit (.strVal s) => pure s
      | _ => Meta.evalExpr String (mkConst ``String) spelling
    let v ← Meta.whnf (← Meta.mkAppM ``SourceComponent.value #[head])
    let bound ← do
      if v.isAppOf ``ReviewTypeBinding.term || v.isAppOf ``ReviewTypeBinding.reducedTerm ||
          v.isAppOf ``ReviewTypeBinding.termWithExamples then
        let ty ← Meta.whnf v.getAppArgs[0]!
        pure (!ty.isConstOf ``String && !ty.isConstOf ``Unit)
      else if v.isAppOf ``ReviewTypeBinding.polymorphicTerm ||
          v.isAppOf ``ReviewTypeBinding.alternativePolymorphicTerm ||
          v.isAppOf ``ReviewTypeBinding.polymorphicTermWithExamples then
        let name ← Meta.evalExpr Name (mkConst ``Name) v.getAppArgs[0]!
        pure ((← getEnv).contains name)
      else
        pure (v.isAppOf ``ReviewTypeBinding.termAtType ||
          v.isAppOf ``ReviewTypeBinding.reducedTermAtType ||
          v.isAppOf ``ReviewTypeBinding.termInContext || v.isAppOf ``ReviewTypeBinding.referent ||
          v.isAppOf ``ReviewTypeBinding.clauseEnd)
    pieces := pieces.push (Json.arr #[toJson text, toJson bound])
    xs := node.getAppArgs[2]!
  return Json.arr pieces

/-- Read the anchor and the payload of the actual generated accessor. A slot
name by itself is not evidence of a binding. -/
private unsafe def retainedAnchors (owner : Name) (i : ModuleIdx) (tree : CnLaw.Syntax.Tree) : MetaM (List CnLaw.Syntax.Anchor) := do
  let env ← getEnv
  let mut result := []
  for name in CnLaw.Syntax.formalizedNodePayloadTag.ext.getModuleEntries env i do
    unless name.getPrefix == owner do continue
    let ty ← Meta.whnf (← getConstInfo name).type
    if ty.isConstOf ``String || ty.isConstOf ``Unit then continue
    let some reader := env.find? (name.appendAfter "AtNode") | continue
    let some (.lam _ _ body _) := reader.value? | continue
    let args := body.getAppArgs
    -- Both readers take the supplied tree, the checked anchor and the
    -- payload itself. Never count a reader by its generated name alone.
    let direct := body.isAppOf ``CnLaw.Syntax.ClauseTree.localValueAt ||
      body.isAppOf ``CnLaw.Syntax.ClauseTree.boundValueAt
    unless direct && args.size >= 3 &&
        args.back!.isConstOf name && args[args.size - 3]! == mkBVar 0 do continue
    let anchor ← Meta.evalExpr CnLaw.Syntax.Anchor (mkConst ``CnLaw.Syntax.Anchor) args[args.size - 2]!
    let mut selected := anchor
    if body.isAppOf ``CnLaw.Syntax.ClauseTree.localValueAt then
      let [parent] := tree.subtrees.filter (fun p =>
          p.children.any (·.value.cat.slot == some anchor.slot)) | continue
      selected := anchor.inSelection (parent.children.any (·.value.cat.dependency == some .conj))
    result := selected :: result
  return result

/-- Evaluate every checked selection in the reader's own order. A sentence's
printed position in the article is not its index in this list. -/
private def selectedSources {α β : Type} {es : List α}
    (reader : CnLaw.Edition.Selection es → LegalModel β) : List SourceText :=
  es.attach.map fun e => (reader e).reading.source

private def printedSources {α β : Type} (reader : α → Option (LegalModel β))
    (editions : List α) : List (Option SourceText) :=
  editions.map fun e => (reader e).map (·.reading.source)

private unsafe def checkedOptionalSources (owner reader editions : Name)
    (sentences : List CnLaw.Syntax.SentenceProjection) : MetaM (List (Option SourceText)) := do
  let sources ← Meta.evalExpr (List (Option SourceText))
    (mkApp (mkConst ``List [0]) (mkApp (mkConst ``Option [0]) (mkConst ``SourceText)))
    (← Meta.mkAppM ``printedSources #[mkConst reader, mkConst editions])
  let present := sources.reduceOption
  unless present.length == sentences.length && present.all (fun src =>
      (present.filter (·.provision.edition == src.provision.edition)).length == 1 &&
      (sentences.filter (·.source == src)).length == 1) do
    throwError "Missing or ambiguous edition selection for {owner}"
  return sources

/-- An explicitly addressed retained sentence reads directly from its selected tree.
The article edition window can contain editions in which this sentence is absent. -/
private unsafe def declaredSelections (owner editions : Name) (i : ModuleIdx)
    (sentences : List CnLaw.Syntax.SentenceProjection) : MetaM (List (Option SourceText)) := do
  let env ← getEnv
  let reader := owner.str "modelAt"
  let source := owner.str "retainedSource"
  let treeName := owner.str "retainedSyntax"
  let some value := (env.find? reader).bind (·.value?)
    | throwError "Missing declared edition reader for {owner}"
  let args := value.getAppArgs
  unless [reader, source, treeName, editions].all (fun name => env.getModuleIdxFor? name == some i) &&
      value.isAppOf ``CnLaw.Syntax.RetainedSource.declaredModelAt? && args.size >= 2 &&
      args[args.size - 2]!.isConstOf source && args.back!.isConstOf treeName do
    throwError "Unexpected declared edition reader for {owner}"
  checkedOptionalSources owner reader editions sentences

private unsafe def retainedSelections (owner : Name) (i : ModuleIdx)
    (sentences : List CnLaw.Syntax.SentenceProjection) : MetaM (List SourceText) := do
  let env ← getEnv
  let name := owner.str "modelInEdition"
  let some (.lam _ _ body _) := (env.find? name).bind (·.value?)
    | throwError "Missing checked edition reader for {owner}"
  let args := body.getAppArgs
  unless env.getModuleIdxFor? name == some i &&
      body.isAppOf ``CnLaw.Syntax.ArticleSentence.checkedRetainedModelAt && args.size >= 4 &&
      args[args.size - 4]!.isConstOf (owner.str "retainedSource") &&
      args[args.size - 3]!.isConstOf (owner.str "retainedSyntax") &&
      args[args.size - 2]! == mkBVar 0 do
    throwError "Unexpected retained reader for {owner}"
  let sources ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
    (← Meta.mkAppM ``selectedSources #[mkConst name])
  unless sources.length == sentences.length && sources.all (fun src =>
      (sources.filter (·.provision.edition == src.provision.edition)).length == 1 &&
      (sentences.filter (·.source == src)).length == 1) do
    throwError "Missing or ambiguous retained selection for {owner}"
  return sources

/-- Edition-local trees have no single OrderedSourceMapping template. Only
count a unique terminal with the exact role of its typed reader. These rows
supply positions only and never register a semantic comparison. -/
private unsafe def realizedMappings (i : ModuleIdx)
    (recordRetained : String → Name → SourceText → MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  for decl in CnLaw.Syntax.articleProjectionTag.ext.getModuleEntries env i do
    let article ← Meta.evalExpr CnLaw.Syntax.ArticleProjection
      (mkConst ``CnLaw.Syntax.ArticleProjection) (mkConst decl)
    let mut printed : NameMap (List (Option SourceText)) := {}
    let mut selections : NameMap (List SourceText) := {}
    for sentence in article.sentences do
      let owner := decl.getPrefix.getPrefix ++ sentence.legacyDeclarationKey
      let tree := sentence.tree
      let src := sentence.source
      unless String.join tree.tokens == src.quotation do
        throwError "Inconsistent realized source for {owner}"
      let mut extra : List (String × Json) := []
      let pieces ← do
        -- A fixed tree can have different printed paragraph numbers. Use its
        -- checked view for the position and the very same syntax for values.
        let fixed := owner.str "retainedSyntax"
        let authored := owner.str "syntax"
        if let some value := (env.find? fixed).bind (·.value?) then
          if value.isAppOf ``CnLaw.Syntax.RetainedNode.fixedFor && value.getAppArgs.back!.isConstOf authored then
            let editions := decl.getPrefix.str "retainedEditions"
            let reader := owner.str "modelAt"
            let sources ← match printed.find? owner with
              | some cached => pure cached
              | none =>
                let matching := article.sentences.filter
                  (·.legacyDeclarationKey == sentence.legacyDeclarationKey)
                declaredSelections owner editions i matching
            printed := printed.insert owner sources
            let some index := sources.findIdx? (· == some src)
              | throwError "Missing printed model at {owner}"
            extra := [("retainedReader", toJson reader.toString),
              ("selectionWindow", toJson editions.toString), ("selectionIndex", toJson index),
              ("selectionEditions", toJson (sources.map fun s => s.map (·.provision.edition)))]
            recordRetained env.header.moduleNames[i]!.toString reader src
            let components ← Meta.mkAppM ``CnLaw.Syntax.ClauseTree.components #[mkConst authored]
            pure (← reviewPieces authored components)
          else
            let matching := article.sentences.filter
              (·.legacyDeclarationKey == sentence.legacyDeclarationKey)
            let optionalReader := owner.str "modelAt"
            let declared := ((env.find? optionalReader).bind (·.value?)).any
              (·.isAppOf ``CnLaw.Syntax.RetainedSource.declaredModelAt?)
            let reader := if declared then optionalReader else owner.str "modelInEdition"
            if declared then
              let editions := decl.getPrefix.str "retainedEditions"
              let sources ← match printed.find? owner with
                | some cached => pure cached
                | none => declaredSelections owner editions i matching
              printed := printed.insert owner sources
              let some index := sources.findIdx? (· == some src)
                | throwError "Missing declared model at {owner}"
              extra := [("retainedReader", toJson reader.toString),
                ("selectionWindow", toJson editions.toString), ("selectionIndex", toJson index),
                ("selectionEditions", toJson (sources.map fun s => s.map (·.provision.edition)))]
            else
              let sources ← match selections.find? owner with
                | some cached => pure cached
                | none => retainedSelections owner i matching
              selections := selections.insert owner sources
              let some index := sources.findIdx? (· == src)
                | throwError "Missing retained model at {owner}"
              extra := [("retainedReader", toJson reader.toString),
                ("selectionIndex", toJson index),
                ("selectionEditions", toJson (sources.map (·.provision.edition)))]
            let readers ← retainedAnchors owner i tree
            recordRetained env.header.moduleNames[i]!.toString reader src
            let anchors := tree.anchors
            let cells := (PhraseStructure.Tree.terminals tree).map fun (cat, text) =>
              let bound := cat.slot.any fun slot =>
                let matchesSlot := fun a : CnLaw.Syntax.Anchor => a.slot == slot
                match anchors.filter matchesSlot, readers.filter matchesSlot with
                | [actual], [expected] => actual == expected
                | _, _ => false
              Json.arr #[toJson text, toJson bound]
            pure (toJson cells)
        else continue
      let p := src.provision
      IO.println (Json.mkObj (identityFields p.law ++ extra ++ [
        ("kind", toJson "realized_positions"), ("sentence", toJson owner.toString), ("declaration", toJson decl.toString),
        ("module", toJson env.header.moduleNames[i]!.toString),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph),
        ("quotation", toJson src.quotation), ("mappedText", Json.arr #[Json.mkObj [
          ("kind", toJson "ordered"), ("terms", Json.arr #[]), ("pieces", toJson pieces)]])])).compress

private unsafe def discoverNormVerifyCore (targetModules? : Option (List String))
    (recordRetained : String → Name → SourceText → MetaM Unit := fun _ _ _ => pure ()) : MetaM Unit := do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    if let some targets := targetModules? then
      unless targets.contains env.header.moduleNames[i]!.toString do
        continue
    realizedMappings i recordRetained
    for decl in editionFamilyTag.ext.getModuleEntries env i do
      let names ← Meta.evalExpr (List CnLaw.Edition.NamedReference)
        (mkApp (mkConst ``List [0]) (mkConst ``CnLaw.Edition.NamedReference))
        (← Meta.mkAppM ``CnLaw.Edition.Family.namedReferences #[mkConst decl])
      let rows := names.map (fun n => Json.mkObj [("law", toJson n.reference.instrument),
        ("edition", toJson n.reference.key), ("title", toJson n.title)])
      IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "edition_family"),
        ("names", toJson rows)]).compress
    let mut directModels : Array Name := #[]
    let mut mappings : Array (Name × Name) := #[]
    let mut projections : Array (Name × Name) := #[]
    let mut organizationActors : Array (Name × Name) := #[]
    let mut mappedText : Array (Name × Json) := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let ty ← Meta.whnf info.type
      if ty.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      if ty.isAppOf ``LegalModel.Versioned then
        let lineage ← Meta.evalExpr (List ReviewedProvisionChange)
          (mkApp (mkConst ``List [0]) (mkConst ``ReviewedProvisionChange))
          (← Meta.mkAppM ``LegalModel.Versioned.lineage #[mkConst decl])
        let endpoint := fun (p : PositionedSource) =>
          Json.mkObj (identityFields p.source.provision.law ++ [
            ("edition", toJson p.source.provision.edition),
            ("corpus", toJson p.position.corpusId), ("sha256", toJson p.position.sha256),
            ("article", articleJson p.position.article), ("suffix", articleSuffixJson p.position.article),
            ("path", toJson p.position.path), ("quotation", toJson p.source.quotation)])
        let changes := lineage.map fun change => Json.mkObj [
          ("event", toJson change.event.id), ("before", toJson (change.before.map endpoint)),
          ("after", toJson (change.after.map endpoint))]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "versioned_lineage"),
          ("changes", toJson changes)]).compress
      if ty.isAppOf ``OrderedSourceMapping && ty.getAppArgs[2]!.isConstOf ``ReviewTypeBinding &&
          info.value?.any (fun e => e.getUsedConstants.any (fun name => (versionedComponentsTag.getParam? env name).isSome)) then
        if let some target := ty.getAppArgs[1]!.constName? then
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "ordered"), ("terms", Json.arr #[]), ("pieces", ← reviewPieces decl (← Meta.mkAppM ``OrderedSourceMapping.components #[mkConst decl]))])
      if ty.isAppOf ``LegalModel.EnumerationMapping then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          mappings := mappings.push (target, decl)
          let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
            (← Meta.mkAppM ``LegalModel.EnumerationMapping.terms #[mkConst decl])
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "enumeration"),("terms",toJson terms)])
        continue

      if ty.isAppOf ``CnLaw.Organization.IdentityNames ||
          ty.isAppOf ``CnLaw.Organization.OrganizationReferences ||
          ty.isAppOf ``CnLaw.Organization.IdentityDistinction then
        let kind := if ty.isAppOf ``CnLaw.Organization.IdentityNames then "organization_mapping"
          else if ty.isAppOf ``CnLaw.Organization.OrganizationReferences then "organization_reference"
          else "organization_distinction"
        let target := ty.getAppArgs.back?.bind Expr.constName?
        if ty.isAppOf ``CnLaw.Organization.IdentityNames then
          if let some name := target then
            let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
              (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.textTerms #[mkConst decl])
            mappedText := mappedText.push (name, Json.mkObj [("mapping",toJson decl.toString),
              ("kind",toJson "organization"),("terms",toJson terms)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson kind),
          ("target",toJson (target.map Name.toString))]).compress
        continue

      let kind := match info with | .inductInfo _ => "model_type" | _ => "model"
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson kind)]
      IO.println row.compress
    for decl in organizationTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isAppOf ``CnLaw.Organization.IdentityNames then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          let actor ← Meta.evalExpr Bool (mkConst ``Bool)
            (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.sourceSubject #[mkConst decl])
          if actor then organizationActors := organizationActors.push (target, decl)
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isConstOf ``LegalModel.HistoricalQuotationProjection then
        let sources ← Meta.evalExpr (List SourceText)
          (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM ``LegalModel.HistoricalQuotationProjection.sources #[mkConst decl])
        let anchors := sources.map fun source =>
          let p := source.provision
          Json.mkObj (identityFields p.law ++ [("edition",toJson p.edition),
            ("article",articleJson p.article),("suffix",articleSuffixJson p.article),
            ("paragraph",toJson p.paragraph),("quotation",toJson source.quotation)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson "historical_projection"),
          ("sources",toJson anchors)]).compress
        continue
      if ty.isAppOf ``LegalModel.EnumerationProjection then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          projections := projections.push (target, decl)
    let names := sourceTag.ext.getModuleEntries env i
    let sources ← evalRows SourceText (mkConst ``SourceText) (names.map fun decl => mkConst decl)
    for decl in names, source in sources do
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    let readings ← evalRows ReadingMetadata (mkConst ``ReadingMetadata)
      (← directModels.mapM fun decl => Meta.mkAppM ``readingMetadata #[mkConst decl])
    for decl in directModels, reading in readings do
      let info ← getConstInfo decl
      let direct := true
      -- A direct list-valued model has the same comparison shape as a former scope binding.
      -- Classify by inferred type, not its declaration name or legal domain.
      let ty ← Meta.whnf info.type
      let meaning ← Meta.whnf ty.getAppArgs[0]!
      -- AI: Competing interpretations are reviewed by the candidate exporter, not
      -- counted as separate enacted Norm bindings merely because they share an anchor.
      -- Explicit typed comparison owners still pass through the unchanged inventory checks.
      if meaning.isAppOf ``CnLaw.Interpretation.Candidate &&
          !(projections.any fun entry => entry.1 == decl) &&
          !(organizationActors.any fun entry => entry.1 == decl) then
        continue
      let listModel := meaning.isAppOf ``List
      -- Normalize type aliases even under List and qualify names so duplicate
      -- detection cannot be bypassed by a new spelling of the same type.
      let normalized ← Meta.reduceAll meaning
      let meaningType := (← withOptions (fun o => o.setBool `pp.fullNames true) (Meta.ppExpr normalized)).pretty
      let ⟨p, q, supporting, completeness⟩ := reading
      let readingState := match completeness with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      -- Only the actual normative model body/type supplies legal coverage.
      -- An auxiliary review descriptor may contain arbitrary test inputs.
      let used ← modelMeaningReferences info
      let mut modelRefs : Array Name := #[]
      let mut typeRefs : Array Name := #[]
      for ref in used do
        match env.find? ref with
        | some (.inductInfo _) =>
          if modelTag.hasTag env ref && !typeRefs.contains ref then
            typeRefs := typeRefs.push ref
        | some (.ctorInfo c) =>
          if modelTag.hasTag env c.induct && !typeRefs.contains c.induct then
            typeRefs := typeRefs.push c.induct
        | some (.defnInfo d) =>
          if modelTag.hasTag env ref && !modelRefs.contains ref then
            modelRefs := modelRefs.push ref
            for t in d.type.getUsedConstants do
              if modelTag.hasTag env t &&
                  (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                  !typeRefs.contains t then
                typeRefs := typeRefs.push t
        | _ => pure ()
      -- Marked record/inductive fields are part of the representation too.
      -- Follow only marked types, never treat a shared type as a duplicate judgment.
      let mut typeIndex := 0
      while typeIndex < typeRefs.size do
        let name := typeRefs[typeIndex]!
        if let some (.inductInfo induct) := env.find? name then
          for ctor in induct.ctors do
            if let some (.ctorInfo c) := env.find? ctor then
              for t in c.type.getUsedConstants do
                if modelTag.hasTag env t &&
                    (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                    !typeRefs.contains t then
                  typeRefs := typeRefs.push t
        typeIndex := typeIndex + 1
      -- A direct model may define its judgment inline, without a separately named function.
      if direct && modelRefs.isEmpty then
        modelRefs := #[decl]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "model")]).compress
      let mut coveredRefs := modelRefs
      let mut ci := 0
      while ci < coveredRefs.size do
        let ref := coveredRefs[ci]!
        ci := ci + 1
        if let some d := env.find? ref then
          for r in ← modelMeaningReferences d do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      let row := Json.mkObj (identityFields p.law ++ [("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("mappedText", toJson ((mappedText.filter (fun m => m.1 == decl)).map Prod.snd)), ("validityEvent", toJson (validityEventTag.hasTag env decl)), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("normDeferralRequest", toJson (normVerificationDeferralTag.getParam? env decl)), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("organizationActorProjections", toJson ((organizationActors.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if listModel then "scope" else "value")),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress

unsafe def discoverNormVerify : MetaM Unit :=
  discoverNormVerifyCore none

/-- 按指定模块名白名单输出已编译标记声明，同时保留完整导入环境以解析跨文件模型与类型引用。 -/
unsafe def discoverNormVerifyFor (targetModules : List String)
    (recordRetained : String → Name → SourceText → MetaM Unit := fun _ _ _ => pure ()) : MetaM Unit :=
  discoverNormVerifyCore (some targetModules) recordRetained
