import Linglib.Semantics.ClauseLinking
import Linglib.Syntax.Tree.Basic
import Linglib.Syntax.Projection.Tree
import Linglib.Syntax.Tree.Cat
import Linglib.Data.UD.DepRel
import CnLaw.Syntax.Temporal
import CnLaw.Syntax.Sentence
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.InterpretiveCitation

/-! AI: A clause layout consumes its ordered review components; it never reparses or copies the quotation. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: A node's model and presentation are produced by the same typed projection. -/
structure GeneratedNodeModel where
  Value : Type
  model : LegalModel Value

structure LeafProjection where
  anchor : Anchor
  review : ReviewTypeBinding
  generate : ReadingTree → (Instant : Type) → Option GeneratedNodeModel

inductive Layout where
  | token (slot : Option Lean.Name := none)
  | anchored (expected : Anchor)
  | projected (projection : LeafProjection)
  | span (count : Nat)
  | native (category : PhraseStructure.Cat) (kind : Option PhraseStructure.Tree.PhraseKind)
      (layout : Layout) (review : Option PhraseReview := none) (dependency : Option UD.DepRel := none)
  | phrase (kind : PhraseKind) (children : List Layout) (review : Option PhraseReview := none)
  deriving Inhabited

mutual
  def Layout.fill (layout : Layout) (tokens : List String) : Option (List Tree × List String) :=
    match layout, tokens with
    | .token slot, text :: rest => some ([.word text slot], rest)
    | .token _, [] => none
    | .anchored expected, text :: rest => some ([.word text (some expected.slot)], rest)
    | .anchored _, [] => none
    | .projected projection, text :: rest => some ([.word text (some projection.anchor.slot)], rest)
    | .projected _, [] => none
    | .native category kind layout note dependency, xs => do
      let ([RoseTree.node label children], tail) ← layout.fill xs | none
      let label : PhraseStructure.Tree.Label ReviewCategory String := match label with
        | .terminal c word => .terminal { c with linguistic := some category, dependency, review := note.orElse fun _ => c.review } word
        | .phrase c old => .phrase { c with linguistic := some category, dependency } (kind.getD old)
        | .trace n c => .trace n { c with linguistic := some category }
        | .bind n c => .bind n { c with linguistic := some category }
      return ([RoseTree.node label children], tail)
    | .span count, xs =>
      if count ≤ xs.length then some ((xs.take count).map (fun text => .word text), xs.drop count)
      else none
    | .phrase kind children note, xs => do
      let (trees, tail) ← Layout.fillList children xs
      let first :: rest := trees | none
      return ([.phrase kind first rest note], tail)
  def Layout.fillList (layouts : List Layout) (tokens : List String) :
      Option (List Tree × List String) :=
    match layouts with
    | [] => some ([], tokens)
    | first :: rest => do
      let (left, tail) ← first.fill tokens
      let (right, remaining) ← Layout.fillList rest tail
      return (left ++ right, remaining)
end

mutual
  def Layout.requiredAnchors : Layout → List Anchor
    | .anchored expected => [expected]
    | .projected projection => [projection.anchor]
    | .native _ _ layout _ _ => layout.requiredAnchors
    | .phrase _ children _ => Layout.requiredAnchorsList children
    | _ => []
  def Layout.requiredAnchorsList : List Layout → List Anchor
    | [] => []
    | first :: rest => first.requiredAnchors ++ Layout.requiredAnchorsList rest
end

def Layout.tree? (layout : Layout) (tokens : List String) : Option Tree := do
  let ([tree], []) ← layout.fill tokens | none
  if layout.requiredAnchors.all (fun expected =>
      tree.anchors.filter (fun anchor => anchor.slot == expected.slot) == [expected]) then
    some tree else none

mutual
  def Layout.indexedProjections (layout : Layout) (n : Nat) : Nat × List (Nat × LeafProjection) :=
    match layout with
    | .projected projection => (n + 1, [(n, projection)])
    | .token _ | .anchored _ => (n + 1, [])
    | .native _ _ layout _ _ => layout.indexedProjections n
    | .span count => (n + count, [])
    | .phrase _ children _ => Layout.indexedProjectionsList children n
  def Layout.indexedProjectionsList (layouts : List Layout) (n : Nat) :
      Nat × List (Nat × LeafProjection) :=
    match layouts with
    | [] => (n, [])
    | first :: rest =>
      let (k, left) := first.indexedProjections n
      let (stop, right) := Layout.indexedProjectionsList rest k
      (stop, left ++ right)
end

private def mapReviewValues (build : Nat → Component → Component)
    (n : Nat) : List (SourceComponent Component) → List (SourceComponent Component)
  | [] => []
  | x :: xs => { x with value := build n x.value } :: mapReviewValues build (n + 1) xs

private theorem mapReviewValues_keepsText (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).map SourceComponent.text =
      components.map SourceComponent.text := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

private theorem mapReviewValues_keepsNonempty (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).all (fun c => !c.text.isEmpty) =
      components.all (fun c => !c.text.isEmpty) := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

/-- AI: Install the model's generated review value at the same leaf position. Authors
supply the original review text but do not restate the leaf's semantic projection. -/
def Layout.bindReview (layout : Layout) (put : ReviewTypeBinding → Component → Component)
    (mapping : OrderedSourceMapping base Component) : OrderedSourceMapping base Component :=
  let nodes := (layout.indexedProjections 0).2
  let build := fun index component =>
    match nodes.find? (fun row => row.1 == index) with
    | some (_, projection) => put projection.review component
    | none => component
  ⟨mapReviewValues build 0 mapping.components,
    (mapReviewValues_keepsNonempty build 0 mapping.components).trans mapping.nonempty,
    congrArg String.join (mapReviewValues_keepsText build 0 mapping.components) |>.trans mapping.exactQuotation⟩

/-- AI: A reference keeps its typed value without making the containing article heterogeneous
at the type of its top-level query. -/
structure ArticleFieldUse where
  Value : Type
  reference : ClauseFieldUse Value
  slot : Lean.Name
  readingId : String
  readingLabel : String

/-- AI: A reference has an explicit anchor and belongs to one reading, not every model
sharing the same spelling. The identifier is the existing interpretation candidate's ID. -/
def ArticleFieldUse.of {Value : Type} (slot : Lean.Name)
    (reading : LegalModel (CnLaw.Interpretation.Candidate Case))
    (reference : ClauseFieldUse Value) : ArticleFieldUse :=
  ⟨Value, reference, slot, reading.expected.id, reading.reading.conclusion⟩

/-- AI: A typed subreading retained from a named candidate, not a synthetic parser interpretation. -/
structure ArticleSubreading where
  id : String
  Value : Type
  model : LegalModel Value

def ArticleSubreading.ofCandidate (model : LegalModel (CnLaw.Interpretation.Candidate Case)) :
    ArticleSubreading := ⟨model.expected.id, _, model⟩

namespace Terminology
open CnLaw.LawSource

/-- AI: Identity belongs to the declaration, not to the spelling of the word. -/
structure TermId where
  declaration : Lean.Name
  deriving DecidableEq, Repr

/-- AI: A candidate has an identity independently of each occurrence that uses it. -/
structure Candidate (Value : Type u) where
  term : TermId
  key : Lean.Name
  interpret : ConceptReading → Value

/-- AI: Bind a chosen reusable model to the current occurrence's legal reading. -/
def Candidate.bind (candidate : Candidate Value) (reading : ConceptReading) : LegalModel Value :=
  ⟨reading, candidate.interpret reading⟩

/-- AI: Bind selected models to the current source rather than importing a prior reading object. -/
def select (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) : Option (List (Lean.Name × LegalModel Value)) :=
  if candidates.any (fun candidate => candidate.term != term) ||
      (candidates.map (·.key)).eraseDups.length != candidates.length then none
  else some (candidates.map fun candidate => (candidate.key, candidate.bind reading))

/-- AI: Evaluate only the chosen models at an applicable occurrence. Never combine the results
or turn unresolved evidence into a negative answer. -/
def querySelectedAt (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) (valid : ConceptReading → Instant → Bool)
    (candidateApplies : Candidate Value → ConceptReading → Instant → Bool)
    (query : Value → Instant → Option Answer) (now : Instant) :
    Option (List (Lean.Name × Option Answer)) :=
  if valid reading now then
    (select term reading candidates).map fun selected =>
      (candidates.zip selected).map fun (candidate, key, model) =>
        (key, if candidateApplies candidate reading now then query model.expected now else none)
  else none

/-- AI: Witness a substantive difference with one shared fact situation and reading context.
Both outcomes must be known; an unevaluated or unknown result is not a counterexample. -/
structure DifferenceEvidence where
  Value : Type
  Facts : Type
  Instant : Type
  Answer : Type
  baseline : Candidate Value
  proposed : Candidate Value
  reading : ConceptReading
  facts : Facts
  instant : Instant
  applicable : ConceptReading → Instant → Facts → Bool
  query : Value → Instant → Facts → Option Answer
  before : Answer
  after : Answer
  sameTerm : baseline.term = proposed.term
  distinctModels : baseline.key ≠ proposed.key
  inScope : applicable reading instant facts = true
  beforeKnown : query (baseline.bind reading).expected instant facts = some before
  afterKnown : query (proposed.bind reading).expected instant facts = some after
  different : before ≠ after

/-- AI: Reuse the occurrence's evaluator and applicability conditions for every comparison. -/
structure QueryContext (Value Facts Instant Answer : Type) where
  reading : ConceptReading
  applies : ConceptReading → Instant → Facts → Bool
  candidateApplies : Candidate Value → ConceptReading → Instant → Facts → Bool
  evaluate : Value → Instant → Facts → Option Answer

/-- AI: Unknown is not an alternative known answer. -/
def knownDifference (left right : Option Answer) : Prop :=
  match left, right with
  | some a, some b => a ≠ b
  | _, _ => False

/-- AI: The author supplies a single fact witness and a proof about the existing two models. -/
def QueryContext.distinguish {Value Factual Instant Answer : Type}
    (context : QueryContext Value Factual Instant Answer)
    (prior proposed : Candidate Value) (atTime : Instant) (facts : Factual)
    (evidence : prior.term = proposed.term ∧ prior.key ≠ proposed.key ∧
      (context.applies context.reading atTime facts &&
        context.candidateApplies prior context.reading atTime facts &&
        context.candidateApplies proposed context.reading atTime facts) = true ∧
      knownDifference
        (context.evaluate (prior.bind context.reading).expected atTime facts)
        (context.evaluate (proposed.bind context.reading).expected atTime facts)) :
    DifferenceEvidence :=
  match first : context.evaluate (prior.bind context.reading).expected atTime facts,
      second : context.evaluate (proposed.bind context.reading).expected atTime facts with
  | some a, some b =>
    ⟨Value, Factual, Instant, Answer, prior, proposed, context.reading, facts, atTime,
      (fun reading instant facts => context.applies reading instant facts &&
        context.candidateApplies prior reading instant facts &&
        context.candidateApplies proposed reading instant facts),
      context.evaluate, a, b, evidence.1, evidence.2.1,
      evidence.2.2.1, first, second, by simpa [first, second, knownDifference] using evidence.2.2.2⟩
  | none, _ => False.elim (by simpa [first, knownDifference] using evidence.2.2.2)
  | _, none => False.elim (by
      have broken := evidence.2.2.2
      simp [first, second, knownDifference] at broken)

/-- AI: Only the provenance of a type-checked counterexample enters author discovery. -/
structure DifferenceLink where
  private mk ::
  baseline : Lean.Name
  proposed : Lean.Name
  term : TermId
  source : SourceText

def DifferenceEvidence.link (proof : DifferenceEvidence) : DifferenceLink :=
  ⟨proof.baseline.key, proof.proposed.key, proof.proposed.term, proof.reading.source⟩

/-- AI: What a compatible claim contributes at a node. These roles are not
alternative readings of the same judgment. -/
inductive ParallelRole where
  | classification | relation | admissibility | inference
  deriving DecidableEq, Repr

def ParallelRole.label : ParallelRole → String
  | .classification => "类别判断"
  | .relation => "关系类型"
  | .admissibility => "适用条件"
  | .inference => "推出规则"

def ParallelRole.key : ParallelRole → String
  | .classification => "classification"
  | .relation => "relation"
  | .admissibility => "admissibility"
  | .inference => "inference"

/-- AI: The catalogue projects an authored claim; competition still comes only
from typed certificates for alternatives to the same judgment. -/
structure Offer where
  declaration : Lean.Name
  proposal : String
  comparedWith : List Lean.Name := []
  distinction : String := ""
  evidence : List DifferenceLink := []
  proofNode : Option Lean.Name := none
  requiredContext : Option CnLaw.LegalModel.RequiredEditionContext := none
  parallelRole : Option ParallelRole := none
  sourceNodes : List Lean.Name := []

def Offer.simple (declaration : Lean.Name) (proposal : String) : Offer :=
  { declaration, proposal }

/-- AI: A sourced, compatible claim and the actual declarations of its supporting
child nodes. It incurs no comparison or counterexample obligation. -/
def Offer.parallel (declaration : Lean.Name) (role : ParallelRole)
    (sourceNodes : List Lean.Name) (proposal : String) : Offer :=
  { declaration, proposal, parallelRole := some role, sourceNodes }


/-- AI: Register counterexamples with the model, deriving the comparison list from the proofs. -/
def Offer.withDifferences (proposal distinction : String) (first : DifferenceEvidence)
    (further : List DifferenceEvidence := []) : Offer :=
  let proofs := first :: further
  { declaration := first.proposed.key, proposal, comparedWith := proofs.map (·.baseline.key),
    distinction, evidence := proofs.map DifferenceEvidence.link }

/-- A genuine contiguous component contributing to a discovery-only spelling.
Offsets count the original sentence's tokens, not virtual leaves. -/
structure SourceSegment where
  firstToken : Nat
  tokenCount : Nat
  text : String
  deriving DecidableEq

/-- AI: One discovery record, retaining precise origin independently of its later uses. -/
structure Entry where
  term : TermId
  spelling : String
  source : SourceText
  firstToken : Nat
  tokenCount : Nat
  declaresTerm : Bool
  models : List Offer
  recordedWindows : List (String × Option CnLaw.TemporalValidity.ProvisionWindow) := []
  organizationDefinition : Option Lean.Name := none
  lexicalDefinition : Option CnLaw.Lexical.Definition := none
  interpretationSources : List TermId := []
  organizationKey : Option String := none
  officialInterpretation : Option (Lean.Name × InterpretiveAuthority.VerifiedInterpretiveCitation) := none
  /-- Nonempty only for a spelling derived from existing source components. The legacy
  contiguous span is then empty and must not be used as an exact term citation. -/
  sourceSegments : List SourceSegment := []
  /-- One fixed defining tree projected at multiple printed locations. Leave
  all exact edition occurrences in the index for citation resolution. -/
  printedProjection : Option Lean.Name := none
  /-- Locations from the checked views of one fixed layout, without duplicating offers. -/
  fixedSources : Option (List SourceText) := none
  /-- Only a checked edition-varying tree can move the token within the quotation. -/
  varyingTree : Bool := false

/-- AI: Entry dates come from the editions actually retained by the authored sentence.
Missing or invalid edition evidence remains unknown. The window is textual validity,
not proof that a competing reading is legally applicable. -/
def Entry.withRetainedWindows [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (evidence : List (CnLaw.Edition.WindowEvidence Edition)) (retained : List Edition)
    (entry : Entry) : Entry :=
  { entry with recordedWindows := retained.map fun edition =>
      match family.reference? edition with
      | none => ("", none)
      | some ref => (ref.key, (family.windowFor? evidence ref).filter (·.validInterval)) }

/-- Match an exact cited span to a unique defining term, never to a use or homograph. -/
def resolveExactTerm? (citation : InterpretiveAuthority.ExactInterpretiveTarget)
    (index : List Entry) : Option Entry :=
  match index.filter (fun row => row.declaresTerm && row.sourceSegments.isEmpty &&
      citation.matches row.source row.firstToken row.tokenCount) with
  | [entry] => some entry
  | _ => none

/-- Selection needs exact pending as well as confirmed instruments. Retain the
typed source-side citation and witness, without filtering on authority or date. -/
def matchingAuthorityCitations (index : List Entry) (term : TermId)
    (citations : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)) :
    List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation) :=
  citations.filter fun (_, citation) =>
    citation.originMatches && (resolveExactTerm? citation.target index).any (fun entry => entry.term == term)

/-- Index the verified instrument at its own source, separately from textual readings. -/
def projectAuthorityCitation? (citation : InterpretiveAuthority.AuthoritativeTermCitation)
    (declaration : Lean.Name) (index : List Entry) : Option Entry := do
  let verified ← citation.verified?
  let owner ← resolveExactTerm? citation.target index
  pure
    { term := owner.term
      spelling := owner.spelling
      source := citation.instrument.reading.source
      firstToken := citation.firstToken
      tokenCount := citation.tokenCount
      declaresTerm := false
      models := []
      officialInterpretation := some (declaration, verified) }

def attachAuthoritativeTermCitations (index : List Entry)
    (citations : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)) : List Entry :=
  index ++ citations.filterMap fun (declaration, citation) => projectAuthorityCitation? citation declaration index

/-- AI: Discovery does not filter on adoption; source validity belongs to each use. -/
def candidates (index : List Entry) (term : TermId) : List (Offer × Entry) :=
  index.flatMap fun entry =>
    if entry.term == term then entry.models.map (·, entry) else []

/-- AI: Consolidate automatic occurrences by shared identity, never by spelling.
Manual duplicate declarations remain visible to the existing index validator. -/
private def declarations (index : List Entry) : List Entry := Id.run do
  let mut named : Std.HashSet Lean.Name := {}
  let mut distinct : Array Entry := #[]
  let mut printed : Std.HashMap (Lean.Name × Lean.Name) Nat := {}
  for entry in index do
    if !entry.declaresTerm then continue
    if let some origin := entry.printedProjection then
      let key := (origin, entry.term.declaration)
      if let some pos := printed[key]? then
        if let some first := distinct[pos]? then
          let p := entry.source.provision
          let q := first.source.provision
          let sameSpan := entry.source.quotation == first.source.quotation &&
            entry.firstToken == first.firstToken && entry.tokenCount == first.tokenCount &&
            entry.sourceSegments == first.sourceSegments
          if p.law == q.law && entry.spelling == first.spelling &&
              entry.varyingTree == first.varyingTree && (entry.varyingTree || sameSpan) &&
              entry.recordedWindows.map Prod.fst == [p.edition] &&
              !first.recordedWindows.any (·.1 == p.edition) then
            distinct := distinct.setIfInBounds pos
              { first with recordedWindows := first.recordedWindows ++ entry.recordedWindows }
            continue
      else
        printed := printed.insert key distinct.size
    else if entry.organizationDefinition.isSome ||
        entry.lexicalDefinition.any (fun lexical => lexical.declaration == entry.term.declaration) then
      if named.contains entry.term.declaration then continue
      named := named.insert entry.term.declaration
    distinct := distinct.push entry
  return distinct.toList

/-- AI: Exact spellings locate distinct owning terms; shared text does not merge legal identities. -/
def lookup (index : List Entry) (spelling : String) : List (Entry × List (Offer × Entry)) :=
  ((declarations index).filter (·.spelling == spelling)).map fun entry =>
    (entry, candidates index entry.term)

/-- Official source documents are not offers for textual interpretations. -/
def officialInterpretations (index : List Entry) (term : TermId) :
    List (Entry × Lean.Name × InterpretiveAuthority.VerifiedInterpretiveCitation) :=
  index.filterMap fun origin =>
    if origin.term == term then
      origin.officialInterpretation.map fun (declaration, verified) => (origin, declaration, verified)
    else none

private def formatLocation (source : SourceText) : String :=
  source.provision.referenceKey

/-- AI: An author sees the number of candidates, qualified names and their exact law-source position. -/
def describe (index : List Entry) (spelling : String) : String :=
  match lookup index spelling with
  | [] => s!"未登记术语：{spelling}"
  | meanings => String.intercalate "\n\n" <| meanings.map fun (entry, offers) =>
    let heading := match entry.organizationDefinition with
      | some definition => s!"{entry.spelling} · 共享定义：{definition} · 出现位置：{formatLocation entry.source}"
      | none => s!"{entry.spelling} · {entry.term.declaration} · {formatLocation entry.source}"
    let heading := if entry.sourceSegments.isEmpty then heading else heading ++ " · 结构推导，非独立原文引文"
    let listing := offers.map fun (offer, origin) =>
      s!"  {offer.declaration} · {formatLocation origin.source} · {offer.proposal}"
    let official := (officialInterpretations index entry.term).map fun (origin, declaration, citation) =>
      s!"  有权解释文书 · {declaration} · {formatLocation origin.source} · 「{citation.excerpt.text}」 · 核验于 {citation.checkedOn}"
    String.intercalate "\n" (s!"{heading} · {offers.length} 个候选" :: listing ++ official)

private def sourceSegmentsJson (segments : List SourceSegment) : List (String × Lean.Json) :=
  if segments.isEmpty then [] else [
    ("derived", Lean.toJson true),
    ("sourceSegments", .arr (segments.map fun segment => Lean.Json.mkObj [
      ("firstToken", Lean.toJson segment.firstToken), ("tokenCount", Lean.toJson segment.tokenCount),
      ("text", Lean.toJson segment.text)]).toArray)]

private def windowJson (item : String × Option CnLaw.TemporalValidity.ProvisionWindow) : Lean.Json :=
  Lean.Json.mkObj [("edition", Lean.toJson item.1),
    ("window", match item.2 with
      | none => .null
      | some window => Lean.Json.mkObj [
        ("from", Lean.toJson window.begins),
        ("until", Lean.toJson (window.ending.map Prod.fst))])]

/-- AI: The editor-side index is data, not a Lean import required by any formalized article. -/
def toJson (index : List Entry)
    (verified : Lean.Name → List (Lean.Name × Lean.Name) := fun _ => []) : Lean.Json :=
  let locationsJson (entry : Entry) :=
    entry.fixedSources.toList.map fun sources =>
      ("printedSources", Lean.toJson (sources.map formatLocation))
  let offerJson (offer : Offer) (origin : Entry) :=
    let partners := (offer.proofNode.toList.flatMap verified).filterMap fun (baseline, proposed) =>
      if proposed == offer.declaration then some baseline else none
    let proofs := offer.evidence ++ partners.map fun baseline =>
      DifferenceLink.mk baseline offer.declaration origin.term origin.source
    Lean.Json.mkObj ([
    ("model", toString offer.declaration |> Lean.toJson),
    ("proposal", Lean.toJson offer.proposal),
    ("comparedWith", Lean.toJson ((offer.comparedWith ++ partners).eraseDups.map toString)),
    ("distinction", Lean.toJson offer.distinction),
    ("differenceProofs", .arr (proofs.map fun proof => Lean.Json.mkObj [
      ("baseline", Lean.toJson (toString proof.baseline)),
      ("proposed", Lean.toJson (toString proof.proposed)),
      ("term", Lean.toJson (toString proof.term.declaration)),
      ("source", Lean.toJson (formatLocation proof.source))]).toArray),
    ("source", Lean.toJson (formatLocation origin.source)),
    ("recordedWindows", .arr (origin.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson origin.source.quotation),
    ("firstToken", Lean.toJson origin.firstToken), ("tokenCount", Lean.toJson origin.tokenCount)] ++
    locationsJson origin ++
    (offer.proofNode.toList.map fun node => ("node", Lean.toJson (toString node))) ++
    (offer.parallelRole.toList.flatMap fun role =>
      [("parallelRole", Lean.toJson role.key),
       ("sourceNodes", Lean.toJson (offer.sourceNodes.map toString))]) ++
    (offer.requiredContext.toList.flatMap fun context =>
      [("requiredWindow", Lean.Json.mkObj [("from", Lean.toJson context.window.begins),
        ("until", Lean.toJson (context.window.ending.map Prod.fst))]),
       ("requiredContextSource", Lean.Json.mkObj
         [("location", Lean.toJson (formatLocation context.source)),
          ("quotation", Lean.toJson context.source.quotation)])]))
  let occurrenceJson (occurrence : Entry) := Lean.Json.mkObj ([
      ("source", Lean.toJson (formatLocation occurrence.source)),
      ("quotation", Lean.toJson occurrence.source.quotation),
      ("firstToken", Lean.toJson occurrence.firstToken), ("tokenCount", Lean.toJson occurrence.tokenCount),
      ("recordedWindows", .arr (occurrence.recordedWindows.map windowJson).toArray)] ++
      locationsJson occurrence ++ sourceSegmentsJson occurrence.sourceSegments)
  let officialJson (entry : Entry) (declaration : Lean.Name)
      (origin : InterpretiveAuthority.VerifiedInterpretiveCitation) := Lean.Json.mkObj [
    ("declaration", Lean.toJson (toString declaration)),
    ("source", Lean.toJson (formatLocation entry.source)),
    ("quotation", Lean.toJson entry.source.quotation),
    ("firstToken", Lean.toJson entry.firstToken), ("tokenCount", Lean.toJson entry.tokenCount),
    ("sourceExcerpt", Lean.Json.mkObj [
      ("text", Lean.toJson origin.excerpt.text),
      ("startCharacter", Lean.toJson origin.excerpt.startCharacter),
      ("endCharacter", Lean.toJson origin.excerpt.endCharacter)]),
    ("kind", Lean.toJson (reprStr origin.basis.kind)), ("sourceTitle", Lean.toJson origin.basis.sourceTitle),
    ("documentNumber", Lean.toJson origin.basis.documentNumber),
    ("effectiveOn", Lean.toJson origin.effectiveOn), ("checkedOn", Lean.toJson origin.checkedOn),
    ("endDate", Lean.toJson origin.basis.endDate), ("scopeNote", Lean.toJson origin.basis.scopeNote)]
  -- Build the buckets once. Preserve authored order even when a lexical
  -- definition and a term declaration point to the same occurrence.
  let (terms, lexemes) := Id.run do
    let mut terms : Std.HashMap Lean.Name (Array (Nat × Entry)) := {}
    let mut lexemes : Std.HashMap Lean.Name (Array (Nat × Entry)) := {}
    for (origin, ordinal) in index.zipIdx do
      let key := origin.term.declaration
      terms := terms.insert key ((terms.getD key #[]).push (ordinal, origin))
      if let some lexical := origin.lexicalDefinition then
        let key := lexical.declaration
        lexemes := lexemes.insert key ((lexemes.getD key #[]).push (ordinal, origin))
    return (terms, lexemes)
  Lean.Json.arr <| ((declarations index).map fun entry =>
    let sameTerm := (terms.getD entry.term.declaration #[]).toList
    let official := sameTerm.filterMap fun (_, origin) =>
      origin.officialInterpretation.map fun (declaration, verified) =>
        officialJson origin declaration verified
    let sameLexeme := entry.lexicalDefinition.toList.flatMap fun lexical =>
      (lexemes.getD lexical.declaration #[]).toList.filter
        (fun (_, occurrence) => occurrence.term != entry.term)
    let occurrences := (sameTerm ++ sameLexeme).filterMap fun (ordinal, occurrence) =>
      if occurrence.officialInterpretation.isSome then none else some (ordinal, occurrence)
    let occurrences := (if sameLexeme.isEmpty then occurrences
      else occurrences.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
    let offers := sameTerm.flatMap fun (_, origin) => origin.models.map (·, origin)
    Lean.Json.mkObj ([
    ("id", Lean.toJson (toString entry.term.declaration)), ("term", Lean.toJson entry.spelling),
    ("source", Lean.toJson (formatLocation entry.source)),
    ("recordedWindows", .arr (entry.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson entry.source.quotation),
    ("firstToken", Lean.toJson entry.firstToken), ("tokenCount", Lean.toJson entry.tokenCount),
    ("models", .arr (offers.map fun (offer, origin) => offerJson offer origin).toArray)
  ] ++ sourceSegmentsJson entry.sourceSegments ++
    locationsJson entry ++
    (entry.printedProjection.toList.map fun projection =>
      let origins := sameTerm.filterMap fun (_, origin) =>
        if origin.declaresTerm && origin.printedProjection == some projection then some origin else none
      if entry.varyingTree then ("printedDefinitions", .arr (origins.map occurrenceJson).toArray)
      else ("printedSources", Lean.toJson (origins.map fun origin => formatLocation origin.source))) ++
    (entry.organizationDefinition.toList.map fun definition => ("definition", Lean.toJson (toString definition))) ++
    (entry.organizationKey.toList.map fun key => ("organizationKey", Lean.toJson key)) ++
    (entry.lexicalDefinition.toList.map fun lexical => ("lexical", lexical.toJson)) ++
    (if entry.interpretationSources.isEmpty then [] else
      [("interpretationSources", Lean.toJson (entry.interpretationSources.map fun t => toString t.declaration))]) ++
    (if official.isEmpty then [] else [("officialInterpretations", .arr official.toArray)]) ++
    (if entry.organizationDefinition.isSome || entry.lexicalDefinition.isSome || occurrences.length > 1
      then [("occurrences", .arr (occurrences.map occurrenceJson).toArray)] else []))).toArray

initialize indexTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `terminology_projection "Index a clause's declared terms and candidate models"

end Terminology

/-- AI: The semantic domain is registered with the type, not restated at each source node.
This is distinct from both the phrase's syntactic role and the shape of the projected model. -/
inductive ReviewForm where
  | set | qualifier | relation | propertyCategory
  deriving DecidableEq

def ReviewForm.labels : ReviewForm → String × String
  | .set => ("集合", "Set")
  | .qualifier => ("限定条件", "Qualifier")
  | .relation => ("关系", "Relation")
  | .propertyCategory => ("属性类别", "Property category")

class ReviewDomain (Object : Type) where
  key : String
  label : String
  labelEn : String
  form : Option ReviewForm := none

/-- AI: Bind the noun's actual object and derive its display domain. -/
def classifiedComponent [domain : ReviewDomain Object] (text explanation : String)
    (object : Object) (model : Object → Component)
    (facets : List ReviewScopeFacet := []) (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) :
    SourceComponent Component :=
  ⟨text, domain.key, explanation, model object, facets, ai⟩

/-- AI: Ordinary prose attached to a typed word, independent of its value. -/
structure WordReview where
  explanation : String := ""
  scopeFacets : List ReviewScopeFacet := []

/-- AI: Review policies and terminology belong to a node's category metadata.
Neither is a constituent, and adding either must not shift Linglib positions. -/
structure ClauseCategory (Component : Type u) where
  linguistic : Option PhraseStructure.Cat := none
  dependency : Option UD.DepRel := none
  kind : Option PhraseKind := none
  note : Option PhraseReview := none
  link : Option (Clause.Linking × Option Nat × Option Nat) := none
  tokenLayout : Layout := .token
  anchor : Option Anchor := none
  fields : List Lean.Name := []
  references : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => []
  terms : List (Terminology.TermId × Bool × List Terminology.Offer) := []
  termParts : List (Terminology.TermId × List String) := []
  interpretationSources : List Terminology.TermId := []
  organizationTerm : Option (Terminology.TermId × Lean.Name) := none
  ownedOrganization : Option (String × Lean.Name) := none
  lexicalTerm : Option CnLaw.Lexical.Definition := none
  reviews : List ((CnLaw.LawSource.SourceText → SourceComponent Component →
    Option (SourceComponent Component)) × (CnLaw.LawSource.SourceText → List ArticleSubreading)) := []

/-- AI: A category label that can be used directly in Linglib's `ltree%`. -/
def ClauseCategory.coordination : ClauseCategory Component :=
  { kind := some .coordination }

def ClauseCategory.sentence : ClauseCategory Component := { kind := some .sentence }
def ClauseCategory.predicate : ClauseCategory Component := { kind := some .predicate }
def ClauseCategory.modifier : ClauseCategory Component := { kind := some .modifier }
def ClauseCategory.nominal : ClauseCategory Component := { kind := some .nominal }

/-- AI: Forward Linglib's clause and lexical categories; law-specific metadata
does not define a parallel set of parts of speech. -/
def ClauseCategory.S : ClauseCategory Component :=
  { linguistic := some .S, kind := some .sentence }

def ClauseCategory.N : ClauseCategory Component :=
  { linguistic := some .N, kind := some .nominal }

def ClauseCategory.V : ClauseCategory Component :=
  { linguistic := some .V, kind := some .predicate }


/-- AI: The authored tree is a Linglib constituency tree. Its yield is the
single ordered sequence of typed statute tokens. -/
abbrev ClauseTree (Component : Type u) :=
  PhraseStructure.Tree (ClauseCategory Component) (SourceComponent Component)

namespace ClauseTree

def word (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal {} component

/-- AI: A literal carries its original Linglib part of speech, independently
of its legal interpretation. Plain punctuation only records the text boundary. -/
def writtenToken (pos : UD.UPOS) (text : String) : ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.terminal { linguistic := some (.lex pos) }
    ⟨text, if pos == .PUNCT then "punctuation" else "", "", .term text, [], []⟩

/-- AI: Native phrases carry only the Linglib category and attachment. -/
def nativePhrase (pos : UD.UPOS) (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  let category : ClauseCategory Component := { linguistic := some (.lex pos) }
  match attachment with
  | .adjunction => PhraseStructure.Tree.adjoin category children
  | .projection => PhraseStructure.Tree.node category children

/-- An attached clause preserves Linglib's clausal category rather than
treating the author syntax tag S as a lexical part of speech. -/
def nativeClause (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  match attachment with
  | .adjunction => PhraseStructure.Tree.adjoin ClauseCategory.S children
  | .projection => PhraseStructure.Tree.node ClauseCategory.S children

def named (anchor : Anchor) (component : SourceComponent Component)
    (fields : List Lean.Name := []) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, anchor := some anchor, fields } component

def citing (anchor : Anchor) (component : SourceComponent Component)
    (resolve : CnLaw.LawSource.SourceText → List ArticleFieldUse) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, references := resolve } component

def projected (projection : Layout) (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := projection } component

def phrase (kind : PhraseKind) (description : String) (children : List (ClauseTree Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  PhraseStructure.Tree.node { kind := some kind, note := some { description, model, examples, scope } } children

def linked (relation : Clause.Linking) (kind : PhraseKind) (description : String)
    (children : List (ClauseTree Component)) (supporting focal : Option Nat) : ClauseTree Component :=
  PhraseStructure.Tree.node
    { kind := some kind, note := some { description },
      link := some (relation, supporting, focal) } children

private def annotate (update : ClauseCategory Component → ClauseCategory Component) :
    ClauseTree Component → ClauseTree Component
  | RoseTree.node (.terminal c w) children => RoseTree.node (.terminal (update c) w) children
  | RoseTree.node (.phrase c k) children => RoseTree.node (.phrase (update c) k) children
  | RoseTree.node (.trace n c) children => RoseTree.node (.trace n (update c)) children
  | RoseTree.node (.bind n c) children => RoseTree.node (.bind n (update c)) children

/-- An input anchor is local to its source node. The query must resolve it
to evidence; the marker itself does not assert that evidence. -/
def withConditionInput (tree : ClauseTree Component) (name : Lean.Name) : ClauseTree Component :=
  annotate (fun c =>
    { c with note := some { (c.note.getD { description := "" }) with conditionInput := some name } }) tree

/-- Attach a Linglib clause relation to the existing node without rebuilding its
children or changing its original text, grammatical category, or review.
If supplied, the endpoints are zero-based positions among its immediate children. -/
def withClauseLink (tree : ClauseTree Component) (relation : Clause.Linking)
    (supporting focal : Option Nat := none) : ClauseTree Component :=
  annotate (fun c => { c with link := some (relation, supporting, focal) }) tree

/-- AI: A native dependency belongs to the dependent node, not its word class. -/
def withDependency (tree : ClauseTree Component) (relation : UD.DepRel) : ClauseTree Component :=
  annotate (fun c => { c with dependency := some relation }) tree

/-- AI: Keep a typed leaf's review and source evidence, while adding the
native Linglib token category. The spelling is passed once from the header. -/
def writtenTokenUsing (pos : UD.UPOS) (text : String)
    (render : String → ClauseTree Component) : ClauseTree Component :=
  annotate (fun c => { c with linguistic := some (.lex pos) }) (render text)

/-- AI: Attach review prose to an existing constituent without changing its tree. -/
def withReview (node : ClauseTree Component) (description : String)
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  annotate (fun c => { c with note := some { description, model, examples, scope } }) node

def describe (node : ClauseTree Component) (description : String) : ClauseTree Component :=
  node.withReview description

/-- AI: Publish compatible claims next to their phrase. Reuse the same offers
for terminology export and review; no case or proof pair is synthesized. -/
def withParallelInterpretations (node : ClauseTree Component)
    (offers : List Terminology.Offer) : ClauseTree Component :=
  let scopes := offers.filterMap fun offer =>
    offer.parallelRole.map fun role => ("文义解释 · " ++ role.label, offer.proposal)
  annotate (fun category =>
    let note := category.note.map (fun note => { note with scope := note.scope ++ scopes })
    { category with note }) node

def terminology (node : ClauseTree Component) (term : Terminology.TermId)
    (declaresTerm : Bool) (models : List Terminology.Offer) : ClauseTree Component :=
  withParallelInterpretations (annotate (fun c => { c with terms := (term, declaresTerm, models) :: c.terms }) node) models

/-- Attach an explicit term export assembled from selected direct constituents.
The selectors record only the source pieces; they do not create word leaves. -/
def withTermParts (node : ClauseTree Component) (term : Terminology.TermId)
    (parts : List String) : ClauseTree Component :=
  annotate (fun c => { c with termParts := (term, parts) :: c.termParts }) node

/-- Cite interpretation ownership without adding an occurrence of another term,
duplicating its offers, or selecting a reading at this node. -/
def inheritInterpretations (node : ClauseTree Component)
    (sources : List Terminology.TermId) : ClauseTree Component :=
  annotate (fun category => { category with interpretationSources := sources }) node

/-- AI: Index only an exact registered spelling of the bound shared identity.
A typed reference such as "该机关" is not itself the organization's name. -/
def indexOrganization (node : ClauseTree Component)
    (identity : CnLaw.Organization.TemporalOrganization) (definition : Lean.Name) (registeredName : String) :
    ClauseTree Component :=
  match node with
  | RoseTree.node (.terminal category token) children =>
    if token.text == registeredName then
      let term : Terminology.TermId := ⟨Lean.Name.str `organization identity.id.key⟩
      RoseTree.node (.terminal { category with organizationTerm := some (term, definition) } token) children
    else node
  | _ => node

/-- An exported proper name supplies the organization value at the same node.
It contributes metadata to that term, not a second organization term. -/
def indexOwnedOrganization (node : ClauseTree Component)
    (id : CnLaw.Objects.ObjectId) (definition : Lean.Name) : ClauseTree Component :=
  annotate (fun category => { category with ownedOrganization := some (id.key, definition) }) node

/-- AI: The typed object picks the lexical entry. Its three names are not inferred
by splitting text, and a matched word says nothing about adoption of a reading. -/
def indexLexical (node : ClauseTree Component) [CnLaw.Lexical.Identity Object] (object : Object) :
    ClauseTree Component :=
  match CnLaw.Lexical.Identity.definition object, node with
  | some entry, RoseTree.node (.terminal category token) children =>
    if token.text == entry.chinese then
      RoseTree.node (.terminal { category with lexicalTerm := some entry } token) children
    else node
  | _, _ => node

def editionReview (node : ClauseTree Component)
    (choose : CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component))
    (retained : CnLaw.LawSource.SourceText → List ArticleSubreading := fun _ => []) : ClauseTree Component :=
  annotate (fun c => { c with reviews := c.reviews ++ [(choose, retained)] }) node

end ClauseTree

/-- AI: An edition can select a checked child, an explicitly absent child, or no unique
registered alternative. An unresolved child must never be treated as absent. -/
abbrev RetainedNode (Edition : Type) (Component : Type u) :=
  Edition → Option (Option (ClauseTree Component))

structure RetainedNode.Branch (Edition : Type) (Component : Type u) where
  first : Edition
  through : Option Edition
  node : Option (ClauseTree Component)

def RetainedNode.fixed (node : ClauseTree Component) : RetainedNode Edition Component :=
  fun _ => some (some node)

/-- Resolve the edition type from the existing instrument's family. -/
def RetainedNode.fixedFor (_ : CnLaw.Edition.Family Edition)
    (node : ClauseTree Component) : RetainedNode Edition Component :=
  RetainedNode.fixed node

/-- AI: Use the same registered range semantics as an article or sentence. The
explicit end may not leap over a gap of unverified edition windows. -/
def RetainedNode.byEdition [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (branches : List (RetainedNode.Branch Edition Component)) : RetainedNode Edition Component :=
  let family := defaults.family
  let ranges : List (Option (List Edition) × Option (ClauseTree Component)) :=
    branches.map fun branch =>
      let editions := match branch.through with
        | none => some (family.recordedFrom defaults.windows branch.first)
        | some last => do
          let interval ← family.between? branch.first last
          let _ ← family.retainedWindow? defaults.windows interval
          some interval
      (editions, branch.node)
  fun edition =>
    if ranges.any (fun (editions, _) => (editions.getD []).isEmpty) then none
    else match ranges.filter (fun (editions, _) => (editions.getD []).contains edition) with
      | [(_, child)] => some child
      | _ => none

/-- A node interval is relative to its sentence. Only a verified edition
outside the interval is absent. Unknown or reversed bounds fail selection. -/
def RetainedNode.within [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (editions : List Edition) (first last : Option Edition)
    (node : RetainedNode Edition Component)
    (_window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedNode Edition Component :=
  let start := (first.map editions.idxOf).getD 0
  let stop := (last.map editions.idxOf).getD (editions.length - 1)
  fun edition =>
    let index := editions.idxOf edition
    if stop >= editions.length || start > stop || index >= editions.length then none
    else if start <= index && index <= stop then node edition else some none

def RetainedNode.during [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (editions : List Edition) (first last : Option Edition) (node : ClauseTree Component)
    (window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedNode Edition Component :=
  within defaults editions first last (fixed node) window

/-- AI: Assemble the children only after edition selection. A missing or
ambiguous child fails assembly; only an explicitly absent child is omitted.
The caller's native constructor preserves the parent's category and annotations. -/
def RetainedNode.assemble (children : List (RetainedNode Edition Component))
    (build : List (ClauseTree Component) → ClauseTree Component) :
    RetainedNode Edition Component :=
  fun edition => do
    let selected ← children.mapM (fun child => child edition)
    pure (some (build (selected.filterMap id)))

def RetainedNode.phrase (kind : PhraseKind) (description : String)
    (children : List (RetainedNode Edition Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : RetainedNode Edition Component :=
  assemble children fun selected => .phrase kind description selected model examples scope

/-- AI: A typed phrase composes meaning and review syntax from the same operands.
The semantic projection does not reparse the words or use their display labels. -/
structure ComposedPhrase (Component : Type u) (Value : Type v) where
  syntaxTree : ClauseTree Component
  value : Value

def ComposedPhrase.word (value : Value)
    (render : Value → SourceComponent Component) : ComposedPhrase Component Value :=
  ⟨.word (render value), value⟩

def ComposedPhrase.binary (kind : PhraseKind) (description : String)
    (left : ComposedPhrase Component Left) (right : ComposedPhrase Component Right)
    (compose : Left → Right → Value) : ComposedPhrase Component Value :=
  ⟨.phrase kind description [left.syntaxTree, right.syntaxTree],
    compose left.value right.value⟩

/-- AI: The alternatives have equal syntactic status; the connective remains in source order. -/
def ComposedPhrase.alternatives (description : String)
    (left : ComposedPhrase Component Left) (connective : ClauseTree Component)
    (right : ComposedPhrase Component Right) (join : Left → Right → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .disjunction .coordination description [left.syntaxTree, connective, right.syntaxTree]
      none none,
    join left.value right.value⟩

/-- AI: Keep the condition and consequence in one tree. Indices are positions
among the immediate children, including authored markers and punctuation. -/
def ComposedPhrase.conditional (description : String)
    (leading : List (ClauseTree Component)) (condition : ComposedPhrase Component Condition)
    (separator : List (ClauseTree Component)) (consequence : ComposedPhrase Component Consequence)
    (trailing : List (ClauseTree Component)) (assemble : Condition → Consequence → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .conditional .sentence description
      (leading ++ [condition.syntaxTree] ++ separator ++ [consequence.syntaxTree] ++ trailing)
      (some leading.length) (some (leading.length + 1 + separator.length)),
    assemble condition.value consequence.value⟩

/-- AI: A display role is derived from the native tree, not stored as a
second syntax field. Older non-native labels remain readable. -/
def ClauseTree.reviewPhraseKind
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (hasConjunct : Bool) : Option PhraseKind :=
  label.cat.kind.orElse fun _ =>
    match label with
    | .phrase { linguistic := some (.lex pos), .. } attachment =>
      if hasConjunct then some .coordination else
        match attachment with
        | .adjunction => some .modifier
        | .projection =>
          match pos with
          | .NOUN | .PROPN => some .nominal
          | .VERB | .AUX | .ADJ => some .predicate
          | _ => none
    | _ => none

/-- An endpoint is local to this sentence. Count matching nodes rather than
spellings or aliases, so two labels on one node do not create ambiguity. -/
private def hasSyntaxReference
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (name : Lean.Name) : Bool :=
  let c := label.cat
  (c.note.any fun note => note.syntaxRef == some name) ||
  (c.terms.any fun entry =>
    match entry.1.declaration with | .str _ suffix => Lean.Name.mkSimple suffix == name | _ => false) ||
  (match c.tokenLayout with | .projected p => p.anchor.slot == name | _ => false)

private def ClauseTree.syntaxReferenceMatches (node : ClauseTree Component) (name : Lean.Name) :
    List (ClauseTree Component) :=
  node.subtrees.filter fun part => hasSyntaxReference part.value name

/-- Source-coordinate identity is independent of names and unary wrappers. -/
private abbrev CandidateSpan := Nat × Nat

private def spanOverlap (a b : CandidateSpan) : Bool :=
  a.1 < b.2 && b.1 < a.2

private def candidateLocations (node : ClauseTree Component) :
    List (CandidateSpan × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :=
  let walk := node.fold fun label children => fun start : Nat =>
    let (finish, entries) := children.foldl (fun (cursor, entries) child =>
      let (next, found) := child cursor
      (next, entries ++ found)) (start + (if label.terminal?.isSome then 1 else 0), [])
    (finish, ((start, finish), label) :: entries)
  (walk 0).2

/-- Check this attachment delta against the same edition's tree, not against
the displayed names. The delta retains the original word leaves. It does not
prove that either analysis is preferable or has a different legal effect. -/
def ClauseTree.syntaxReferenceProblems (node : ClauseTree Component) : List String := Id.run do
  let located := candidateLocations node
  let active := located.flatMap fun (span, part) =>
    part.cat.note.toList.flatMap fun note =>
      note.syntaxCandidates.map fun candidate => (span, candidate)
  if active.isEmpty then return []
  let resolve := fun name =>
    match located.filter (fun (_, part) => hasSyntaxReference part name) with
    | [(span, _)] => some span
    | _ => none
  let refs := (active.flatMap fun (_, candidate) =>
    candidate.modifiers.flatten ++ candidate.fromTargets ++ [candidate.target] ++
      candidate.separator.toList).eraseDups
  let unavailable := refs.filterMap fun name => match (node.syntaxReferenceMatches name).length with
    | 0 => some s!"missing syntax candidate reference `{name}`"
    | 1 => none
    | n => some s!"ambiguous syntax candidate reference `{name}` ({n} matching nodes)"
  if !unavailable.isEmpty then return unavailable
  let keys := active.filterMap (fun (_, candidate) => candidate.key)
  if keys.length != active.length then return ["syntax candidate needs a key"]
  if keys.eraseDups.length != keys.length then return ["duplicate syntax candidate key"]
  return active.flatMap fun (host, candidate) =>
    let groups := if candidate.modifiers.isEmpty then [[host]]
      else candidate.modifiers.map (·.filterMap resolve)
    let pieces := groups.flatten
    let sourceTargets := candidate.fromTargets.filterMap resolve
    let target := resolve candidate.target |>.getD (0, 0)
    let empty := fun span : CandidateSpan => span.1 == span.2
    let paired := (groups.zip sourceTargets).any fun (parts, current) =>
      parts.any (fun part => spanOverlap part current)
    let hasDuplicates := (pieces.zipIdx).any fun (left, i) =>
      (pieces.drop (i + 1)).any (spanOverlap left)
    let continuous := groups.all fun group =>
      (group.zip (group.drop 1)).all fun (left, right) => left.2 == right.1
    let separatorFits := candidate.separator.all fun name =>
      (located.find? (fun (_, label) => hasSyntaxReference label name)).any fun (span, label) =>
        let isSeparator := label.terminal?.isSome &&
          match label.cat.linguistic with
          | some (.lex .CCONJ) | some (.lex .SCONJ) | some (.lex .PUNCT) => true
          | _ => false
        isSeparator && (pieces.any fun part => part.2 ≤ span.1) &&
          (pieces.any fun part => span.2 ≤ part.1) &&
          !pieces.any (spanOverlap span)
    (if !separatorFits then ["syntax candidate separator must separate two source pieces"] else []) ++
    (if sourceTargets.length != groups.length then ["syntax candidate needs one current target per modifier group"] else []) ++
    (if candidate.reason.trimAscii.isEmpty then ["syntax candidate needs a stated reason"] else []) ++
    (if groups.any (·.isEmpty) || (pieces ++ sourceTargets ++ [target]).any empty then
      ["syntax candidate has an empty source span"] else []) ++
    (if hasDuplicates || !continuous then ["syntax candidate modifier pieces must be disjoint and contiguous within each group"] else []) ++
    (if paired || pieces.any (fun span => spanOverlap span target) then
      ["syntax candidate attaches a source span to an overlapping target"] else []) ++
    (if !sourceTargets.isEmpty && sourceTargets.all (· == target) then
      ["syntax candidate changes no attachment"] else [])

/-- Inference never falls back to the default after an explicit failed choice. -/
inductive SyntaxSelectionError where
  | invalidCandidateTree | unknownCandidate | noRuleForCandidate
  deriving DecidableEq, Repr

/-- Evidence distinguishes the chosen model on the same input, or proves that
the selected observation is unchanged. The latter does not fabricate a counterexample. -/
inductive SyntaxModelEvidence {Model Input Output : Type} (observe : Model → Input → Output) (defaultModel alternative : Model) where
  | equivalent (proof : ∀ input, observe alternative input = observe defaultModel input)
  | different (input : Input) (proof : observe alternative input ≠ observe defaultModel input)

structure SyntaxModelAlternative {Model Input Output : Type} (defaultModel : Model) (observe : Model → Input → Output) where
  key : Lean.Name
  model : Model
  evidence : SyntaxModelEvidence observe defaultModel model

/-- Enumerate the checked syntax alternatives of this edition. Existence here
does not claim that a typed rule has been supplied. -/
def ClauseTree.checkedSyntaxCandidates (tree : ClauseTree Component) :
    Except SyntaxSelectionError (List LocalSyntaxCandidate) := do
  unless tree.syntaxReferenceProblems.isEmpty do throw .invalidCandidateTree
  return tree.subtrees.flatMap fun part =>
    part.value.cat.note.toList.flatMap (·.syntaxCandidates)

/-- Verify the ordered, source-present endpoints used by a rule for a candidate.
Reject duplicate occurrences of an expected quotation: spelling is only an
assertion about an already resolved node, never a way to choose between nodes.
Unary wrappers around one occurrence do not create a second source span. -/
def ClauseTree.matchesSyntaxAttachment (tree : ClauseTree Component) (key : Lean.Name)
    (modifiers : List (List String)) (current : List String) (target : String) : Bool := Id.run do
  let .ok alternatives := tree.checkedSyntaxCandidates | return false
  let [candidate] := alternatives.filter (·.key == some key) | return false
  let locations := candidateLocations tree
  let tokens := (PhraseStructure.Tree.yield tree).map SourceComponent.text
  let spelling := fun (span : CandidateSpan) =>
    String.join ((tokens.drop span.1).take (span.2 - span.1))
  let matchesEndpoint := fun (ref : Lean.Name) (expected : String) =>
    match locations.filter (fun (_, label) => hasSyntaxReference label ref) with
    | [(span, _)] => spelling span == expected &&
        ((locations.map Prod.fst).filter (fun other => spelling other == expected)).eraseDups == [span]
    | _ => false
  let matchesList := fun (refs : List Lean.Name) (expected : List String) =>
    refs.length == expected.length && (refs.zip expected).all (fun (ref, text) => matchesEndpoint ref text)
  return candidate.modifiers.length == modifiers.length &&
    (candidate.modifiers.zip modifiers).all (fun (refs, texts) => matchesList refs texts) &&
    matchesList candidate.fromTargets current && matchesEndpoint candidate.target target

/-- Verify the structural candidate on this tree before looking up its typed
model. A syntax-only candidate is visible but explicitly unavailable to reasoning.
The caller supplies the tree for the selected edition. -/
def ClauseTree.selectSyntaxModel {Component : Type u} {Model Input Output : Type} (tree : ClauseTree Component) (key : Option Lean.Name)
    (defaultModel : Model) {observe : Model → Input → Output}
    (alternatives : List (SyntaxModelAlternative defaultModel observe)) :
    Except SyntaxSelectionError Model := do
  let some name := key | return defaultModel
  let candidates ← tree.checkedSyntaxCandidates
  unless candidates.any (fun candidate => candidate.key == some name) do throw .unknownCandidate
  match alternatives.filter (·.key == name) with
  | [alternative] => return alternative.model
  | [] => throw .noRuleForCandidate
  | _ => throw .invalidCandidateTree

private def validateSyntaxReferences (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.syntaxReferenceProblems
  unless problems.isEmpty do
    throwError "{key}: {String.intercalate "; " problems}"

def ClauseTree.layout (node : ClauseTree Component) : Layout :=
  let resolve := fun (name : Lean.Name) =>
    match node.syntaxReferenceMatches name with
    | [part] => some (String.join (PhraseStructure.Tree.yield part |>.map SourceComponent.text))
    | _ => none
  (node.fold fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
      (children : List (Layout × Bool × List (SourceComponent Component))) =>
    let tokens := label.terminal?.toList.map (·.2) ++ children.flatMap (·.2.2)
    let alternatives := (label.cat.note.toList.flatMap (·.syntaxCandidates)).filterMap fun candidate => do
      let modifiers ← if candidate.modifiers.isEmpty then
        some [String.join (tokens.map SourceComponent.text)]
        else candidate.modifiers.mapM fun refs => (refs.mapM resolve).map String.join
      let target ← resolve candidate.target
      let evidence ← match candidate.separator with
        | some name => (resolve name).map fun text => s!"前两项之间有「{text}」，"
        | none => some ""
      let subjects := String.join (modifiers.map fun text => s!"「{text}」")
      let action := if modifiers.length == 1 then "也可直接修饰" else "并列修饰"
      pure ("句法候选（非默认）", s!"{subjects}{action}「{target}」。{evidence}{candidate.reason}")
    let note := if alternatives.isEmpty then label.cat.note else
      let note := label.cat.note.getD { description := "" }
      some { note with scope := note.scope ++ alternatives }
    let layout := match ClauseTree.reviewPhraseKind label (children.any (·.2.1)) with
      | some kind => .phrase kind (children.map Prod.fst) note
      | none => label.cat.tokenLayout
    let layout := match label, label.cat.linguistic with
      | .phrase _ kind, some category => Layout.native category (some kind) layout (dependency := label.cat.dependency)
      | .terminal _ _, some category => Layout.native category none layout note label.cat.dependency
      | _, _ => layout
    (layout, label.cat.dependency == some .conj, tokens)).1

/-- Bind the already-typed value to the selected tree. Only a missing
occurrence gives explicit absence; ambiguity or a role mismatch is an error. -/
def ClauseTree.boundValueAt (node : ClauseTree Component)
    (anchor : Anchor) (value : Value) : Option (Option Value) :=
  match node.layout.requiredAnchors.filter (fun found => found.slot == anchor.slot) with
  | [] => some none
  | [found] => if found == anchor then some (some value) else none
  | _ => none

/-- An edition-selected action marker must be on its actual source word.
Missing slots remain absent, while a moved or duplicated slot fails closed. -/
def ClauseTree.boundWordValueAt (node : ClauseTree Component)
    (anchor : Anchor) (spelling : String) (value : Value) : Option (Option Value) := do
  match ← node.boundValueAt anchor value with
  | none => return none
  | some bound =>
    let [(_, word)] := (PhraseStructure.Tree.terminals node).filter (fun (category, _) =>
      category.tokenLayout.requiredAnchors.any (fun candidate => candidate.slot == anchor.slot))
      | none
    guard (word.text == spelling)
    return some bound

/-- A first conjunct may enter or leave the phrase between printings.
Only direct, selected siblings can turn a lexical phrase into a coordination. -/
def Anchor.inSelection (a : Anchor) (hasConjunct : Bool) : Anchor :=
  if hasConjunct && a.role != .sentence then { a with role := .coordination } else a

/-- Specialize both copies of the lexical anchor after edition filtering.
The role kept by the reader is independent of this assembled occurrence. -/
def ClauseTree.selectConjuncts (tree : ClauseTree Component) : ClauseTree Component :=
  if !tree.children.any (·.value.cat.dependency == some .conj) then tree else
    RoseTree.node tree.value (tree.children.map fun child =>
      match child.value with
      | .terminal cat word =>
        match cat.anchor, cat.tokenLayout with
        | some a, .anchored b =>
          if a == b then
            let selected := a.inSelection true
            RoseTree.node (.terminal { cat with anchor := some selected, tokenLayout := .anchored selected } word) child.children
          else child
        | _, _ => child
      | _ => child)

/-- Actual lexical occurrences indexed once for a retained sentence evaluation.
Keep every duplicate and the independently computed direct-parent roles. -/
def ClauseTree.localAnchorIndex (tree : ClauseTree Component) :
    List (Anchor × Option PhraseKind × Option PhraseKind × Bool) :=
  tree.subtrees.flatMap fun parent =>
    let coordinated := parent.children.any (·.value.cat.dependency == some .conj)
    let role := ClauseTree.reviewPhraseKind parent.value coordinated
    let base := ClauseTree.reviewPhraseKind parent.value false
    parent.children.filterMap fun child =>
      child.value.cat.anchor.map fun actual => (actual, role, base, coordinated)

/-- Match the authored role against the indexed selected occurrence. Missing,
ambiguous and misattached slots retain their different outcomes. -/
def ClauseTree.localIndexedValueAt
    (index : List (Anchor × Option PhraseKind × Option PhraseKind × Bool))
    (anchor : Anchor) (value : Value) : Option (Option Value) := do
  match index.filter (fun hit => hit.1.slot == anchor.slot) with
  | [] => return none
  | [(actual, some role, base, coordinated)] =>
    let selected := anchor.inSelection coordinated
    guard (actual == selected && role == selected.role)
    guard (anchor.role == .coordination || base == some anchor.role)
    return some value
  | _ => none

/-- Read only a direct lexical child of its actual parent. -/
def ClauseTree.localValueAt (tree : ClauseTree Component) (anchor : Anchor) (value : Value) :
    Option (Option Value) :=
  ClauseTree.localIndexedValueAt tree.localAnchorIndex anchor value

/-- An edition-selected node, retaining the spelling, typed binding, and
whether the author attached the phrase as a modifier. -/
structure SelectedNode (Value : Type u) where
  spelling : String := ""
  binding : Option Value := none
  isModifier : Bool := false
  adjunctDistribution : AdjunctDistribution := .unresolved
  sourceAddress : Option (Nat × CnLaw.LawSource.ArticlePosition) := none
  isPunctuation : Bool := false
  isCoordinator : Bool := false

/-- A typed numbered phrase can determine the enclosing sentence model.
The evaluator receives only edition-selected values and their actual anchors. -/
class NumberedSentence (Context Operand : Type) (Value : outParam Type) where
  conclusion : String
  scopeNote : String
  evaluate : Context → List (String × RoseTree (SelectedNode Operand)) → Option Value

/-- Preserve the actual item order and phrase boundaries for a typed collection.
Readers identify words in the selected tree before this projection; punctuation
and scopes come from that same tree. -/
def ClauseTree.numberedSelection (tree : ClauseTree Component)
    (members : List (Anchor × Value)) :
    Option (List (String × RoseTree (SelectedNode Value))) := do
  let Reader := List (Anchor × Value) → RoseTree (SelectedNode Value) × List (Anchor × Value)
  let project := tree.fold (β := Reader) fun label children remaining =>
      let (payload, remaining) := match label, remaining with
        | .terminal cat word, _ =>
          let token : SelectedNode Value :=
            { spelling := word.text
              isPunctuation := cat.linguistic == some (.lex .PUNCT)
              isCoordinator := cat.linguistic == some (.lex .CCONJ) }
          match remaining with
          | (anchor, value) :: rest =>
            if cat.anchor.any (fun actual => Anchor.slot actual == Anchor.slot anchor) then
              ({ token with binding := some value }, rest)
            else (token, remaining)
          | [] => (token, [])
        | .phrase category kind, _ =>
          ({ isModifier := kind == .adjunction
             adjunctDistribution := (category.note.map (·.adjunctDistribution)).getD .unresolved
             sourceAddress := category.note.bind (·.sourceAddress) }, remaining)
        | _, _ => ({}, remaining)
      let (projected, rest) := children.foldl (fun (seen, pending) (visit : Reader) =>
        let (child, pending) := visit pending
        (child :: seen, pending)) ([], remaining)
      (RoseTree.node payload projected.reverse, rest)
  let (selected, []) := project members | none
  let item (node : RoseTree (SelectedNode Value)) := do
    let (article, .sentence paragraph sentence path) ← node.value.sourceAddress | none
    let number ← path.getLast?
    guard (node.subtrees.any (·.value.binding.isSome))
    -- Leading punctuation is retained for display. Only the source address
    -- identifies the item, including in an archive with no printed label.
    let label := (node.children.head?.filter (·.value.isPunctuation)).map (·.value.spelling)
    return ((article, paragraph, sentence, path.dropLast), number, label.getD "", node)
  let candidate := selected.subtrees.filterMap fun parent => do
    guard (parent.children.length > 1)
    let items ← parent.children.mapM item
    let (owner, _, _, _) ← items.head?
    guard (items.all (fun (address, _, _, _) => address == owner))
    guard (items.map (fun (_, number, _, _) => number) == List.range' 1 items.length)
    guard ((parent.subtrees.filter (·.value.binding.isSome)).length == members.length)
    return items.map (fun (_, _, label, node) => (label, node))
  let [items] := candidate | none
  return items

/-- Render a boundary note only on a direct, final punctuation leaf of
    the selected sentence. Neither the spelling nor punctuation inside a
    subordinate phrase determines where a sentence ends. -/
def ClauseTree.components (node : ClauseTree Component) : List (SourceComponent Component) :=
  let words := PhraseStructure.Tree.yield node
  if node.value.cat.linguistic != some .S then words else
  match node.children.getLast? with
  | some (.node (.terminal cat _) []) =>
    if cat.linguistic != some (.lex .PUNCT) || cat.dependency.isSome then words else
    words.modify (words.length - 1) fun word =>
      if !word.explanation.isEmpty || !word.scopeFacets.isEmpty then word else
      { word with explanation := "标点位于本句末尾。"
                  scopeFacets := [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩] }
  | _ => words

def ClauseTree.references (source : CnLaw.LawSource.SourceText) (node : ClauseTree Component) :
    List ArticleFieldUse :=
  node.fold fun label children => label.cat.references source ++ children.flatten

private def ClauseTree.standaloneSeparator (node : ClauseTree Component) : Bool :=
  node.value.terminal?.isSome && match node.value.cat.linguistic with
  | some (.lex .CCONJ) | some (.lex .SCONJ) | some (.lex .PUNCT) => true
  | _ => false

/-- A shared-head modifier exposes its directly coordinated members, never
arbitrary descendants. A final particle closes the modifier, not a term part. -/
private def ClauseTree.sharedHeadModifierMembers (node : ClauseTree Component) :
    List (Nat × ClauseTree Component) := Id.run do
  if !(match node.value with | .phrase _ .adjunction => true | _ => false) then
    return []
  let mut members : List (Nat × ClauseTree Component) := []
  let mut position : Nat := 0
  for rawChild in node.children do
    let child : ClauseTree Component := rawChild
    let cat := child.value.cat
    let isParticle := child.value.terminal?.isSome && cat.linguistic == some (.lex .PART)
    if !child.standaloneSeparator && !isParticle then
      members := members ++ [(position, child)]
    position := position + child.components.length
  match members with
  | (_, head) :: next :: rest =>
    if head.value.cat.dependency.isNone &&
        (next :: rest).all (fun (_, child) => child.value.cat.dependency == some .conj) then
      return members
    else return []
  | _ => return []

/-- A segmented export reuses ordinary constituents. A bare conjunction or
punctuation mark separates parts, but is not one of the term's constituents.
A whole constituent may still include internal punctuation or conjunctions. -/
private def termParts (first : Nat) (children : List (ClauseTree Component))
    (selectors : List String) : Except String (List Terminology.SourceSegment) := do
  if selectors.length < 2 then throw "need at least two parts"
  let mut offset := first
  let mut segments : List (Terminology.SourceSegment × Bool) := []
  for child in children do
    let tokens := child.components
    segments := (⟨offset, tokens.length, String.join (tokens.map (·.text))⟩,
      child.standaloneSeparator) :: segments
    for (start, member) in child.sharedHeadModifierMembers do
      let components := member.components
      segments := (⟨offset + start, components.length, String.join (components.map (·.text))⟩,
        false) :: segments
    offset := offset + tokens.length
  let parts ← selectors.mapM fun text => do
    let [(segment, separator)] := segments.filter (fun (segment, _) =>
      segment.text == text && !text.isEmpty && segment.tokenCount > 0)
      | throw s!"part `{text}` must identify one direct constituent or explicit shared-head member"
    if separator then throw s!"part `{text}` is a standalone separator"
    pure segment
  if !(decide (parts.Pairwise (fun a b => a.firstToken + a.tokenCount ≤ b.firstToken))) then
    throw "parts must be distinct and in source order"
  pure parts

def ClauseTree.termPartProblems (node : ClauseTree Component) : List String :=
  node.subtrees.flatMap fun part =>
    part.value.cat.termParts.filterMap fun (term, selectors) =>
      match termParts 0 part.children selectors with
      | .ok _ => none
      | .error problem => some s!"{term.declaration}: {problem}"

private def validateTermParts (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.termPartProblems
  unless problems.isEmpty do
    throwError "{String.intercalate "; " problems}"

/-- AI: Check reference endpoints and segmented exports after selecting each retained tree, but
before layout can hide an unresolvable candidate. Source coverage independently
rejects missing or ambiguous edition branches. -/
private def validateRetainedSyntaxReferences {Edition : Type} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition) (editions : List Edition)
    (syntaxAt : RetainedNode Edition ReviewTypeBinding) : Lean.Elab.Command.CommandElabM Unit := do
  let issues := editions.flatMap fun edition =>
    match family.reference? edition, (syntaxAt edition).join with
    | some ref, some tree =>
        (tree.syntaxReferenceProblems ++ tree.termPartProblems).map fun problem => s!"{ref.key}: {problem}"
    | _, _ => []
  unless issues.isEmpty do
    throwError "{key}: {String.intercalate "; " issues}"

private def segmentedEntries (source : CnLaw.LawSource.SourceText) (first : Nat)
    (children : List (ClauseTree Component))
    (exports : List (Terminology.TermId × List String)) : List Terminology.Entry :=
  exports.filterMap fun (term, selectors) => do
    let parts ← (termParts first children selectors).toOption
    let start ← parts.head?
    return { term := term
             spelling := String.join (parts.map (·.text))
             source := source
             firstToken := start.firstToken
             tokenCount := 0
             declaresTerm := true
             models := []
             sourceSegments := parts }

mutual
  /-- AI: Retain nested term order while taking positions and text from the actual tree. -/
  def ClauseTree.termEntries (source : CnLaw.LawSource.SourceText) (first : Nat) :
      ClauseTree Component → Nat × List Terminology.Entry
    | node@(RoseTree.node label children) =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.termEntriesList source first children
      let spelling := String.join (node.components.map SourceComponent.text)
      let termFirst := (label.cat.note.bind (·.termStartsAt)).map (fun name =>
        inner.filterMap fun entry =>
          if !entry.sourceSegments.isEmpty then none else
          match entry.term.declaration with
          | .str _ suffix => if Lean.Name.mkSimple suffix == name then some entry.firstToken else none
          | _ => none)
      let termSpan := match termFirst with
        | none => some (first, spelling)
        | some [start] => some (start, String.join
            ((node.components.drop (start - first)).map SourceComponent.text))
        | _ => none
      let entries := termSpan.toList.flatMap fun (start, text) =>
        label.cat.terms.map fun (term, declares, models) =>
          ⟨term, text, source, start, last - start, declares, models, [],
            label.cat.ownedOrganization.map Prod.snd, label.cat.lexicalTerm,
            label.cat.interpretationSources, label.cat.ownedOrganization.map Prod.fst, none, [], none, none, false⟩
      let organizations := label.cat.organizationTerm.toList.map fun (term, definition) =>
        ⟨term, spelling, source, first, last - first, true, [], [], some definition, none, [], none, none, [], none, none, false⟩
      let lexical := if !entries.isEmpty then [] else label.cat.lexicalTerm.toList.map fun entry =>
        ⟨⟨entry.declaration⟩, spelling, source, first, last - first, true, [], [], none, some entry, [], none, none, [], none, none, false⟩
      let derived := if label.terminal?.isSome then [] else
        segmentedEntries source first children label.cat.termParts
      (last, organizations ++ lexical ++ entries ++ derived ++ inner)
  def ClauseTree.termEntriesList (source : CnLaw.LawSource.SourceText) (first : Nat) :
      List (ClauseTree Component) → Nat × List Terminology.Entry
    | [] => (first, [])
    | node :: rest =>
      let (next, entries) := node.termEntries source first
      let (last, tail) := ClauseTree.termEntriesList source next rest
      (last, entries ++ tail)
end

/-- AI: Edition-specific presentation is placed at the node that supplies it.
A policy can change its bindings and review prose, never the source text. -/
abbrev EditionReviewPolicy (Component : Type u) :=
  CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component)

private structure IndexedEditionReview (Component : Type u) where
  first : Nat
  last : Nat
  present : EditionReviewPolicy Component
  retained : CnLaw.LawSource.SourceText → List ArticleSubreading

mutual
  private def ClauseTree.indexedEditionReviews {Component : Type u} (first : Nat) :
      ClauseTree Component → Nat × List (IndexedEditionReview Component)
    | RoseTree.node label children =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.indexedEditionReviewsList first children
      (last, inner ++ label.cat.reviews.map fun (policy, retained) =>
        ⟨first, last, policy, retained⟩)
  private def ClauseTree.indexedEditionReviewsList {Component : Type u} (first : Nat) :
      List (ClauseTree Component) → Nat × List (IndexedEditionReview Component)
    | [] => (first, [])
    | node :: rest =>
      let (next, head) := node.indexedEditionReviews first
      let (last, tail) := ClauseTree.indexedEditionReviewsList next rest
      (last, head ++ tail)
end

/-- AI: The same word-level edition policy supplies its separately auditable readings.
The ordered source layout provides the coordinate, not the displayed text. -/
def ClauseTree.editionSubreadings (tree : ClauseTree Component)
    (source : CnLaw.LawSource.SourceText) : List (Nat × ArticleSubreading) :=
  (tree.indexedEditionReviews 0).2.flatMap fun range =>
    if range.first + 1 = range.last then (range.retained source).map (range.first, ·) else []

def ClauseTree.adaptReview {Component : Type u} (tree : ClauseTree Component) (components : List (SourceComponent Component))
    (source : CnLaw.LawSource.SourceText) : List (SourceComponent Component) :=
  let policies := (tree.indexedEditionReviews 0).2
  if policies.isEmpty then components else
    components.zipIdx.filterMap fun (component, index) => do
      let selected ← policies.foldl
        (fun current policy =>
          if policy.first ≤ index && index < policy.last then current.bind (policy.present source) else current)
        (some component)
      return { selected with text := component.text }

/-- AI: Only source-backed candidates may be reattached to a retained version.
The typed pair is attached here, not copied into the word's review value. -/
def ClauseTree.retainedCandidates {Component : Type u} {Case : Type}
    (node : ClauseTree Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  let choices := fun source =>
    if context source then
      candidateAtRetainedSource? inForce source first |>.bind fun a =>
        (candidateAtRetainedSource? inForce source second).map fun b => (a, b)
    else none
  .editionReview node
    (fun source component =>
      if context source then
        match choices source with
        | some _ => some component
        | none => none
      else some (withoutContext component))
    (fun source => match choices source with
      | some (a, b) => [.ofCandidate a, .ofCandidate b]
      | none => [])

/-- AI: Bind a reference to the particular retained reading that uses it,
without making the author reconstruct the candidate or its citation object. -/
def ClauseTree.retainedCitingCandidates {Component : Type u} {Case Value : Type}
    (anchor : Anchor) (word : SourceComponent Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (resolve : CnLaw.LawSource.SourceText → Option (ClauseFieldUse Value))
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  ClauseTree.retainedCandidates
    (.citing anchor word (fun source =>
      match resolve source with
      | none => []
      | some reference =>
        let candidates := if context source then [first, second] else [first]
        candidates.filterMap fun candidate =>
          (candidateAtRetainedSource? inForce source candidate).map fun reading =>
            ArticleFieldUse.of anchor.slot reading reference))
    inForce first second context withoutContext

/-- AI: Edition-dependent explanation scope is attached to the relevant node. -/
private def ClauseTree.offersField (slot field : Lean.Name) (node : ClauseTree Component) : Bool :=
  node.fold fun label children =>
    (label.cat.anchor.any (fun anchor => anchor.slot == slot) && label.cat.fields.contains field) ||
      children.any id

/-- AI: Bind the word, its typed projection and the sentence history at the target declaration. -/
structure AnchoredClauseField (Model Value : Type) where
  private mk ::
  field : ClauseField Model Value
  origin : CnLaw.LawSource.SourceText
  targets : List (LegalModel Model)
  span : Option (Nat × Nat)
  quotation : String

/-- AI: Only the node that declares this field can supply its anchor. -/
def ClauseTree.bindField (tree : ClauseTree Component) (anchor : Anchor)
    (field : ClauseField Model Value) (base : LegalModel Model)
    (targets : List (LegalModel Model)) : AnchoredClauseField Model Value :=
  let texts := tree.components.map SourceComponent.text
  let span := if tree.offersField anchor.slot field.name then
    (tree.layout.tree? texts).bind (·.uniqueSlotSpan? anchor.slot)
    else none
  ⟨field, base.reading.source, targets, span, String.join texts⟩

/-- AI: The citing author supplies no target geometry, field or history separately. -/
def AnchoredClauseField.resolve? (binding : AnchoredClauseField Model Value)
    (citing : CnLaw.LawSource.SourceText) (policy : FieldVersionPolicy := .sameEdition) :
    Option (ClauseFieldUse Value) := do
  let some _ := binding.span | none
  let result ← binding.field.resolve? citing policy binding.targets
  let origin := binding.origin.provision
  let target := result.target.provision
  if binding.quotation == binding.origin.quotation &&
      binding.quotation == result.target.quotation &&
      target.law == origin.law && target.article == origin.article &&
      target.paragraph == origin.paragraph then some result else none

/-- AI: Lower to existing publication/Norm interfaces without refilling any token.
Use kernel reduction for text equality: elaborator reduction can hit the default
recursion limit on long UTF-8 quotations even when the bytes match. -/
def ClauseTree.review (tree : ClauseTree Component)
    (put : ReviewTypeBinding → Component → Component)
    (base : LegalModel Value)
    (nonempty : tree.components.all (fun leaf => !leaf.text.isEmpty) = true := by decide)
    (exactText : String.join (tree.components.map SourceComponent.text) = base.quotation := by decide +kernel)
    (_validTree : (tree.layout.tree? (tree.components.map SourceComponent.text)).isSome = true := by decide) :
    OrderedSourceMapping base Component :=
  tree.layout.bindReview put ⟨tree.components, nonempty, exactText⟩

/-- AI: This is a single typed model, its edition-specific review components and a checked tree. -/
structure ArticleSentence where
  key : Lean.Name
  Value : Type
  model : LegalModel Value
  reviewTokens : List String
  subreadings : List (Nat × ArticleSubreading)
  tree : ReadingTree
  generatedSyntaxModels : (Instant : Type) → List (Nat × GeneratedNodeModel)
  fieldUses : List ArticleFieldUse

/-- Check all typed inheritance requested by this realized layout, independently
of the list of successfully generated models. -/
def ArticleSentence.projectedModelProblems (sentence : ArticleSentence)
    (required : List (Nat × Anchor)) : List String :=
  let tokens := (PhraseStructure.Tree.terminals sentence.tree.tree).zipIdx
  let models := sentence.generatedSyntaxModels Unit
  required.filterMap fun (index, anchor) =>
    let locator := s!"{sentence.key} [{sentence.tree.reading.source.provision.edition}], token {index}, slot {anchor.slot}"
    match tokens.filter (fun ((category, _), _) => category.slot == some anchor.slot) with
    | [((_, word), actual)] =>
      if actual != index || sentence.reviewTokens[index]? != some word then
        some s!"{locator}: inherited model is attached to the wrong source occurrence"
      else
        match models.filter (fun (i, _) => i == index) with
        | [(_, model)] =>
          if model.model.reading.source.provision == sentence.tree.reading.source.provision then
            none
          else some s!"{locator}: inherited model has a different legal source or edition"
        | _ => some s!"{locator}: expected one inherited model"
    | _ => some s!"{locator}: expected one source occurrence"

/-- AI: Get origin token coordinates from the compiled instrument sentence;
an unrelated quotation or moved span fails `InterpretiveSourceSpan.matches`. -/
def ArticleSentence.interpretiveSourceSpan (sentence : ArticleSentence) (excerpt : String) :
    InterpretiveAuthority.InterpretiveSourceSpan :=
  ⟨sentence.reviewTokens, excerpt⟩

abbrev Article (Edition : Type) := Edition → List ArticleSentence

/-- Local endpoints share an event name, never a Lean import of the peer article. -/
inductive BranchChange where
  | retained | revised | split | merged | inserted | removed
  deriving DecidableEq

structure BranchMark where
  group : Lean.Name
  change : BranchChange
  path : List Nat
  deriving DecidableEq

/-- AI: Public provenance for a typed reference; the semantic value remains in its model. -/
structure FieldUseSource where
  citing : CnLaw.LawSource.SourceText
  target : CnLaw.LawSource.SourceText
  field : Lean.Name
  policy : FieldVersionPolicy
  citingSpan : Option (Nat × Nat)
  readingId : String
  readingLabel : String

structure SentenceProjection where
  /-- Navigation in one source projection. After omissions or splits, the same
  position may designate a different quotation. Never reuse a saved review on
  this locator alone: compare the edition, quotation, and reviewed evidence. -/
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  tree : Tree
  fieldUses : List FieldUseSource
  legacyDeclarationKey : Lean.Name
  /-- Only the first printed edition explicitly marked inserted_from. -/
  inserted : Bool := false
  branches : List (CnLaw.Edition.Reference × BranchMark) := []

/-- AI: Compiled syntax rows for a review export; no separate authored source. -/
structure ArticleProjection where
  sentences : List SentenceProjection

/-- Review identity follows source, not Lean bindings. The sentence ordinal is
among the realized sentences of this exact provision and edition, not all articles. -/
private def sourceSentenceKeys (sentences : List ArticleSentence) :
    List (Lean.Name × ArticleSentence) :=
  (sentences.foldl (fun (seen, result) sentence =>
    let p := sentence.tree.reading.source.provision
    let ordinal := ((seen.lookup p).getD 0) + 1
    let key := Lean.Name.num (.str `source p.referenceKey) ordinal
    ((p, ordinal) :: seen, (key, sentence) :: result)) ([], [])).2.reverse

def Article.projectForReview (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (insertions : List (Lean.Name × Option CnLaw.Edition.Reference) := [])
    (branches : List (Lean.Name × List (Edition × Edition × List BranchMark)) := []) [DecidableEq Edition] :
    ArticleProjection :=
  ⟨family.registered.flatMap fun (edition, registered) => (sourceSentenceKeys (article edition)).map fun (key, sentence) =>
    ⟨key, sentence.tree.reading.source, sentence.tree.tree, sentence.fieldUses.map (fun use =>
      ⟨use.reference.citing, use.reference.target, use.reference.field, use.reference.policy,
       sentence.tree.tree.uniqueSlotSpan? use.slot, use.readingId, use.readingLabel⟩), sentence.key,
       insertions.contains (sentence.key, some registered.reference),
       (branches.flatMap fun (name, marks) => if name == sentence.key then
         marks.flatMap (fun (e, peer, ms) => if e == edition then
           (family.reference? peer).toList.flatMap fun ref => ms.map (ref, ·)
         else []) else [])⟩⟩

/-- AI: A reverse edge starts from the exact typed reference. A matching
term, spelling, or candidate proposal alone does not produce an edge. -/
def ArticleProjection.referencesTo (projection : ArticleProjection)
    (target : CnLaw.LawSource.SourceText) (field : Lean.Name) : List FieldUseSource :=
  projection.sentences.flatMap fun sentence =>
    sentence.fieldUses.filter fun use => use.target == target && use.field == field

/-- AI: Keep typed candidates separate from the first-order geometry export.
    The source and word index make the association edition-specific. -/
structure SentenceReadingProjection where
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  subreadings : List (Nat × ArticleSubreading)
  legacyDeclarationKey : Lean.Name

def Article.projectReadings (article : Article Edition) (family : CnLaw.Edition.Family Edition) :
    List SentenceReadingProjection :=
  family.registered.flatMap fun (edition, _) =>
    (sourceSentenceKeys (article edition)).filterMap fun (key, sentence) =>
      if sentence.subreadings.isEmpty then none
      else some ⟨key, sentence.tree.reading.source, sentence.subreadings, sentence.key⟩

def ArticleSentence.checkProjectedModels (editions : List Edition)
    (layoutAt : Edition → Option Layout) (viewAt : Edition → Option ArticleSentence) :
    List String :=
  editions.flatMap fun edition =>
    match layoutAt edition, viewAt edition with
    | none, none => []
    | some layout, some view =>
      view.projectedModelProblems ((layout.indexedProjections 0).2.map (fun (n, p) => (n, p.anchor)))
    | _, _ => ["inherited model: inconsistent realized layout and sentence"]

initialize articleModelCoverageTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `article_projected_model_coverage "Check every requested projected model at its source occurrence"

initialize articleProjectionTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `article_review_projection "Compile a sentence's review syntax and typed references"

/-- AI: Reuse the compiled geometry of the authored words. The equality keeps a
caller from substituting a different layout or an unchecked tree. -/
structure PreparedReviewLayout (layout : Layout) (tokens : List String) where
  tree : Option Tree
  checked : tree = layout.tree? tokens

def Layout.prepareForReview (layout : Layout) (tokens : List String) :
    PreparedReviewLayout layout tokens :=
  ⟨layout.tree? tokens, rfl⟩

/-- AI: The declared source of a review applies to present explanatory fields,
never to the statutory quotation or the compiled value. -/
private def generatedReadingFields (reading : ConceptReading) : ConceptReading :=
  { reading with aiFields :=
    (if reading.conclusion.trimAscii.isEmpty then [] else [.conclusion]) ++
    (if reading.scopeNote.trimAscii.isEmpty then [] else [.scopeNote]) ++
    (if reading.methods.isEmpty then [] else [.methods]) ++
    (if reading.scopeEffect.isNone then [] else [.scopeEffect]) ++
    (if reading.assumptions.isEmpty then [] else [.assumptions]) ++
    (if reading.externalFacts.isEmpty then [] else [.externalFacts]) }

private def generatedComponentFields (component : SourceComponent Component) :
    SourceComponent Component :=
  { component with aiFields :=
    (if component.explanation.trimAscii.isEmpty then [] else [.conclusion]) ++
    (if component.scopeFacets.isEmpty then [] else [.scopeFacets]) }

/-- AI: Select using the same Versioned model and the same adapter as the generated frontend bindings. -/
def ArticleSentence.atEdition? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) {base : LegalModel Value} (versions : Versioned Edition Value)
    (mapping : OrderedSourceMapping base Component) (layout : Layout)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (edition : Edition)
    (interpretations : Component → List ArticleSubreading := fun _ => [])
    (fieldUses : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => [])
    (nodeReadings : CnLaw.LawSource.SourceText → List (Nat × ArticleSubreading) := fun _ => [])
    (prepared : Option (PreparedReviewLayout layout (mapping.components.map SourceComponent.text)) := none)
    (generatedReview : Bool := false) : Option ArticleSentence :=
  match versions.ruleAt? edition with
  | none => none
  | some sourced =>
    let model := if generatedReview then
      { sourced with reading := generatedReadingFields sourced.reading }
      else sourced
    let components := adapt mapping.components model.reading.source
    let tokens := components.map SourceComponent.text
    let tree? := match prepared with
      | some checked =>
        if tokens == mapping.components.map SourceComponent.text then checked.tree
        else layout.tree? tokens
      | none => layout.tree? tokens
    match tree? with
    | none => none
    | some tree =>
      match ReadingTree.bind? tree model.reading with
      | none => none
      | some bound =>
        let selected := nodeReadings model.reading.source ++
          (components.zipIdx.flatMap fun (component, i) =>
            (interpretations component.value).map fun sub => (i, sub))
        let selected := if generatedReview then selected.map fun (i, sub) =>
          (i, { sub with model := { sub.model with reading := generatedReadingFields sub.model.reading } })
          else selected
        let projections := (layout.indexedProjections 0).2
        let generated := fun Instant => projections.filterMap fun (i, node) =>
          (node.generate bound Instant).map (fun value => (i, value))
        some ⟨key, Value, model, tokens, selected, bound, generated,
          fieldUses model.reading.source⟩

/-- AI: Expose the checker view and the typed query from the same checked
model. An edition-specific value need not be extracted from an existential. -/
structure RetainedSentenceBinding (Value : Type) where
  view : ArticleSentence
  model : LegalModel Value
  sameModel : HEq view.model model

/-- AI: Verify the independently sourced edition and quotation before evaluating
the typed model on the selected tree. The same tree supplies review and references. -/
private def ArticleSentence.retainedTreeBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (syntaxAt : RetainedNode Edition Component)
    (readingAt : Edition → Option ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option (RetainedSentenceBinding Value) :=
  match readingAt edition, (syntaxAt edition).join with
  | some reading, some authored =>
    if !Versioned.namedProjectionMatches family reading edition then none else
      let layout := authored.layout
      let source := reading.source
      let leaves := authored.adaptReview authored.components source
      let tokens := leaves.map SourceComponent.text
      match (layout.tree? tokens).bind (fun tree => ReadingTree.bind? tree reading) with
      | none => none
      | some bound =>
        match evaluate edition authored with
        | none => none
        | some value =>
          let projections := (layout.indexedProjections 0).2
          let selected := authored.editionSubreadings source ++
            (leaves.zipIdx.flatMap fun (component, i) =>
              (interpretations component.value).map (i, ·))
          let generated := fun Instant => projections.filterMap fun (i, node) =>
            (node.generate bound Instant).map fun value => (i, value)
          let model : LegalModel Value := ⟨reading, value⟩
          some ⟨⟨key, Value, model, tokens, selected, bound, generated, authored.references source⟩,
            model, HEq.rfl⟩
  | _, _ => none

def ArticleSentence.atRetainedTreeWith? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (syntaxAt : RetainedNode Edition Component)
    (readingAt : Edition → Option ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option ArticleSentence :=
  (retainedTreeBinding? key family syntaxAt readingAt evaluate edition interpretations).map (·.view)

/-- AI: Existing histories use the same checked path with already-bound values. -/
def ArticleSentence.atRetainedTree? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option ArticleSentence :=
  atRetainedTreeWith? key versions.family syntaxAt
    (fun e => (versions.ruleAt? e).map (·.reading))
    (fun e _ => versions.expectedAt? e) edition interpretations

/-- AI: At publication, reject any retained edition with missing, ambiguous or
misaligned syntax. Source text and legal readings come from the typed history. -/
def ArticleSentence.checkedRetainedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (_covered : versions.supported.all (fun edition =>
      family.reference? edition == versions.family.reference? edition &&
      (atRetainedTree? key versions syntaxAt edition).isSome) = true := by decide) :
    Edition → Option ArticleSentence :=
  atRetainedTree? key versions syntaxAt

/-- Independent source evidence and the typed evaluation of the *selected*
syntax. Edition selection must happen before either is used by a query. -/
structure RetainedSource (Edition : Type) (Component : Type u) (Value : Type) where
  readingAt : Edition → Option ConceptReading
  evaluate : Edition → ClauseTree Component → Option Value

/-- A semantic rule supplies its reasoning and typed value. Its source is
bound by the article tree, independently of how the rule is evaluated. -/
structure RetainedInterpretation (Edition : Type) (Component : Type u) (Value : Type) where
  conclusion : String
  scopeNote : String
  evaluate : Edition → ClauseTree Component → Option Value
  methods : List CnLaw.Interpretation.Method := [.literal]

/-- Construct an authored source from its declared address and the selected
syntax. The independent edition text is checked by the corpus verifier. -/
def RetainedSource.fromDeclaredTree {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (addressAt : Edition → Option (CnLaw.ArticleId × String))
    (syntaxAt : RetainedNode Edition Component)
    (interpretation : RetainedInterpretation Edition Component Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let reference ← family.reference? edition
      let (article, paragraph) ← addressAt edition
      let quotation := String.join ((ClauseTree.components tree).map SourceComponent.text)
      return {
        source := CnLaw.LawSource.SourceText.inEdition reference article paragraph quotation
        methods := interpretation.methods
        conclusion := interpretation.conclusion
        scopeNote := interpretation.scopeNote },
   interpretation.evaluate⟩

/-- An edition belongs to a declared source only when exactly one address applies. -/
def RetainedSource.addressInWindows {Edition Address : Type} [DecidableEq Edition]
    (windows : List (List Edition × Address)) (edition : Edition) : Option Address :=
  match windows.filterMap (fun (editions, paragraph) =>
    if editions.contains edition then some paragraph else none) with
  | [paragraph] => some paragraph
  | _ => none

/-- Infer the edition type for the first reading from the law's registered family. -/
def RetainedSource.baseParagraph {Edition : Type} (_ : CnLaw.Edition.Family Edition)
    (paragraphAt : Edition → Option String) (edition : Edition) : String :=
  (paragraphAt edition).getD ""

/-- A model query uses the selected node and authored reading. It does not
construct a review projection or compare the text with an archive. -/
def RetainedSource.declaredModelAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : Edition) : Option (LegalModel Value) :=
  match (syntaxAt edition).join with
  | none => none
  | some tree => do
    guard (editions.contains edition)
    let reading ← source.readingAt edition
    let value ← source.evaluate edition tree
    return ⟨reading, value⟩

def ArticleSentence.declaredViewBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : Edition) :
    Option (RetainedSentenceBinding Value) :=
  if editions.contains edition then
    retainedTreeBinding? key family syntaxAt source.readingAt source.evaluate edition
  else none


/-- AI: Explicit edition links for one retained article, not a search for
matching text across the statute. Each target must resolve in the archive. -/
structure RetainedArchive where
  index : CnLaw.LawSource.PrintedSentenceIndex
  renumberings : List (CnLaw.ArticleId × String × CnLaw.ArticleId) := []

instance : Coe CnLaw.LawSource.PrintedSentenceIndex RetainedArchive :=
  ⟨fun index => ⟨index, []⟩⟩

/-- Keep the original number unless exactly one link says it changed.
A link cannot redirect the base edition, even to identical words. -/
private def retainedNumber? (base : CnLaw.LawSource.Provision)
    (edition : String) (links : List (CnLaw.ArticleId × String × CnLaw.ArticleId)) :
    Option CnLaw.ArticleId :=
  match links.filter (fun row => row.1 == base.article && row.2.1 == edition) with
  | [] => some base.article
  | [(_, _, target)] => if edition == base.edition then none else some target
  | _ => none

/-- Retain the checked model at the exact edition-specific printed address.
The locator alone cannot establish continuity across article numbers. -/
def RetainedSource.atPrintedAddress [DecidableEq Edition] {Value : Type} {Component : Type u}
    (family : CnLaw.Edition.Family Edition) (base : LegalModel Value)
    (locate : CnLaw.Edition.Reference → CnLaw.ArticleId → String →
      Option CnLaw.LawSource.SourceText)
    (links : List (CnLaw.ArticleId × String × CnLaw.ArticleId) := []) :
    RetainedSource Edition Component Value :=
  ⟨fun edition => do
      let ref ← family.reference? edition
      let number ← retainedNumber? base.provision ref.key links
      let source ← locate ref number base.quotation
      guard (source.provision.law == .registered ref.instrument &&
        source.provision.law == base.provision.law &&
        source.provision.edition == ref.key &&
        source.provision.article == number &&
        !source.provision.paragraph.isEmpty &&
        (ref.key != base.provision.edition || source.provision.paragraph == base.provision.paragraph) &&
        source.quotation == base.quotation)
      return { base.reading with source := source },
   fun _ _ => some base.expected⟩

/-- AI: The selected edition tree supplies exact wording; the independent
archive supplies its printed address. No reuse by normalized text, ambiguous
locations, or a guessed previous paragraph. Evaluation still uses the checked
tree, not a model copied from the source index. -/
def RetainedSource.fromPrintedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition) (archive : CnLaw.LawSource.PrintedSentenceIndex)
    (article : CnLaw.ArticleId) (syntaxAt : RetainedNode Edition Component)
    (conclusion scopeNote : String) (evaluate : Edition → ClauseTree Component → Option Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let reference ← family.reference? edition
      let quotation := String.join ((ClauseTree.components tree).map SourceComponent.text)
      let source ← archive.find? reference article quotation
      return { source := source, methods := [.literal], conclusion := conclusion, scopeNote := scopeNote },
   evaluate⟩

def RetainedNode.printedArticle? {Edition : Type} [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition) (archive : CnLaw.LawSource.PrintedSentenceIndex)
    (editions : List Edition) (syntaxAt : RetainedNode Edition ReviewTypeBinding) :
    Option CnLaw.ArticleId := do
  let articles ← editions.mapM fun edition => do
    let reference ← family.reference? edition
    let some tree := (syntaxAt edition).join | none
    let text := String.join (tree.components.map SourceComponent.text)
    let [(article, _)] := archive.rows.filter (fun (_, sentences) =>
      sentences.any fun (quote, places) =>
        quote == text && places.any (fun (dates, _) => dates.contains reference.key)) | none
    let _ ← archive.find? reference article text
    pure article
  let [article] := articles.eraseDups | none
  return article

/-- AI: Bind explicit terms in a versioned tree to a shared right endpoint.
Only absent left slots can be omitted; every relation word and reference must
be present, and the references must point to the same typed endpoint.
When supplied, each relation must also bind its own source-level role; the
ordered role projections witness the selected endpoint and predicate. A
reader that substitutes either field invalidates the entire binding. -/
def RetainedInterpretation.binaryRelations {Edition Left Right Relation : Type}
    [DecidableEq Left] [DecidableEq Right] [DecidableEq Relation]
    (conclusion scopeNote : String)
    (lefts : List (ClauseTree ReviewTypeBinding → Option (Option Left)))
    (right : ClauseTree ReviewTypeBinding → Option (Option Right))
    (verbs : List (ClauseTree ReviewTypeBinding → Option (Option Relation)))
    (references : List (ClauseTree ReviewTypeBinding → Option (Option Right)))
    (universal : Option (ClauseTree ReviewTypeBinding → Option (Option ScopeQuantifier)) := none)
    (roles : List (ClauseTree ReviewTypeBinding →
      Option (Option (Right → Relation → CnLaw.Objects.PropertyAttribution Right Relation))) := []) :
    RetainedInterpretation Edition ReviewTypeBinding
      (List (CnLaw.Objects.ObjectRelation Bool (Left ⊕ Right) Relation)) where
  conclusion := conclusion
  scopeNote := scopeNote
  methods := [.literal, .systematic]
  evaluate := fun _ tree => do
      let [subject, predicate, _] := tree.children | none
      guard (subject.value.cat.linguistic == some (.lex .NOUN) &&
        predicate.value.cat.linguistic == some (.lex .VERB))
      let members := subject.children.filter fun node => node.value.cat.linguistic != some (.lex .PUNCT)
      guard (members.all fun node => node.children.isEmpty && node.value.cat.linguistic == some (.lex .NOUN))
      let clauses := predicate.children.filter fun node => node.value.cat.linguistic == some (.lex .VERB)
      let first :: rest := clauses | none
      guard (first.value.cat.dependency != some .conj &&
        rest.all fun clause => clause.value.cat.dependency == some .conj)
      guard (clauses.length == verbs.length && rest.length == references.length)
      if let some marker := universal then
        let head :: _ := predicate.children | none
        guard (head.value.cat.linguistic == some (.lex .ADV))
        let quantifier ← (marker head).join
        guard (quantifier == .universal)
      -- A subject reader appearing in any predicate is a misplaced or
      -- duplicate member, even if that reader is optional in this edition.
      guard ((← lefts.mapM (· predicate)).all Option.isNone)
      let selected ← members.mapM fun member => do
        let [value] := (← lefts.mapM (· member)).filterMap id | none
        return value
      guard (!selected.isEmpty && selected.eraseDups.length == selected.length)
      let endpoint ← (right first).join
      let modes ← (verbs.zip clauses).mapM fun (reader, clause) => (reader clause).join
      let refers ← (references.zip rest).mapM fun (reader, clause) => (reader clause).join
      guard (!modes.isEmpty && refers.all (· == endpoint))
      let pairs ← if roles.isEmpty then
        some (modes.map fun mode => (endpoint, mode))
      else do
        guard (roles.length == modes.length)
        let functions ← (roles.zip clauses).mapM fun (bind, clause) => (bind clause).join
        (functions.zip modes).mapM fun (role, mode) => do
          let linked := role endpoint mode
          guard (linked.subject == endpoint && linked.property == mode)
          return (linked.subject, linked.property)
      return selected.flatMap fun subject => pairs.map fun (right, relation) =>
        ⟨fun isLeft => if isLeft then .inl subject else .inr right, relation⟩

/-- Check that every claimed retained edition supplies an exact tree and its
typed model. The checked sub-tree, not a source span count, is the witness. -/
def ArticleSentence.retainedCoverage {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) : Bool :=
  !editions.isEmpty && editions.all (fun edition =>
    (atRetainedTreeWith? key family syntaxAt source.readingAt source.evaluate edition).isSome)

/-- AI: An authored retained window may not silently shrink to the supplied
history. Only a checked source quotation and typed value produce an edition view. -/
def ArticleSentence.checkedRetainedSourceFor {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component)
    (_covered : retainedCoverage key family editions source syntaxAt = true := by decide) :
    Edition → Option (RetainedSentenceBinding Value) :=
  fun edition => if editions.contains edition then
    retainedTreeBinding? key family syntaxAt source.readingAt source.evaluate edition
  else none

/-- AI: A named edition already covered by the authoring check has a total
typed model accessor. A projection need not redo proof reduction at each use. -/
def ArticleSentence.checkedRetainedModelAt {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : CnLaw.Edition.Selection editions)
    (covered : retainedCoverage key family editions source syntaxAt = true := by decide) : LegalModel Value :=
  let selected := checkedRetainedSourceFor key family editions source syntaxAt covered edition.val
  have ready : selected.isSome = true := by
    unfold retainedCoverage at covered
    have present := List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).2 edition.val edition.property
    simpa [selected, checkedRetainedSourceFor, edition.property, atRetainedTreeWith?] using present
  (selected.get ready).model

/-- AI: Occurrences must follow the verified, selected tree: the same stable
term can move, and a later insertion must not appear in an earlier edition.
This is an edition-specific view, not a second global term declaration. -/
def ArticleSentence.retainedTermEntries [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition)
    (windows : List (CnLaw.Edition.WindowEvidence Edition))
    (syntaxAt : RetainedNode Edition ReviewTypeBinding)
    (verified : Edition → Option ArticleSentence) (edition : Edition) : List Terminology.Entry :=
  match verified edition, (syntaxAt edition).join with
  | some sentence, some node =>
    (node.termEntries sentence.tree.reading.source 0).2.map
      (Terminology.Entry.withRetainedWindows family windows [edition])
  | _, _ => []

/-- AI: Resolve the retained edition before constructing its sentence views. Only the
source-window operation uses day precision; the authored reading filter receives the full instant. -/
def Article.atInstant [DecidableEq Edition] (article : Article Edition)
    (family : CnLaw.Edition.Family Edition) (evidence : List (CnLaw.Edition.WindowEvidence Edition))
    (editions : List Edition) (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ArticleSentence :=
  let day := clock.legalDay instant
  let validReference := fun ref =>
    match family.windowFor? evidence ref with
    | none => false
    | some window => window.validInterval && decide (window.statusAt day = .inForce)
  let active := editions.filterMap fun edition => do
    let ref ← family.reference? edition
    if validReference ref then some (edition, ref) else none
  match active with
  | [(edition, current)] => (article edition).filterMap fun clause =>
      let applies := fun reading =>
        let sourceActive := match reading.source.provision.law with
          | .registered instrument =>
            let ref : CnLaw.Edition.Reference := ⟨instrument, reading.source.provision.edition⟩
            ref == current || validReference ref
          | _ => false
        sourceActive && readingAt reading instant
      if applies clause.model.reading then
        some { clause with subreadings := clause.subreadings.filter (fun sub => applies sub.2.model.reading) }
      else none
  | _ => []

end CnLaw.Syntax

namespace CnLaw.Syntax
open Lean

open Elab Term in
elab "term_declaration_id%" : term => do
  let some name ← getDeclName? | throwError "terminology identity requires a named declaration"
  return mkApp (mkConst ``Terminology.TermId.mk) (toExpr name)

open Elab Term in
private def declaredAuthorityCitations : TermElabM (Array (TSyntax `term)) := do
  let env ← getEnv
  let citations := (env.constants.toList.filterMap fun (name, info) =>
    match info with
    | .defnInfo info => if info.type.isConstOf ``CnLaw.InterpretiveAuthority.AuthoritativeTermCitation then some name else none
    | _ => none).mergeSort Name.quickLt
  citations.toArray.mapM fun name => `(($(quote name), $(mkIdent name)))

open Elab Term in
/-- Compile-time discovery of exact typed citations, including pending instruments.
This query does not by itself establish authority or priority. -/
elab "terminology_authority_citations" : term => do
  let citations ← declaredAuthorityCitations
  elabTerm (← `(([$citations,*] : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)))) none

open Elab Term in
/-- Aggregate only when the catalogue is queried; contributing articles never import it. -/
elab "terminology_index" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if Terminology.indexTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  let citations ← declaredAuthorityCitations
  elabTerm (← `(Terminology.attachAuthoritativeTermCitations (List.flatten [$refs,*]) [$citations,*]))
    (some (mkApp (mkConst ``List [.zero]) (mkConst ``Terminology.Entry)))

/-- AI: A candidate can be attached to a generated node even if that node does not export terminology. -/
initialize formalizedNodePayloadTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `formalized_node_payload "Identify typed payloads generated from authored phrase and word nodes"

open Elab Term in
/-- AI: Accept an actual generated node payload, not an author-supplied string or an arbitrary model. -/
elab "formalized_node_id% " node:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo node
  unless formalizedNodePayloadTag.hasTag (← getEnv) name do
    throwErrorAt node "expected a generated formalized syntax node"
  return toExpr name

namespace NodeCompetition
open CnLaw.Interpretation.NodeObservation

structure Candidate (Facts Instant Answer : Type) where
  key : Lean.Name
  applies : Facts → Instant → Prop
  known : Facts → Instant → Answer → Prop

  knownUnique : ∀ facts instant a b, known facts instant a → known facts instant b → a = b

/-- The node owns its observation, including both applicability and answers.
A certificate need not (and cannot) independently supply a candidate array. -/
structure CanonicalObservation (Model : Type u) where
  Facts : Type
  Instant : Type
  Answer : Type
  observe : Model → Candidate Facts Instant Answer

/-- AI: The syntax node owns its alternatives. This roster does not depend on a
proof report or on whether any of its interpretations are exported as terminology. -/
structure Alternatives (Model : Type u) where
  key : Model → Lean.Name
  first : Model
  second : Model
  remaining : Array Model := #[]
  nonDefault : List Lean.Name := []
  observation : Option (CanonicalObservation Model) := none

def Alternatives.keys (alternatives : Alternatives Model) : Array Lean.Name :=
  (#[alternatives.first, alternatives.second] ++ alternatives.remaining).map alternatives.key

def Alternatives.withObservation (alternatives : Alternatives Model)
    (observe : Model → Candidate Facts Instant Answer) : Alternatives Model :=
  { alternatives with observation := some ⟨Facts, Instant, Answer, observe⟩ }

abbrev Alternatives.observer (alternatives : Alternatives Model) : CanonicalObservation Model :=
  alternatives.observation.getD
    ⟨Unit, Unit, Unit, fun _ => ⟨.anonymous, fun _ _ => False, fun _ _ _ => False,
       fun _ _ _ _ impossible _ => impossible.elim⟩⟩

abbrev Alternatives.observedCandidates (alternatives : Alternatives Model) :
    Array (Candidate alternatives.observer.Facts alternatives.observer.Instant alternatives.observer.Answer) :=
  let candidate := fun model =>
    { alternatives.observer.observe model with key := alternatives.key model }
  alternatives.remaining.toList.foldl (fun acc model => acc.push (candidate model))
    #[candidate alternatives.first, candidate alternatives.second]

/-- AI: Resolve a real declared interpretation. An absent or ambiguous key is
not an instruction to fall back to the first interpretation. -/
def Alternatives.find? (alternatives : Alternatives Model) (key : Lean.Name) : Option Model :=
  match ((#[alternatives.first, alternatives.second] ++ alternatives.remaining).filter
    (fun model => alternatives.key model == key)).toList with
  | [model] => some model
  | _ => none

/-- Resolve one locally requested reading, or the unique unmarked reading.
Unmarked competitors never silently fall back to declaration order. -/
def Alternatives.selected? (alternatives : Alternatives Model) (requested : Option Lean.Name) :
    Option Model :=
  match requested with
  | some key => alternatives.find? key
  | none => match (alternatives.keys.filter fun key => !alternatives.nonDefault.contains key).toList with
    | [key] => alternatives.find? key
    | _ => none

/-- AI: An author supplies each interpretation key and model once; the node
derives its comparison catalogue without a key extractor or an empty tail. -/
def Alternatives.named (first second : String × Model)
    (remaining : Array (String × Model) := #[]) : Alternatives (String × Model) :=
  { key := Lean.Name.mkSimple ∘ Prod.fst, first, second, remaining }

def Alternatives.ofTerminology (first second : Terminology.Candidate Model)
    (remaining : Array (Terminology.Candidate Model) := #[]) : Alternatives (Terminology.Candidate Model) :=
  { key := Terminology.Candidate.key, first, second, remaining }

/-- AI: Export the two existing meanings without naming them again or copying their proofs. -/
def Alternatives.binaryOffers (alternatives : Alternatives Model)
    (node : Lean.Name) (first second distinction : String)
    (context : Model → Option CnLaw.LegalModel.RequiredEditionContext) : List Terminology.Offer :=
  [{ declaration := alternatives.key alternatives.first, proposal := first, proofNode := some node
     requiredContext := context alternatives.first },
   { declaration := alternatives.key alternatives.second, proposal := second, distinction,
     proofNode := some node, requiredContext := context alternatives.second }]

/-- Display metadata follows the actual comparison input, not the original spelling. -/
class WordReviewDomain (Model : Type u) where
  category : String := ""
  requiredContext : CnLaw.LegalModel.ConceptReading → Model → Option CnLaw.LegalModel.RequiredEditionContext := fun _ _ => none

instance (priority := low) : WordReviewDomain Model := {}

open CnLaw.LegalModel in
instance : WordReviewDomain (Terminology.Candidate
    (DatedInterpretation (fun t => ObjectClassificationQuery t ConceptType Identity Subject Property Criterion))) :=
  ⟨"classificationCriterion", fun reading candidate => (candidate.interpret reading).requiredContext⟩

open CnLaw.LegalModel in
/-- The same proof-owned model supplies the word's review link. -/
def wordReview (_ : Alternatives Model) [domain : WordReviewDomain Model]
    (component : SourceComponent ReviewTypeBinding) (model : Lean.Name) :
    ClauseTree ReviewTypeBinding :=
  let category := if component.category.isEmpty then domain.category else component.category
  (ClauseTree.word { component with category }).withReview
    s!"本句对「{component.text}」的竞争解释。" (some model)

/-- AI: A comparison description lives with the pair it describes.
The Lean declaration and candidate keys are derived, not authored twice. -/
structure BinaryReview where
  firstProposal : String
  secondProposal : String
  distinction : String
  furtherProposals : List String := []
  furtherDistinctions : List String := []

def BinaryReview.offers (review : BinaryReview) (alternatives : Alternatives Model)
    (node : Lean.Name) (reading : CnLaw.LegalModel.ConceptReading) [domain : WordReviewDomain Model] : List Terminology.Offer :=
  let context := domain.requiredContext reading
  (alternatives.binaryOffers node review.firstProposal review.secondProposal
    review.distinction context) ++
    (alternatives.remaining.toList.zip review.furtherProposals).zipIdx.map fun ((model, proposal), index) =>
      { declaration := alternatives.key model, proposal, proofNode := some node
        distinction := review.furtherDistinctions[index]?.getD "", requiredContext := context model }

/-- AI: At runtime only the pair of candidate indices is needed. The complete witness
remains a checked proposition, so abstract observations need not be executable. -/
structure Certificate {Facts Instant Answer : Type}
    (candidates : Array (Candidate Facts Instant Answer)) where
  left : Fin candidates.size
  right : Fin candidates.size
  distinct : left ≠ right
  evidence : ∃ facts instant before after,
    (candidates[left]).applies facts instant ∧ (candidates[right]).applies facts instant ∧
    (candidates[left]).known facts instant before ∧ (candidates[right]).known facts instant after ∧
    before ≠ after

/-- Build a comparison when the two known Boolean answers are opposite.
Both readings still need applicability and a proved answer on the same query. -/
def Certificate.opposite {candidates : Array (Candidate Facts Instant Bool)}
    (left right : Fin candidates.size) (distinct : left ≠ right)
    (facts : Facts) (instant : Instant) (before : Bool)
    (leftApplies : candidates[left].applies facts instant)
    (rightApplies : candidates[right].applies facts instant)
    (leftKnown : candidates[left].known facts instant before)
    (rightKnown : candidates[right].known facts instant (!before)) :
    Certificate candidates :=
  ⟨left, right, distinct, facts, instant, before, !before,
    leftApplies, rightApplies, leftKnown, rightKnown, by cases before <;> decide⟩

structure Coverage where
  private mk ::
  candidates : Array Lean.Name
  certified : Array (Nat × Nat)

/-- AI: This inventory comes from typed certificates; it does not inspect terminology exports. -/
def coverage (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) : Coverage :=
  ⟨candidates.map (·.key), certificates.map fun cert =>
    (min cert.left.val cert.right.val, max cert.left.val cert.right.val)⟩

/-- AI: Enumerate each unordered pair once, including non-adjacent interpretations. -/
def missingPairs (record : Coverage) : Array (Lean.Name × Lean.Name) := Id.run do
  let certified : Std.HashSet (Nat × Nat) := record.certified.foldl (fun s pair => s.insert pair) {}
  let mut missing := #[]
  for left in [:record.candidates.size] do
    for right in [left + 1:record.candidates.size] do
      unless certified.contains (left, right) do
        if let (some a, some b) := (record.candidates[left]?, record.candidates[right]?) then
          missing := missing.push (a, b)
  return missing

/-- AI: The pair direction is the direction of the checked certificate,
not the normalized order used to count obligations. -/
structure ProofSource where
  left : Lean.Name
  right : Lean.Name
  fragment : Option String

/-- AI: Compiled, heterogeneous node report, without duplicate evaluator declarations. -/
structure Report where
  private mk ::
  node : Lean.Name
  pairs : Coverage
  sources : Array ProofSource

private def ofNode (node : Lean.Name) (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) (fragments : Array (Option String)) : Report :=
  let sources := certificates.mapIdx fun index cert =>
    ⟨candidates[cert.left].key, candidates[cert.right].key, (fragments[index]?).join⟩
  ⟨node, coverage candidates certificates, sources⟩

def Report.proofSourcesJson (report : Report) : List Lean.Json :=
  report.sources.toList.map fun source => Lean.Json.mkObj [
    ("node", Lean.toJson report.node.toString),
    ("left", Lean.toJson source.left.toString), ("right", Lean.toJson source.right.toString),
    ("fragment", Lean.toJson source.fragment)]

def Report.problems (report : Report) : Array String := Id.run do
  let mut seen : Std.HashSet Lean.Name := {}
  let mut errors := #[]
  for key in report.pairs.candidates do
    if seen.contains key then
      errors := errors.push s!"{report.node}: duplicate interpretation {key}"
    seen := seen.insert key
  for (left, right) in missingPairs report.pairs do
    errors := errors.push s!"{report.node}: missing checked counterexample between {left} and {right}"
  return errors

/-- AI: Compare compiled reports with alternatives independently found on authored
syntax nodes. A missing whole report is a failure, not an empty list of obligations. -/
def inventoryProblems (expected : List (Lean.Name × Array Lean.Name))
    (reports : List Report) : Array String := Id.run do
  let expectedByNode : Std.HashMap Lean.Name (Array Lean.Name) :=
    expected.foldl (fun result (node, keys) => result.insert node keys) {}
  let mut seen : Std.HashSet Lean.Name := {}
  let mut errors : Array String := #[]
  for report in reports do
    if seen.contains report.node then
      errors := errors.push s!"Duplicate syntax node: {report.node}"
    seen := seen.insert report.node
    match expectedByNode[report.node]? with
    | none => errors := errors.push s!"{report.node}: proof report has no declared alternatives"
    | some keys =>
      if keys != report.pairs.candidates then
        errors := errors.push s!"{report.node}: proof candidates differ from declared alternatives"
    errors := errors ++ report.problems
  for (node, _) in expected do
    unless seen.contains node do
      errors := errors.push s!"{node}: declared alternatives have no checked proof report"
  return errors

initialize reportTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `node_competition_report "Collect type-checked coverage at actual formalized syntax nodes"

end NodeCompetition

/-- A reusable value and the registered editions of its defining occurrence. -/
structure Terminology.ExportedModel (Value : Type u) where
  value : Value
  editions : List CnLaw.Edition.Reference

def Terminology.editionRefs [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) : List CnLaw.Edition.Reference :=
  editions.filterMap family.reference?

def Terminology.ExportedModel.covers (model : ExportedModel Value)
    (editions : List CnLaw.Edition.Reference) : Bool :=
  !editions.isEmpty && editions.all model.editions.contains

def Terminology.ExportedModel.reuse (model : ExportedModel Value)
    (editions : List CnLaw.Edition.Reference) (_available : model.covers editions = true) : Value :=
  model.value

def NodeCompetition.Alternatives.accepts (alternatives : Alternatives Model)
    (allowed : List Lean.Name) (preferred : Option Lean.Name) : Bool :=
  !allowed.isEmpty && allowed.eraseDups.length == allowed.length &&
    allowed.all (fun key => (alternatives.find? key).isSome) &&
    preferred.all allowed.contains

/-- Explicit scope preserves the source default if it is still in range.
A choice outside that scope stays unresolved. -/
def NodeCompetition.Alternatives.selectWithin (alternatives : Alternatives Model)
    (allowed : List Lean.Name) (preferred requested : Option Lean.Name)
    (_valid : alternatives.accepts allowed preferred = true) : Option Model :=
  match requested.orElse (fun _ => preferred) with
  | some key => if allowed.contains key then alternatives.find? key else none
  | none =>
    match allowed with
    | [key] => alternatives.find? key
    | _ =>
      (alternatives.selected? none).bind fun model =>
        if allowed.contains (alternatives.key model) then some model else none

/-- AI: A proof report attaches only to a node generated by the formalization syntax. -/
macro "node_competition% " node:ident " using " certificates:term : term => do
  -- Retain the exact inline witness or proof-combinator call for review.
  -- Coverage still comes exclusively from the typed certificates.
  let fragments := match certificates with
    | `(#[$rows,*]) => rows.getElems.map fun row =>
      match row with
      | `(⟨$_left, $_right, $_distinct, $evidence⟩) => evidence.raw.reprint
      | _ => row.reprint
    | _ => #[]
  `(by
    have registered : (NodeCompetition.Alternatives.observation $node).isSome = true := by decide
    exact NodeCompetition.ofNode (formalized_node_id% $node)
      (NodeCompetition.Alternatives.observedCandidates $node) $certificates $(quote fragments))

open Elab Term in
/-- AI: A consumer that imports CnLaw can collect reports across the compiled environment. -/
elab "node_competition_reports" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if NodeCompetition.reportTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``NodeCompetition.Report)))

open Elab Term in
/-- AI: Discover alternatives from the generated node declarations independently of the report tags. -/
elab "node_competition_inventory" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, info) =>
    if formalizedNodePayloadTag.hasTag env name &&
      info.type.getAppFn.isConstOf ``NodeCompetition.Alternatives then some name else none).mergeSort Name.quickLt
  let pairType ← elabType (← `(Lean.Name × Array Lean.Name))
  let entries ← names.mapM fun name => do
    let keys ← elabTerm (← `(NodeCompetition.Alternatives.keys $(mkIdent name))) none
    Meta.mkAppM ``Prod.mk #[toExpr name, keys]
  Meta.mkListLit pairType entries

/-- AI: Use the already checked node certificates, keyed by their generated node IDs. -/
def terminologyJson (index : List Terminology.Entry) (reports : List NodeCompetition.Report) :
    Lean.Json :=
  let proofs := Id.run do
    let mut proofs : Std.HashMap Lean.Name (Array (Lean.Name × Lean.Name)) := {}
    for report in reports do
      let checked := report.pairs.certified.toList.filterMap fun (left, right) => do
        let baseline ← report.pairs.candidates[left]?
        let proposed ← report.pairs.candidates[right]?
        pure (baseline, proposed)
      proofs := proofs.insert report.node (proofs.getD report.node #[] ++ checked.toArray)
    return proofs
  Terminology.toJson index fun node => (proofs.getD node #[]).toList

open Elab Term in
/-- AI: Discover lexical definitions from their owning modules, even before a clause uses them. -/
elab "lexical_catalogue" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if CnLaw.Lexical.catalogueTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  elabTerm (← `(List.flatten [$refs,*])) (some (mkApp (mkConst ``List [.zero])
    (mkConst ``CnLaw.Lexical.Definition)))

open Elab Term in
/-- AI: Discover compiled projections without importing referring articles into
the articles that define their terminology. -/
elab "article_review_projections" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if articleProjectionTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``ArticleProjection)))

open Elab Term in
/-- Enumerate all typed model-coverage entries emitted by formalized_article. -/
elab "article_projected_model_checks" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if articleModelCoverageTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero])
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))))

private def FieldUseSource.toIndexJson (use : FieldUseSource) : Lean.Json :=
  let anchor (source : CnLaw.LawSource.SourceText) :=
    Lean.Json.mkObj [
      ("location", Lean.toJson (Terminology.formatLocation source)),
      ("edition", Lean.toJson source.provision.edition),
      ("quotation", Lean.toJson source.quotation)]
  Lean.Json.mkObj [
    ("citing", anchor use.citing), ("target", anchor use.target),
    ("field", Lean.toJson use.field.toString), ("readingId", Lean.toJson use.readingId),
    ("readingLabel", Lean.toJson use.readingLabel), ("citingSpan", Lean.toJson use.citingSpan),
    ("versionPolicy", Lean.toJson (match use.policy with
      | .sameEdition => "same-edition"
      | .fixed _ => "fixed"))]

def terminologySearchJson (index : List Terminology.Entry) (reports : List NodeCompetition.Report)
    (definitions : List CnLaw.Lexical.Definition)
    (projections : List ArticleProjection := []) : Lean.Json :=
  let uses := projections.flatMap fun projection =>
    projection.sentences.flatMap fun sentence => sentence.fieldUses
  Lean.Json.mkObj [("entries", terminologyJson index reports),
    ("lexicalDefinitions", .arr (definitions.map CnLaw.Lexical.Definition.toJson).toArray),
    ("fieldReferences", .arr (uses.map FieldUseSource.toIndexJson).toArray),
    ("nodeCompetitionProofs", .arr (reports.flatMap NodeCompetition.Report.proofSourcesJson).toArray)]

/-- AI: Run from a scratch module importing the full library, never from a contributing article. -/
macro "#lookup_terminology " word:str : command =>
  `(#eval Terminology.describe terminology_index $word)
syntax (name := articleExportTerm) "export_term " ident (&" models " term:max)? " => " term : term
syntax (name := articleExportTermParts) "export_term " ident "[" str,+ "]" " => " term : term
syntax (name := articleRegisterTermModels)
  "register_term_models " term:max &" models " term:max " => " term : term
syntax "use_term " term:max " => " term : term
macro_rules
  | `(use_term $termId:term => $node:term) => `(ClauseTree.terminology $node $termId false [])

private partial def registersTermModels (tree : Syntax) : Bool :=
  tree.isOfKind `CnLaw.Syntax.articleRegisterTermModels ||
    (match tree with | .node _ _ args => args.any registersTermModels | _ => false)

macro_rules
  | `(register_term_models $termId:term models $catalogue:term => $node:term) =>
    `(ClauseTree.terminology $node $termId false $catalogue)

/-- AI: A relocated definition can retain its published root-qualified declaration
name. Ordinary surface identifiers still belong to their own sentence. -/
private def termExportName (sentence authored : Name) : Name :=
  if (`_root_).isPrefixOf authored then authored else sentence ++ authored

private partial def bindTermExports (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(export_term $name:ident [$parts:str,*] => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let declaration := mkIdentFrom name (termExportName mapping name.getId)
    let entry ← `(@[legal_auxiliary "AI: stable identity of this explicit term export"]
      def $declaration : Terminology.TermId := term_declaration_id%)
    let (lowered, nested) ← bindTermExports mapping body.raw
    let lowered : TSyntax `term := ⟨lowered⟩
    let rendered ← `(ClauseTree.withTermParts $lowered $declaration [$parts,*])
    return (rendered.raw, #[entry] ++ nested)
  if tree.isOfKind `CnLaw.Syntax.articleExportTerm then
    let `(export_term $name:ident $[models $written:term]? => $body:term) := (⟨tree⟩ : TSyntax `term)
      | Macro.throwErrorAt tree "invalid terminology export"
    let catalogue ← match written with
      | some offers => pure offers
      | none => `([])
    let declaration := mkIdentFrom name (termExportName mapping name.getId)
    let entry ← `(@[legal_auxiliary "AI: stable identity of this exported syntax term"]
      def $declaration : Terminology.TermId := term_declaration_id%)
    let (lowered, nested) ← bindTermExports mapping body.raw
    let lowered : TSyntax `term := ⟨lowered⟩
    let rendered ← `(ClauseTree.terminology $lowered $declaration true $catalogue)
    return (rendered.raw, #[entry] ++ nested)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindTermExports mapping child
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

declare_syntax_cat articleSentenceSpec
/-- AI: A sentence may name the reading it declares for reuse by its own nodes
and by a later sentence. A named reading also exposes its retained variants for
the exact family and editions bound by this sentence. -/
private def bindNamedSource (name : TSyntax `ident) (evidence : TSyntax `term)
    (family : TSyntax `ident) (editions : TSyntax `term)
    (articleWindows : Option ((TSyntax `ident) × (TSyntax `term)))
    (commands : Array (TSyntax `command)) :
    MacroM (TSyntax `term × Array (TSyntax `command)) := do
  let declaration ← `(private def $name : CnLaw.LegalModel.ConceptReading := $evidence)
  let retained := mkIdentFrom name (name.getId.str "retained")
  let history ← `(@[legal_auxiliary "AI: apply the sentence's declared retention to its source reading"]
    private def $retained : List CnLaw.LegalModel.ConceptReading :=
      CnLaw.LegalModel.Versioned.readingsForRetainedSource $family $editions $name)
  let commands := (commands.push declaration).push history
  let commands ← match articleWindows with
    | none => pure commands
    | some (registeredFamily, windows) =>
      let context := mkIdentFrom name (name.getId.str "editionContext")
      let context ← `(@[legal_auxiliary "AI: cite this named reading with its exact registered edition window"]
        private def $context
            (witnessed : (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
              ($name).source.provision).isSome = true := by decide) :
            CnLaw.LegalModel.RequiredEditionContext :=
          ⟨($name).source, (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
            ($name).source.provision).get witnessed⟩)
      let retainedWindow := mkIdentFrom name (name.getId.str "retainedWindow")
      let retainedWindow ← `(@[legal_auxiliary "AI: the window of the editions actually retained by this reading"]
        private def $retainedWindow
            (witnessed : (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).isSome = true := by decide) :
            CnLaw.TemporalValidity.ProvisionWindow :=
          (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).get witnessed)
      pure ((commands.push context).push retainedWindow)
  return (⟨name.raw⟩, commands)

private partial def findGeneratedModelField (stx : Syntax) : Option Syntax :=
  if stx.isOfKind `Lean.Parser.Command.structSimpleBinder then some stx
  else stx.getArgs.findSome? findGeneratedModelField

private partial def replaceGeneratedModelFields (fields : Array Syntax) : Syntax → Syntax
  | .node info kind args =>
    if args.size == 1 && args[0]!.isOfKind `Lean.Parser.Command.structSimpleBinder then
      .node info kind fields
    else .node info kind (args.map (replaceGeneratedModelFields fields))
  | other => other

/-- AI: Infer a time-dependent field's type from its already typed node. -/
abbrev composedFieldAt {Field : Type → Type} (_ : (Instant : Type) → Field Instant)
    (instant : Type) : Type := Field instant
declare_syntax_cat articleNodeRole
syntax "root_field" : articleNodeRole
declare_syntax_cat articleFieldExposure
syntax " exposes " (ident)? : articleFieldExposure

syntax (name := articleUseModel) "use_term " ident " as " (articleNodeRole)? ident
  (&" only " "[" term:max,+ "]" (&" default " term:max)?)? " => " term : term

private def modelExportName (termName : TSyntax `ident) : TSyntax `ident :=
  mkIdentFrom termName (termName.getId.str "exportedModel")

private def reuseEditionEvidence (scope : Option (TSyntax `term)) (site : Syntax) :
    MacroM (TSyntax `term) := do
  let some editions := scope |
    Macro.throwErrorAt site "typed use_term requires registered editions"
  return editions

-- The containing tree marks lexical bindings during lowering.
private def articleModelIntro := Lean.Parser.nonReservedSymbol "model" (includeIdent := true)

syntax (name := articleNodeModel)
  atomic(articleModelIntro (articleNodeRole)? ident (":" term)? " := ") term:max
  (" at_slot " term:max)? (articleFieldExposure)? ("," term:max)? " => " term : term

/-- Parentheses from earlier author files are accepted as ordinary Lean grouping. -/
private def articleModelTerm? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `CnLaw.Syntax.articleNodeModel then some ⟨s⟩
  else if let `(($body:term)) := (⟨s⟩ : TSyntax `term) then
    if body.raw.isOfKind `CnLaw.Syntax.articleNodeModel then some body else none
  else none

/-- Follow the explicit interpretation offers and renderer of a model
chain. A term reference or export on a word can interpret its whole tree. -/
private partial def rendersModelTree (term : TSyntax `term) : Bool :=
  match term with
  | `(ClauseTree.word $_:term)
  | `(ClauseTree.projected $_:term $_:term)
  | `(NodeProjection.word $_:term $_:term) => true
  | `(($body:term)) => rendersModelTree body
  | `(model $[$_:articleNodeRole]? $_:ident $[: $_:term]? := $_:term
        $[at_slot $_:term]? $[$_:articleFieldExposure]? $[, $offer:term]? => $body:term) =>
    offer.isSome || rendersModelTree body
  | _ => false

-- Macro-only wrapper marking a model whose renderer belongs to a word.
-- Its child retains the same model syntax used by the author.
private def markWordModel (model : TSyntax `term) : TSyntax `term :=
  ⟨Syntax.node .none `loweredWordModel #[model.raw]⟩

private def wordModel? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `loweredWordModel then some ⟨s[0]⟩ else none

private def checkPhraseModel (tree : TSyntax `term) : MacroM Unit := do
  let `(model $[$role:articleNodeRole]? $_:ident $[: $ty:term]? := $_:term
      $[at_slot $anchor:term]? $[$exposure:articleFieldExposure]? $[, $offer:term]? => $_:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if let some anchor := anchor then
    Macro.throwErrorAt anchor "at_slot belongs to a word model"
  if let some exposure := exposure then
    Macro.throwErrorAt exposure "exposes belongs to a word model"
  if role.isSome && (ty.isNone || offer.isSome) then
    Macro.throwErrorAt tree "a phrase root field needs a type and cannot declare an interpretation offer"

private def lowerNodeModel (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let `(model $[$role:articleNodeRole]? $name:ident $[: $ty:term]? := $value:term
      $[at_slot $anchor:term]? $[$exposure:articleFieldExposure]? $[, $offer:term]? => $body:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if offer.isSome || rendersModelTree body then
    checkPhraseModel tree
    return tree
  let ty ← match ty with
    | some ty => pure ty
    | none => `(type_of% $value)
  return markWordModel (← `(model $[$role:articleNodeRole]? $name:ident : $ty := $value
    $[at_slot $anchor]? $[$exposure:articleFieldExposure]? => $body))

private structure OwnedOrganizationWord where
  id : TSyntax `ident
  key : TSyntax `str
  spelling : TSyntax `str
  /-- A present interpretation list makes this a category, never a concrete OrgId. -/
  categoryReadings : Option (TSyntax `term) := none

-- Internal lowering marker; only a lexical leaf with its own export creates it.
syntax "owned_organization_word% " str " in " term : term

/-- AI: Typed data and model role from the authored node; only words can carry a citation slot. -/
private structure NamedModelWord where
  name : TSyntax `ident
  bound : TSyntax `ident
  type : TSyntax `term
  value : TSyntax `term
  role : Option (TSyntax `articleNodeRole)
  anchor : Option (TSyntax `term)
  field : Option (TSyntax `ident)
  organization : Option OwnedOrganizationWord := none
  exportedTerm : Option (TSyntax `ident) := none

/-- AI: Follow only direct value aliases back to a registered shared definition.
Do not infer names from a type, a free-text category or a computed expression. -/
private partial def mentionsBinding (name : Name) (stx : Syntax) : Bool :=
  stx.getId == name || stx.getArgs.any (mentionsBinding name)

private def organizationNameOf (env : Environment) : Nat → Name → Option (Name × String)
  | 0, _ => none
  | fuel + 1, name =>
    ((CnLaw.Organization.indexedOrganizationName.getParam? env name).map (name, ·)).orElse fun _ => do
      let info ← env.find? name
      let .defnInfo definition := info | none
      let .const target _ := definition.value.consumeMData | none
      organizationNameOf env fuel target

syntax (name := indexedOrganizationWord) "index_shared_organization% " ident " in " term : term

open Elab Term in
@[term_elab indexedOrganizationWord] private def elaborateIndexedOrganizationWord : TermElab
    | `(index_shared_organization% $binding:ident in $node:term), expectedType => do
      let identifier ← realizeGlobalConstNoOverloadWithInfo binding
      let env ← getEnv
      let some (definition, spelling) := organizationNameOf env 16 identifier | elabTerm node expectedType
      elabTerm (← `(ClauseTree.indexOrganization $node $binding $(quote definition) $(quote spelling))) expectedType
    | _, _ => throwUnsupportedSyntax

private partial def isExportedModelWord (s : Syntax) : Bool :=
  (wordModel? s).isSome ||
    (match (⟨s⟩ : TSyntax `term) with
    | `(owned_organization_word% $_:str in $inner:term) | `(($inner:term)) => isExportedModelWord inner.raw
    | _ => false)

private def hasWordReviewValue (fields : TSyntaxArray ``Lean.Parser.Term.structInstField) : Bool :=
  fields.any fun field =>
    let head := field.raw[0][0]
    if head.isIdent then head.getId.eraseMacroScopes.getRoot == `value
    else head.isNatLit? == some 4  -- SourceComponent.value is the fourth field.

/-- AI: Collect and lower named words in source order. No traversal per model field. -/
private partial def lowerNamedModelWords (mapping : Name) (tree : Syntax)
    (words : Array NamedModelWord) (ownedSpelling : Option (TSyntax `str) := none)
    (scope : Option (TSyntax `term) := none) :
    MacroM (Syntax × Array NamedModelWord) := do
  if let some model := articleModelTerm? tree then
    checkPhraseModel model
    if model.raw != tree then
      return ← lowerNamedModelWords mapping model.raw words ownedSpelling scope
  if tree.isOfKind `reusedWordReview then
    let termName : TSyntax `ident := ⟨tree[0]⟩
    let spelling : TSyntax `str := ⟨tree[1]⟩
    let review : TSyntax `term := ⟨tree[2]⟩
    let `({ $fields:structInstField,* }) := review |
      Macro.throwErrorAt review "expected named review fields"
    if hasWordReviewValue fields.getElems then
      Macro.throwErrorAt review "use_term supplies the node value"
    let editions ← reuseEditionEvidence scope termName
    let value ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
    let node ← `(use_term $termName => ClauseTree.word
      ({ text := $spelling, category := "", value := .term $value, $fields,* } :
        CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
    return (node.raw, words)
  if let `(use_term $termName:ident as $role:articleNodeRole $name:ident => $render:term) :=
      (⟨tree⟩ : TSyntax `term) then
    let `({ $fields:structInstField,* }) := render |
      Macro.throwErrorAt render "expected review fields; use_term supplies the node value"
    if hasWordReviewValue fields.getElems then
      Macro.throwErrorAt render "use_term supplies the node value"
    let editions ← reuseEditionEvidence scope tree
    let value ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
    let model := markWordModel (← `(model $role $name : (type_of% $value) := $value => $render))
    let lowered ← `(use_term $termName => $model)
    return ← lowerNamedModelWords mapping lowered.raw words ownedSpelling scope
  if let `(owned_organization_word% $text:str in $body:term) := (⟨tree⟩ : TSyntax `term) then
    return ← lowerNamedModelWords mapping body.raw words (some text) scope
  if let `(export_term $name:ident => $body:term) := (⟨tree⟩ : TSyntax `term) then
    if isExportedModelWord body.raw then
      let (node, words) ← lowerNamedModelWords mapping body.raw words ownedSpelling scope
      let some word := words.back? | Macro.throwErrorAt tree "exported model has no typed word"
      let node : TSyntax `term := ⟨node⟩
      let result ← `(export_term $name => $node)
      return (result.raw, words.pop.push { word with exportedTerm := some name })
  if ownedSpelling.isSome then
    if let `(($body:term)) := (⟨tree⟩ : TSyntax `term) then
      return ← lowerNamedModelWords mapping body.raw words ownedSpelling scope
  if let `(model $role:articleNodeRole $name:ident : $ty:term := $value:term => $body:term) :=
      (⟨tree⟩ : TSyntax `term) then
    let bound := mkIdentFrom name (mapping ++ name.getId)
    return ← lowerNamedModelWords mapping body.raw
      (words.push ⟨name, bound, ty, value, some role, none, none, none, none⟩) ownedSpelling scope
  if let some model := wordModel? tree then
    let `(model $[$role:articleNodeRole]? $name:ident : $ty:term := $value:term
          $[at_slot $anchor:term]? $[$exposure:articleFieldExposure]? => $render:term) := model |
      Macro.throwErrorAt model "invalid named model word"
    let bound := mkIdentFrom name (mapping ++ name.getId)
    let field ← exposure.mapM fun spec => do
      let `(articleFieldExposure| exposes $[$field:ident]?) := spec |
        Macro.throwErrorAt spec "expected a field exposure"
      if let some field := field then return field
      unless role.any (fun r => r.raw[0].getAtomVal == "root_field") do
        Macro.throwErrorAt spec "bare exposes requires a root_field"
      return mkIdentFrom name ((mapping.str "model").str "Shape" ++ name.getId)
    -- AI: The node header already carries the original text and native lexical
    -- category. A typed value can supply just its review fields.
    let render ← match render with
      | `({ $fields:structInstField,* }) =>
        let spelling := mkIdentFrom name `spelling
        let fields ← if hasWordReviewValue fields.getElems then pure fields.getElems else do
          let direct ← `(Lean.Parser.Term.structInstField| value := .term $name)
          pure (fields.getElems.push direct)
        `(({ text := $spelling, category := "", $fields:structInstField,* } :
          CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
      | _ => pure render
    let anchor ← match anchor, field with
      | none, some _ => do
        let key := quote name.getId
        pure (some (← `((⟨$key, .nominal⟩ : Anchor))))
      | _, _ => pure anchor
    let lowered ← match anchor, field with
      | some loc, some field => `(ClauseTree.named $loc (let $name := $bound; $render) [``$field])
      | some loc, none => `(ClauseTree.named $loc (let $name := $bound; $render))
      | none, _ => `(ClauseTree.word (let $name := $bound; $render))
    let organization : Option OwnedOrganizationWord := do
      let spelling ← ownedSpelling
      guard ty.raw.isIdent
      match ty.raw.getId.getString! with
      | "TemporalOrganization" =>
        let `(⟨⟨$key:str⟩⟩) := value | none
        pure { id := mkIdentFrom name (bound.getId.str "organizationId"), key, spelling }
      | "OrganizationCategory" =>
        let `(⟨⟨$key:str⟩, $readings:term⟩) := value | none
        pure ⟨mkIdentFrom name (bound.getId.str "organizationTypeId"), key, spelling, some readings⟩
      | _ => none
    let (lowered, value) ← match organization with
      | some org =>
        if let some readings := org.categoryReadings then
          pure (lowered, ← `(CnLaw.LegalModel.TemporalConcept.mk $(org.id) $readings))
        else pure (← `(ClauseTree.indexOwnedOrganization $lowered $(org.id) ``$bound),
          ← `(CnLaw.Organization.TemporalOrganization.mk $(org.id)))
      | none => pure (← `(index_shared_organization% $bound in (ClauseTree.indexLexical $lowered $bound)),
          value)
    return (lowered.raw, words.push ⟨name, bound, ty, value, role, anchor, field, organization, none⟩)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut collected := words
    for child in args do
      let (lowered, more) ← lowerNamedModelWords mapping child collected none scope
      children := children.push lowered
      collected := more
    return (.node info kind children, collected)
  | other => return (other, words)

/-- AI: The optional offer belongs to this model's own declaration. Its name
is supplied by the compiler, not written again in the terminology list. -/
private def lowerPhraseModel (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax) :
    MacroM (TSyntax `term × TSyntax `command × Option (TSyntax `term)) := do
  let `(model $name:ident $[: $ty:term]? := $value:term $[, $annotation:term]? => $body:term) :=
    (⟨tree⟩ : TSyntax `term) | Macro.throwErrorAt tree "invalid typed phrase"
  let bound := mkIdentFrom name (mapping ++ name.getId)
  let declaration ← match ty with
    | some explicit => `(@[formalized_node_payload, legal_auxiliary "AI: type-checked payload of a syntax phrase"]
        def $bound : $explicit := $value)
    | none => `(@[formalized_node_payload, legal_auxiliary "AI: type-checked payload of a syntax phrase"]
        def $bound := $value)
  -- AI: Open only the typed node names used by this model, within this one
  -- generated declaration. The canonical declaration names do not change.
  let localNames := (inputs.filter fun input =>
    mentionsBinding input.name.getId value.raw ||
      (ty.any fun t => mentionsBinding input.name.getId t.raw)).map (·.name)
  let declaration ← if localNames.isEmpty then pure declaration else
    let origin := mkIdentFrom name mapping
    `(open $origin ($localNames*) in $declaration:command)
  let offer ← annotation.mapM fun (note : TSyntax `term) => do
    let `({ $fields:structInstField,* }) := note |
      Macro.throwErrorAt note "expected named interpretation fields"
    if mentionsBinding `firstProposal note.raw then
      let reading := mkIdentFrom name (mapping.str "reading")
      `(CnLaw.Syntax.NodeCompetition.BinaryReview.offers $note $bound
        (formalized_node_id% $bound) $reading)
    else
      `(([{ declaration := ``$bound, $fields,* }] : List CnLaw.Syntax.Terminology.Offer))
  return (body, declaration, offer)

/-- A proof belongs to its own interpretation node. Expand its source into a
checked report after the article has introduced the cited sentence bindings. -/
private partial def bindOwnedCompetition (localName bound : TSyntax `ident) (stx : Syntax) :
    MacroM Syntax := do
  if let `(node_competition% $node:ident using $proofs:term) :=
      (⟨stx⟩ : TSyntax `term) then
    unless node.getId == localName.getId do
      Macro.throwErrorAt node "the comparison must prove the alternatives of this syntax node"
    return (← `(node_competition% $bound using $proofs)).raw
  match stx with
  | .node info kind children =>
      return .node info kind (← children.mapM (bindOwnedCompetition localName bound))
  | _ => return stx

private partial def collectAuthoredCompetitions (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(model $name:ident $[: $ty:term]? := $value:term ,
      { $fields:structInstField,* } => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let mut review := #[]
    let mut proposedProof : Option (TSyntax `term) := none
    for field in fields.getElems do
      if let `({ $key:ident := $payload:term }) := (← `({ $field:structInstField })) then
        if key.getId == `competition then
          if proposedProof.isSome then Macro.throwErrorAt key "duplicate competition proof"
          proposedProof := some payload
          continue
      review := review.push field
    let (body, nested) ← collectAuthoredCompetitions mapping body.raw
    let body : TSyntax `term := ⟨body⟩
    let bound := mkIdentFrom name (mapping ++ name.getId)
    let body ← if proposedProof.isSome then
        if let `(ClauseTree.word $component:term) := body then
          `(NodeCompetition.wordReview $bound $component (formalized_node_id% $bound))
        else pure body
      else pure body
    let tree ← if review.isEmpty then
      `(model $name:ident $[: $ty:term]? := $value:term => $body:term)
    else
      let note ← `({ $review:structInstField,* })
      `(model $name:ident $[: $ty:term]? := $value:term , $note:term => $body:term)
    let some proof := proposedProof | return (tree.raw, nested)
    let declaration := mkIdentFrom name (bound.getId.appendAfter "Competition")
    let proof : TSyntax `term := ⟨← bindOwnedCompetition name bound proof.raw⟩
    let report ← `(@[node_competition_report, legal_auxiliary "AI: proof authored at its syntax node"]
      def $declaration : NodeCompetition.Report := $proof)
    let owned ← `(example : ($declaration).node = formalized_node_id% $bound := rfl)
    return (tree.raw, #[report, owned] ++ nested)
  match tree with
  | .node info kind children =>
    let mut result := #[]
    let mut reports := #[]
    for child in children do
      let (lowered, next) ← collectAuthoredCompetitions mapping child
      result := result.push lowered
      reports := reports ++ next
    return (.node info kind result, reports)
  | _ => return (tree, #[])

/-- AI: Collect adjacent interpretation declarations at their own node only.
Do not pull a child's interpretation into the enclosing term's index. -/
private partial def phraseModelChain (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command) × Array (TSyntax `term)) := do
  if !tree.isOfKind `CnLaw.Syntax.articleNodeModel then
    return (tree, #[], #[])
  let (body, declaration, offer) ← lowerPhraseModel mapping inputs tree
  let (body, nested, offers) ← phraseModelChain mapping inputs body.raw
  return (body, #[declaration] ++ nested, offer.toArray ++ offers)

private partial def exportedAlternatives (body : TSyntax `term) : List (TSyntax `ident) :=
  if let `(($formalize:term) $_:term) := body then
    if let `(fun $_:ident => $inner:term) := formalize then
      exportedAlternatives inner
    else []
  else if let `(model $name:ident $[: $_:term]? := $_:term $[, $note:term]? => $rest:term) := body then
    let current := if note.any (fun note => mentionsBinding `firstProposal note.raw) then [name] else []
    current ++ exportedAlternatives rest
  else []

/-- Follow an explicit interpretation inheritance edge within this exported subtree.
A child may supply the roster only if it registers models for the inherited term. -/
private partial def inheritedAlternatives (source : Name) (tree : Syntax) :
    List (TSyntax `ident) :=
  if let `(use_term $id:ident => $body:term) := (⟨tree⟩ : TSyntax `term) then
    if id.getId == source then exportedAlternatives body else []
  else if tree.isOfKind `CnLaw.Syntax.articleExportTerm then []
  else tree.getArgs.toList.flatMap (inheritedAlternatives source)

private def alternativesAtExport (body : TSyntax `term) : List (TSyntax `ident) := Id.run do
  if let `(($formalize:term) $node:term) := body then
    if let `(fun $parameter:ident => $callee:ident [$source:ident]) := formalize then
      if callee.getId == parameter.getId.str "inheritInterpretations" then
        return inheritedAlternatives source.getId node.raw
  return exportedAlternatives body

private partial def bindModelPhrases (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax)
    (scope : Option (TSyntax `term) := none) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(use_term $termName:ident as $name:ident
      $[only [$keys:term,*] $[default $preferred:term]?]? => $body:term) :=
      (⟨tree⟩ : TSyntax `term) then
    let editions ← reuseEditionEvidence scope tree
    let inherited ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
    let roster ← `(($inherited).1)
    let reading ← `(($inherited).2)
    let selector ← match keys with
      | none => `(NodeCompetition.Alternatives.selected? $roster)
      | some keys =>
        let allowed ← `(([$keys,*] : List Lean.Name))
        let preferred ← match preferred.join with
          | none => `(none)
          | some key => `(some $key)
        `(fun requested =>
          NodeCompetition.Alternatives.selectWithin $roster $allowed $preferred requested (by decide))
    let rendered ← `(use_term $termName =>
      model $name:ident := (fun (requested : Option Lean.Name) => ($selector requested).map (fun candidate =>
        Terminology.Candidate.interpret candidate $reading)) => $body)
    return ← bindModelPhrases mapping inputs rendered.raw scope
  if let `(export_term $name:ident $[models $written:term]? => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let roster := match written, alternativesAtExport body with
      | none, [roster] => some roster
      | _, _ => none
    let (body, declarations, offers) ← do
      -- An export on a phrase header owns the local form attached to that phrase.
      -- Do not descend into its child nodes when collecting its offers.
      if let `(($formalize:term) $node:term) := body then
        if let `(fun $parameter:ident => $localBody:term) := formalize then
          let (localBody, declarations, offers) ← phraseModelChain mapping inputs localBody.raw
          let localBody : TSyntax `term := ⟨localBody⟩
          let body ← `((fun $parameter:ident => $localBody:term) $node)
          pure (body.raw, declarations, offers)
        else phraseModelChain mapping inputs body.raw
      else phraseModelChain mapping inputs body.raw
    let (body, nested) ← bindModelPhrases mapping inputs body scope
    let body : TSyntax `term := ⟨body⟩
    let catalogue ← match written with
      | none => `([])
      | some list => pure list
    let catalogue ← offers.foldlM (fun current offer => `(($current ++ $offer))) catalogue
    let result ← `(export_term $name models $catalogue => $body)
    let declarations := declarations ++ nested
    let declarations ← match roster, scope with
      | some roster, some editions =>
        let exportedModel := modelExportName (mkIdentFrom name (termExportName mapping name.getId))
        let bound := mkIdentFrom roster (mapping ++ roster.getId)
        let reading := mkIdentFrom name (mapping.str "reading")
        let declaration : TSyntax `command ← `(@[legal_auxiliary "AI: typed reusable model candidates at this export"]
          def $exportedModel := (⟨($bound, $reading), $editions⟩ : Terminology.ExportedModel _))
        pure (declarations.push declaration)
      | _, _ => pure declarations
    return (result.raw, declarations)
  if let `(use_term $termId:term => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let (body, declarations, offers) ← phraseModelChain mapping inputs body.raw
    let (body, nested) ← bindModelPhrases mapping inputs body scope
    let body : TSyntax `term := ⟨body⟩
    let rendered ← if offers.isEmpty then `(use_term $termId => $body) else
      let initial ← `([])
      let catalogue ← offers.foldlM (fun current offer => `(($current ++ $offer))) initial
      `(register_term_models $termId models $catalogue => $body)
    return (rendered.raw, declarations ++ nested)
  if tree.isOfKind `CnLaw.Syntax.articleNodeModel then
    let (body, declaration, offer) ← lowerPhraseModel mapping inputs tree
    if offer.isSome then
      Macro.throwErrorAt tree "place the interpretation inside the term export or reference of its own syntax node"
    let (body, nested) ← bindModelPhrases mapping inputs body.raw scope
    return (body, #[declaration] ++ nested)
  -- Preserve the caller's helper name and resolve local projection references
  -- in this sentence's namespace, like its other generated model names.
  let localRef := fun (ident : TSyntax `ident) =>
    if ident.getId.isAtomic then mkIdentFrom ident (mapping ++ ident.getId) else ident
  if let `(NodeProjection.localWord $node:ident $review:term) := (⟨tree⟩ : TSyntax `term) then
    let head : TSyntax `term := ⟨tree[0]⟩
    return ((← `($head $(localRef node) $review)).raw, #[])
  if let `(NodeProjection.refWord $node:ident $slot:term $review:term) := (⟨tree⟩ : TSyntax `term) then
    let head : TSyntax `term := ⟨tree[0]⟩
    return ((← `($head $(localRef node) $slot $review)).raw, #[])
  if let `(NodeProjection.pairedWord $left:ident $right:ident $slot:term $review:term) :=
      (⟨tree⟩ : TSyntax `term) then
    let head : TSyntax `term := ⟨tree[0]⟩
    return ((← `($head $(localRef left) $(localRef right) $slot $review)).raw, #[])
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindModelPhrases mapping inputs child scope
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

declare_syntax_cat articleEditionScope
syntax " inserted_from " term:max (&" through " term:max)? : articleEditionScope
syntax " retained_from " term:max (&" through " term:max)? : articleEditionScope
declare_syntax_cat articleIndentedLine
syntax (name := articleOpaqueLine) "|" "(" term ")" : articleIndentedLine
declare_syntax_cat articleNodeWindow (behavior := symbol)
syntax (name := articleNodeWindowRetainedFrom)
  &" retained_from " term:max (&" through " term:max)? : articleNodeWindow
syntax (name := articleNodeWindowThrough) &" through " term:max : articleNodeWindow
syntax (name := articleWindowedLeaf) "|" ident str ("." ident)?
  articleNodeWindow (" => " term)? : articleIndentedLine
syntax (name := articleCollectedTerm) "|" ident str (articleNodeWindow)? " use_term " ident
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenLeaf) "|" ident str ("." ident)? : articleIndentedLine
syntax (name := articleWrittenReviewedLeaf) "|" ident str ("." ident)?
  (&" export_term " ident)? (&" condition_input")? " => " term : articleIndentedLine
-- A lexical node may point to one local relation (or the two members it separates).
-- Only distinct, reused source anchors need an explicit slot.
syntax (name := articleWrittenLinkedLeaf) "|" ident str "[" ident (", " ident)? "]"
  (&" at_slot " ident)? colGt "," term:max : articleIndentedLine
-- An empty reference is an explicit request for the direct parent's relation.
-- It is never inferred from the POS or spelling of the leaf.
syntax (name := articleParentRelationLeaf) "|" ident str "[" "]"
  (articleNodeWindow)? (&" at_slot " ident)? (colGt "," term:max)? : articleIndentedLine
-- [-n] starts from the same parent as [] and climbs n more tree edges.
syntax (name := articleAncestorRelationLeaf) "|" ident str "[" "-" num "]"
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenFieldsLeaf) "|" ident str ("." ident)?
  colGt "," term:max : articleIndentedLine
syntax (name := articleWrittenBoundLeaf) "|" ident str "(" ident " := " term ")"
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenReferenceLeaf) "|" ident str "(" ident ")"
  (colGt "," term:max)? : articleIndentedLine
syntax "|" ident "⟨" term "⟩" : articleIndentedLine
declare_syntax_cat articleSourceWindow
syntax &" retained_from " term:max (&" through " term:max)? : articleSourceWindow

declare_syntax_cat articleSourceParagraph
syntax str : articleSourceParagraph
syntax (name := articleSourceParagraphWindows) atomic(
  str articleSourceWindow
  (ppLine colGt &" source " (num)? str articleSourceWindow)+) : articleSourceParagraph

-- Contextual keywords here leave ordinary Lean identifiers available.
declare_syntax_cat articlePhraseExport (behavior := both)
syntax (name := articlePhraseSource) &"source " num articleSourceParagraph : articlePhraseExport
syntax &"collect " ident (" : " term:max)? : articlePhraseExport
syntax articleModelIntro ident " := " term:max : articlePhraseExport
syntax &"export_term " ident ("[" str,+ "]")? : articlePhraseExport
syntax (name := articleIndentedPhrase) withPosition(
  "|" ident ("." ident)* (articleNodeWindow)?
  articlePhraseExport* ("(" ident " := " term ")")? ("[" ident "]")?
  colGt many1Indent(ppLine colEq articleIndentedLine)
  (colGt "," term:max)?) : articleIndentedLine

private def nodeWindowBounds (window : TSyntax `articleNodeWindow) :
    MacroM (Option (TSyntax `term) × Option (TSyntax `term)) :=
  match window with
  | `(articleNodeWindow| retained_from $first:term $[through $last:term]?) =>
    pure (some first, last)
  | `(articleNodeWindow| through $last:term) => pure (none, some last)
  | _ => Macro.throwErrorAt window "expected a node edition window"

private def lowerNativePhrase (tag : TSyntax `ident) (attachment : Option (TSyntax `ident))
    (children : Array (TSyntax `labelledTree)) : MacroM (TSyntax `term) := do
  if tag.getId == `S && attachment.isSome then
    let attachment := mkIdentFrom attachment.get! (`PhraseStructure.Tree.PhraseKind ++ attachment.get!.getId)
    let children ← children.mapM fun child => `(ltree% $child)
    `(ClauseTree.nativeClause $attachment [$children,*])
  else if attachment.isSome || [`NOUN, `VERB, `ADJ, `PROPN].contains tag.getId then
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let attachment := attachment.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let children ← children.mapM fun child => `(ltree% $child)
    `(ClauseTree.nativePhrase $pos $attachment [$children,*])
  else `(ltree% [$tag $children*])

private def lowerDependency (tree : TSyntax `term)
    (relation : Option (TSyntax `ident)) : MacroM (TSyntax `term) :=
  match relation with
  | none => pure tree
  | some rel =>
    let native := mkIdentFrom rel (`UD.DepRel ++ rel.getId)
    `(ClauseTree.withDependency $tree $native)

private def lowerPhraseTags (tag : TSyntax `ident) (marks : Array (TSyntax `ident))
    (children : Array (TSyntax `labelledTree)) : MacroM (TSyntax `term) := do
  let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
  if kinds.size > 1 || relations.size > 1 then
    Macro.throwErrorAt tag "expected at most one attachment and one dependency"
  lowerDependency (← lowerNativePhrase tag kinds[0]? children) relations[0]?

private def positionTerm (spelling : TSyntax `str) : MacroM (TSyntax `term) := do
  match CnLaw.LawSource.ArticlePosition.parse? spelling.getString with
  | some .article => `(CnLaw.LawSource.ArticlePosition.article)
  | some (.paragraph label) => `(CnLaw.LawSource.ArticlePosition.paragraph $(quote label))
  | some (.sentence label ordinal nodes) =>
    `(CnLaw.LawSource.ArticlePosition.sentence $(quote label) $(quote ordinal) $(quote nodes))
  | none => Macro.throwErrorAt spelling "invalid structural source address"

private def ClauseTree.withAuthoredSource (tree : ClauseTree Component) (article : Nat)
    (address : CnLaw.LawSource.ArticlePosition) : ClauseTree Component :=
  ClauseTree.annotate (fun c =>
    let note := c.note.getD { description := "" }
    { c with note := some { note with sourceAddress := some (article, address) } }) tree

private def RetainedNode.withAuthoredSource (node : RetainedNode Edition Component) (article : Nat)
    (addressAt : Edition → Option CnLaw.LawSource.ArticlePosition) : RetainedNode Edition Component :=
  fun edition => do
    match ← node edition with
    | none => return none
    | some tree =>
      match addressAt edition with
      | none => none
      | some address => some (some (tree.withAuthoredSource article address))

private def phraseSource? (spec : TSyntax `articlePhraseExport) :
    Option (TSyntax `num × TSyntax `articleSourceParagraph) :=
  match spec with
  | `(articlePhraseExport| source $article:num $address:articleSourceParagraph) =>
    some (article, address)
  | _ => none

private def withPhraseNote (tree : ClauseTree Component) (note : PhraseReview) :
    ClauseTree Component :=
  ClauseTree.annotate (fun c => { c with note := some note }) tree

private def splitPhraseFields (annotation : TSyntax `term) :
    MacroM (Option (Array (TSyntax ``Lean.Parser.Term.structInstField) × Option (TSyntax `term))) := do
    let `({ $fields:structInstField,* }) := annotation | return none
    let mut regular := #[]
    let mut localBody : Option (TSyntax `term) := none
    for field in fields.getElems do
      if let `({ $key:ident := $body:term }) := (← `({ $field:structInstField })) then
        if key.getId == `formalization then
          if localBody.isSome then Macro.throwErrorAt field "duplicate node formalization"
          localBody := some body
          continue
      regular := regular.push field
    return some (regular, localBody)

private def attachPhraseReview (tree : TSyntax `term)
    (review : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match review with
  | none => pure tree
  | some annotation => do
    let some (regular, localBody) ← splitPhraseFields annotation |
      return ← `(withPhraseNote $tree ($annotation : PhraseReview))
    match localBody with
    | none => `(withPhraseNote $tree ($annotation : PhraseReview))
    | some body =>
      let node ← if regular.isEmpty then pure tree else
        `(withPhraseNote $tree ({ $regular:structInstField,* } : PhraseReview))
      `(($body) $node)

private def wordReview (annotation : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match annotation with
  | some note => pure note
  | none => `(({} : WordReview))

private def reviewedWord [ReviewDomain Object] (spelling : String) (object : Object)
    (review : WordReview) : CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding :=
  classifiedComponent spelling review.explanation object .term review.scopeFacets

/-- AI: The review fields of a word or an explicitly projected word do not
repeat the quotation already bound by the enclosing tree line. -/
private partial def supplyWordReviewText (text : TSyntax `str) (tree : Syntax) : MacroM Syntax := do
  let tree ← match articleModelTerm? tree with
    | some model => pure (← lowerNodeModel model).raw
    | none => pure tree
  if let some model := wordModel? tree then
    let children ← model.raw.getArgs.mapM (supplyWordReviewText text)
    return (markWordModel ⟨model.raw.setArgs children⟩).raw
  let fill (review : TSyntax `term) : MacroM (TSyntax `term) := do
    let `({ $fields:structInstField,* }) := review | return review
    `(({ text := $text, category := "", $fields,* } :
      CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
  let fillProjection (review : TSyntax `term) : MacroM (TSyntax `term) := do
    let `({ $fields:structInstField,* }) := review | return review
    `(({ text := $text, category := "", value := .fromSyntax, $fields,* } :
      CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
  match (⟨tree⟩ : TSyntax `term) with
  | `(use_term $name:ident => { $fields:structInstField,* }) =>
    let review ← `({ $fields:structInstField,* })
    return Syntax.node .none `reusedWordReview #[name.raw, text.raw, review.raw]
  | `(model $name:ident $[: $ty:term]? := $value:term , $offer:term =>
      { $fields:structInstField,* }) =>
    let review ← `({ $fields:structInstField,* })
    let word ← `(ClauseTree.word $(← fill review))
    return (← `(model $name:ident $[: $ty:term]? := $value:term , $offer:term => $word:term)).raw
  | `(NodeProjection.word $node:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $node $(← fillProjection review))).raw
  | `(NodeProjection.refWord $node:ident $slot:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $node $slot $(← fillProjection review))).raw
  | `(NodeProjection.pairedWord $left:ident $right:ident $slot:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $left $right $slot $(← fillProjection review))).raw
  | `(NodeProjection.fixedModifierWord $sentence:term $slot:term $select:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $sentence $slot $select $(← fillProjection review))).raw
  | `(ClauseTree.projected $layout:term $review:term) =>
    return (← `(ClauseTree.projected $layout $(← fill review))).raw
  | `(ClauseTree.word $review:term) =>
    return (← `(ClauseTree.word $(← fill review))).raw
  | _ =>
    match tree with
    | .node info kind children =>
      return .node info kind (← children.mapM (supplyWordReviewText text))
    | other => pure other

/-- AI: Read only explicit terminal spellings, not strings appearing in a
review, model, or proof. The mapping still verifies the compiled yield. -/
private partial def writtenQuotation (stx : Syntax) : String :=
  if stx.isOfKind `CnLaw.Syntax.articleCollectedTerm ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenLinkedLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleParentRelationLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleAncestorRelationLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenBoundLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenReferenceLeaf then
    stx[2].isStrLit?.getD ""
  else String.join (stx.getArgs.toList.map writtenQuotation)

private inductive IndentedParentRelation where
  | projected (name : TSyntax `ident) (pairedMarkers : Bool)
  | pair (first second slot : TSyntax `ident)
  | grammatical (quotation : Option String)

/-- Only named relations on immediate child phrases are coordination members.
Review wrappers, ordinary terminals and nested descendants do not supply a
member. The typed projection checks the actual model values during elaboration. -/
private def directPhraseRelation (line : TSyntax `articleIndentedLine) : Option (TSyntax `ident) :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $_exports:articlePhraseExport*
      ($_name:ident := $_model:term) $[[$_pair:ident]]? $_children:articleIndentedLine* $[, $_note:term]?) =>
    some _name
  | _ => none

private def directConjunct (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $_window:articleNodeWindow
      $[=> $_review:term]?) => dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]?) => dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? , $_note:term) =>
    dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]?
      $[condition_input%$_input]? => $_val:term) =>
    dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $[. $marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_model:term)]? $[[$_pair:ident]]? $_children:articleIndentedLine* $[, $_note:term]?) =>
    marks.any (·.getId == `conj)
  | _ => false

private def hasGrammarRelation (marks : Array (TSyntax `ident))
    (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  marks.any (·.getId == `adjunction) || children.any directConjunct

private partial def containsVersionedNode (stx : Syntax) : Bool :=
  stx.isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom ||
    stx.isOfKind `CnLaw.Syntax.articleNodeWindowThrough ||
    stx.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows ||
    stx[0].getAtomVal == "node_version" || stx.getArgs.any containsVersionedNode

-- A changed descendant does not make its direct parent optional. Require a
-- stable printed child so a phrase made entirely of optional words cannot
-- supply a shared relation in editions where it has no text.
private partial def hasStablePrinting (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $[[$_pair:ident]]? $children:articleIndentedLine* $[, $_review:term]?) =>
    window.isNone && children.any hasStablePrinting
  | _ => !containsVersionedNode line.raw

/-- A single group has one head. Only the final separator may be a
coordinator. No surface token determines grouping or legal meaning.
An unmarked collection additionally needs uniform, fixed lexical members. -/
private def simpleCoordination (children : Array (TSyntax `articleIndentedLine))
    (unmarked : Option Name := none) : Bool :=
  children.size >= 3 && children.size % 2 == 1 &&
    children.toList.zipIdx.all fun (child, index) =>
      let pos := child.raw[1].getId
      if index % 2 == 0 then
        match unmarked with
        | some tag => pos == tag && child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf &&
            child.raw[3].getArgs.isEmpty
        | none => ![`CCONJ, `PUNCT].contains pos && directConjunct child == (index != 0) &&
            hasStablePrinting child
      else
        pos == (if index + 2 == children.size then `CCONJ else `PUNCT) &&
          !containsVersionedNode child.raw &&
          (unmarked.isNone || ((child.raw.isOfKind `CnLaw.Syntax.articleWrittenLeaf ||
            child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf) && child.raw[3].getArgs.isEmpty))

private def flatCollection (line : Syntax) : Bool := Id.run do
  unless line.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return false
  let `(articleIndentedLine| | $tag:ident collect $_:ident $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨line⟩ : TSyntax `articleIndentedLine) | return false
  return [`NOUN, `VERB].contains tag.getId && !containsVersionedNode line &&
    simpleCoordination children (some tag.getId)

private def inferCollectedDependencies (line : Syntax) : Syntax := Id.run do
  unless flatCollection line do return line
  -- Preserve the original tokens, term exports, evidence and source locations.
  let parts := line[7].getArgs.mapIdx fun i child =>
    if i == 0 || i % 2 == 1 then child else
      child.setArg 3 (mkNullNode #[mkAtomFrom child ".", mkIdentFrom child `conj])
  return line.setArg 7 (line[7].setArgs parts)

/-- Only structural words marked by the direct phrase's attachment
can omit a grammatical link. A named projection or pair is a different
choice. A version-specific conjunct alone cannot license a stable link. -/
def directGrammarMarker (owner : Syntax) (pos : Name) : Bool :=
  match (⟨owner⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_:ident $[. $marks:ident]* $[$_:articleNodeWindow]? $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) =>
    if pos == `CCONJ then simpleCoordination children
    else [`PART, `ADP, `DET, `AUX].contains pos && marks.any (·.getId == `adjunction)
  | _ => false

/-- Compile an inherited marker to the same typed projection as an explicitly
named reference, preserving its existing anchor and its own source token. -/
private def inheritParentRelation (parent : Option IndentedParentRelation)
    (line : TSyntax `articleIndentedLine) (owner : Syntax := .missing) :
    MacroM (TSyntax `articleIndentedLine) := do
  -- Reuse the explicit parent expansion, including its source and facets.
  let line ← match line with
    | `(articleIndentedLine| | $tag:ident $text:str) => do
      if directGrammarMarker owner tag.getId then
        `(articleIndentedLine| | $tag $text [])
      else pure line
    | `(articleIndentedLine| | $tag:ident $text:str , { explanation := $note:term }) => do
      if directGrammarMarker owner tag.getId then
        `(articleIndentedLine| | $tag $text [] , { explanation := $note })
      else if tag.getId == `CCONJ then
        Macro.throwErrorAt tag "expected a direct conjunct for the coordinator"
      else pure line
    | _ => pure line
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str [] $[at_slot $slot:ident]? $[, $note:term]?) =>
    match parent with
    | some (.projected name pairedMarkers) =>
      let slot := if pairedMarkers && slot.isNone && [`ADP, `VERB].contains tag.getId then
          let suffix := if tag.getId == `ADP then "Intro" else "Link"
          let stem := (name.getId.getString!.dropSuffix "Ref").toString
          some (mkIdentFrom tag (Name.mkSimple (stem ++ suffix)))
        else slot
      let review ← match note with
        | some review => pure review
        | none => `({ explanation := "" })
      `(articleIndentedLine| | $tag $text [$name] $[at_slot $slot]? , $review)
    | some (.pair first second anchor) =>
      if slot.isSome then Macro.throwErrorAt line "the parent declares the coordination anchor"
      let review ← match note with
        | some review => pure review
        | none => `({ explanation := "" })
      `(articleIndentedLine| | $tag $text [$first, $second] at_slot $anchor , $review)
    | some (.grammatical quotation) =>
      if slot.isSome then Macro.throwErrorAt line "a grammatical relation has no model anchor"
      if [`NOUN, `PROPN, `VERB, `ADJ, `NUM].contains tag.getId then
        Macro.throwErrorAt line "a material token cannot inherit a grammar-only relation as its model"
      let explanation := Syntax.mkStrLit (match quotation with
        | some owner => "标记直接上层「" ++ owner ++ "」的句法关系。"
        | none => "标记直接上层的句法关系。")
      let review ← match note with
        | none => `({ explanation := $explanation })
        | some review => pure review
      let `({ $fields:structInstField,* }) := review |
        Macro.throwErrorAt review "expected named review fields"
      let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
      let marker := mkIdentFrom tag `marker
      let withOwner ← match quotation with
        | some owner =>
          let owner := Syntax.mkStrLit owner
          `({ $marker with scopeFacets := ⟨"所属句法层级", $owner⟩ :: ($marker).scopeFacets })
        | none => pure (⟨marker.raw⟩ : TSyntax `term)
      let node ← `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
        let $marker : CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding :=
          { text := spelling, category := "", value := .fromSyntax, $fields,* }
        ClauseTree.word $withOwner))
      `(articleIndentedLine| | ($node))
    | none => Macro.throwErrorAt line "an inherited relation requires one relation on the direct parent"
  | _ => pure line

private def modelWordName? (s : TSyntax `term) : Option (TSyntax `ident) := do
  let model ← wordModel? s.raw
  match model with
  | `(model $[$_:articleNodeRole]? $id:ident : $_:term := $_:term
      $[at_slot $_:term]? $[$_:articleFieldExposure]? => $_:term) => some id
  | _ => none

private partial def conditionWordName? (s : TSyntax `term) : Option (TSyntax `ident) :=
  match s with
  | `(use_term $_:term => $body:term) => conditionWordName? body
  | `(($body:term)) => conditionWordName? body
  | `(model $[$_:articleNodeRole]? $id:ident $[: $_:term]? := $_:term
        $[at_slot $_:term]? $[$_:articleFieldExposure]? $[, $offer:term]? => $body:term) =>
    if offer.isSome || rendersModelTree body then none else some id
  | _ => modelWordName? s

private partial def selectedWordIds (s : Syntax) : Array (TSyntax `ident) :=
  if let some id := modelWordName? ⟨s⟩ then #[id]
  else
    let model := match (⟨s⟩ : TSyntax `articleIndentedLine) with
      | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
          $[export_term $_export:ident]? $[condition_input%$_input]? => $render:term) => conditionWordName? render
      | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
          $_window:articleNodeWindow => $render:term) => conditionWordName? render
      | _ => none
    match model with
    | some id => #[id]
    | none => s.getArgs.flatMap selectedWordIds

private def selectedWords (s : Syntax) : Array Name :=
  (selectedWordIds s).map (·.getId)

private def coordinationSeparator (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $tag:ident $_text:str)
  | `(articleIndentedLine| | $tag:ident $_text:str => $_binding:term)
  | `(articleIndentedLine| | $tag:ident $_text:str , $_annotation:term)
  | `(articleIndentedLine| | $tag:ident $_text:str [] $[, $_note:term]?) =>
    [`PUNCT, `CCONJ].contains tag.getId
  | _ => false

private def localWord (kind : Name) (node : TSyntax `articleIndentedLine)
    (relation : Option Name := none) : Bool :=
  match node with
  | `(articleIndentedLine| | $pos:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]?
      $[condition_input%$_input]? => $_val:term) =>
    pos.getId == kind && (dep.map (·.getId)) == relation && (selectedWordIds node.raw).size == 1
  | _ => false

private def localPair? (category : Name) (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `articleIndentedLine × TSyntax `articleIndentedLine) := do
  let `(articleIndentedLine| | $pos:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  if marks.any (·.getId != `conj) || window.isSome || name.isSome || pair.isSome then failure
  for spec in exports do
    unless (match spec with | `(articlePhraseExport| export_term $_:ident) => true | _ => false) do failure
  if pos.getId != category || children.any directConjunct then failure
  let #[first, second] := children | none
  return (first, second)

/-- A second verb requires explicit control. A noun in the same position
is the object unless a different dependency was supplied. -/
private def localComplement? (line : TSyntax `articleIndentedLine) : Option UD.DepRel := do
  let (head, dependent) ← localPair? `VERB line
  guard (localWord `VERB head)
  if localWord `NOUN dependent || localWord `NOUN dependent (some `obj) then return .obj
  guard (localWord `VERB dependent (some `xcomp))
  return .xcomp

/-- A modifier precedes its noun, an object follows its verb. -/
private def localMemberShape (category : Name) (line : TSyntax `articleIndentedLine) : Bool :=
  if localWord category line || localWord category line (some `conj) then true
  else if category == `VERB then localComplement? line == some .obj
  else Id.run do
    let some (adj, head) := localPair? category line | return false
    if !localWord `NOUN head || (selectedWordIds adj.raw).size != 1 then return false
    if localWord `NOUN adj (some `compound) || localWord `VERB adj (some `acl) then return true
    match adj with
    | `(articleIndentedLine| | $tag:ident $_:str => $_:term) => return tag.getId == `ADJ
    | `(articleIndentedLine| | $tag:ident . $mark:ident $_:articleIndentedLine* $[, $_:term]?) =>
      return tag.getId == `ADJ && mark.getId == `adjunction
    | _ => return false

/-- A nested object has one overt nominal head. Keep the typed content of
its own adjuncts together. Two unmarked nouns cannot choose each other's role. -/
private partial def nominalFields? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × Array (TSyntax `ident)) := do
  if localWord `NOUN line || localWord `NOUN line (some `conj) then
    let #[key] := selectedWordIds line.raw | none
    return (key, #[])
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  guard (tag.getId == `NOUN && marks.all (·.getId == `conj) && window.isNone &&
    exports.isEmpty && name.isNone && pair.isNone && !children.any directConjunct)
  let mut head := none
  let mut fields := #[]
  for child in children do
    let modifier := match child with
      | `(articleIndentedLine| | $_:ident . $mark:ident $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
        mark.getId == `adjunction
      | _ => localWord `ADJ child || localWord `NOUN child (some `compound) ||
        localWord `VERB child (some `acl)
    if modifier then
      let keys := selectedWordIds child.raw
      guard (!keys.isEmpty)
      fields := fields ++ keys
    else
      guard head.isNone
      let (key, inner) ← nominalFields? child
      head := some key
      fields := fields ++ inner
  return (← head, fields)

/-- Preserve named subgroups and verb–object boundaries in nonuniform
coordinations. A nested coordination contributes its members, never its
entire list as the head of one additional member. -/
private def structuredMembers? (mapping : Name) (parts : Array (TSyntax `articleIndentedLine)) :
    MacroM (Option (TSyntax `term)) := do
  let ref := fun (k : TSyntax `ident) => if mapping.isAnonymous then k else mkIdentFrom k (mapping ++ k.getId)
  let mut rows : Array (TSyntax `term) := #[]
  let verbs := parts.all (fun part => (localPair? `VERB part).isSome)
  for part in parts do
    if let `(articleIndentedLine| | $tag:ident . $mark:ident collect $_:ident $children:articleIndentedLine* $[, $_:term]?) := part then
      unless tag.getId == `NOUN && mark.getId == `conj do return none
      for child in children do
        if coordinationSeparator child then continue
        let some (key, #[]) := nominalFields? child | return none
        let obj := ref key
        rows := rows.push (← `(($obj, [])))
    else
      let (act, object) ← if verbs then do
        let some (verb, object) := localPair? `VERB part | return none
        unless localWord `VERB verb do return none
        let #[key] := selectedWordIds verb.raw | return none
        pure (some (ref key), object)
      else pure (none, part)
      let some (key, fields) := nominalFields? object | return none
      let obj := ref key
      let args := fields.map ref
      if let some action := act then
        rows := rows.push (← `(($action, $obj, [$args,*])))
      else rows := rows.push (← `(($obj, [$args,*])))
  return some (← `([$rows,*]))

/-- A reused phrase with one explicit root projection is a single member.
    Its modifiers and internal word models remain on the subordinate tree. -/
private def memberBindings (line : TSyntax `articleIndentedLine) :
    MacroM (Array (TSyntax `ident)) := do
  if let `(articleIndentedLine| | $_:ident $[. $_:ident]* $_:articlePhraseExport* $_:articleIndentedLine* , $note:term) := line then
    if let some (_, some body) ← splitPhraseFields note then
      if let `(fun $node:ident => use_term $_:term =>
          model root_field $id:ident : $_:term := $_:term => $out:ident) := body then
        if out.getId == node.getId then return #[id]
  return selectedWordIds line.raw

/-- In a fixed coordination each direct member contributes its own typed words,
in printing order. Preserve the member boundary even when a member is itself
a phrase. Never infer a head from a spelling or silently drop a bare member. -/
private def fixedCoordination (mapping : Name) (id : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM (TSyntax `term) := do
  let mut members : Array (TSyntax `term) := #[]
  let parts := children.filter (fun line => !coordinationSeparator line)
  let bindings ← parts.mapM memberBindings
  let mixed := bindings.any (·.size == 1) && bindings.any (·.size == 2)
  let nominal := mixed && parts.all (localMemberShape `NOUN)
  let verbal := mixed && parts.all (localMemberShape `VERB)
  -- If controlled and nominal complements occur together, retain the
  -- actual relation of each member for the caller's legal interpretation.
  let relations := parts.map localComplement?
  let controlled := relations.contains (some .xcomp)
  if !controlled && !nominal && !verbal &&
      bindings.any (·.size > 2) && (bindings.map (·.size)).toList.eraseDups.length > 1 && parts.size >= 2 &&
      (parts.toList.map directConjunct == false :: List.replicate (parts.size - 1) true) then
    if let some rows ← structuredMembers? mapping parts then return rows
  let mut arity := 0
  for line in parts, keys in bindings, relation in relations do
    if directConjunct line == members.isEmpty then
      Macro.throwErrorAt line "expected one initial member followed by .conj members"
    let values := keys.map fun key =>
      if mapping.isAnonymous then key else mkIdentFrom key (mapping ++ key.getId)
    if controlled then
      let #[head, complement] := values |
        Macro.throwErrorAt line "expected one head and one complement per predicate"
      let dep ← match relation with
        | some .obj => `(UD.DepRel.obj)
        | some .xcomp => `(UD.DepRel.xcomp)
        | _ => Macro.throwErrorAt line "expected an object or a controlled complement"
      members := members.push (← `(($head, $dep, $complement)))
      continue
    if nominal || verbal then
      match values with
      | #[head] => members := members.push (← `(($head, none)))
      | #[first, second] =>
        let (head, dependent) := if nominal then (second, first) else (first, second)
        members := members.push (← `(($head, some $dependent)))
      | _ => Macro.throwErrorAt line "expected a single head with at most one local dependent"
      continue
    if values.isEmpty || (!members.isEmpty && arity != values.size) then
      Macro.throwErrorAt line "each coordinated member needs the same nonempty typed structure"
    arity := values.size
    let mut value : TSyntax `term := ⟨values.back!.raw⟩
    for word in values.pop.reverse do
      value ← `(($word, $value))
    members := members.push value
  if members.size < 2 then Macro.throwErrorAt id "expected at least two coordinated members"
  `([$members,*])

/-- A fixed predicate collection can include one named, distributive
modifier and a coordinated predicate directly beside it. The modifier is
then a typed input to the same sentence, not a separately authored list. -/
private def scopedCoordination (tag : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array (TSyntax `articleIndentedLine)) := do
  guard (tag.getId == `VERB)
  let parts := children.filter fun line => match line with
    | `(articleIndentedLine| | $pos:ident $_:str . $dep:ident) =>
      !(pos.getId == `PUNCT && dep.getId == `punct)
    | _ => true
  let (first, predicate) ← match parts with
    | #[first, predicate] => some (first, predicate)
    | #[first, predicate, complement] => do
      -- The object belongs to the predicate, never to its verb list.
      let `(articleIndentedLine| | $pos:ident $_:articleIndentedLine* $[, $_:term]?) := complement | none
      guard (pos.getId == `NOUN)
      some (first, predicate)
    | _ => none
  let `(articleIndentedLine| | $_:ident . $mark:ident
      ($_name:ident := $_:term) $_:articleIndentedLine* , $_:term) := first | none
  guard (mark.getId == `adjunction)
  let `(articleIndentedLine| | $pos:ident $members:articleIndentedLine* $[, $_:term]?) := predicate | none
  guard (pos.getId == tag.getId)
  return members

/-- In a nominal coordination a single prenominal adjunct can qualify
the group. Return the members and the qualifier together, without mixing
the qualifier into the list or selecting a head among multiple bindings. -/
private def fixedNominalGroup (mapping : Name) (id tag : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM (TSyntax `term) := do
  if tag.getId == `NOUN then
    if let some first := children.toList.head? then
      if let `(articleIndentedLine| | $_:ident . $mark:ident $_:articleIndentedLine* $[, $_:term]?) := first then
        -- In “A 的、B 的” both adjuncts are members. Look past the separator.
        let next := children.toList.tail.find? (fun line => !coordinationSeparator line)
        if mark.getId == `adjunction && !next.any directConjunct then
          let #[key] := selectedWordIds first.raw |
            Macro.throwErrorAt first "a shared modifier needs exactly one typed value"
          let qualifier := mkIdentFrom key (mapping ++ key.getId)
          let members ← fixedCoordination mapping id (children.extract 1 children.size)
          return ← `(($members, $qualifier))
  fixedCoordination mapping id children

/-- A bare coordinator can refer only to the unique fixed collection
on its immediate parent. Never search through a nested or versioned phrase.
The source audit uses the same decision as the model expander. -/
def collectionLink? (parent child : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × TSyntax `str) := do
  let (pos, text, explicit) ← match child with
    | `(articleIndentedLine| | $pos:ident $text:str) => some (pos, text, false)
    | `(articleIndentedLine| | $pos:ident $text:str []) => some (pos, text, true)
    | _ => none
  guard (pos.getId == `CCONJ)
  let `(articleIndentedLine| | $_:ident $[. $_:ident]* $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := parent | none
  let #[id] := exports.filterMap (fun spec => match spec with
    | `(articlePhraseExport| collect $id:ident) => some id
    | _ => none) | none
  unless flatCollection parent.raw do
    guard (!containsVersionedNode parent.raw && children.any directConjunct)
    guard (explicit || simpleCoordination children)
  return (id, pos, text)

private partial def lowerIndentedLine (line : TSyntax `articleIndentedLine)
    (mapping : Name := .anonymous) (ancestors : List (Option IndentedParentRelation) := [])
    (path : Name := `inheritedRelation) (shared : Bool := false) :
    MacroM (TSyntax `labelledTree) := do
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str [- $depth:num]
        $[, $note:term]?) =>
    if depth.getNat == 0 then Macro.throwErrorAt depth "use [] for the direct parent"
    let some relation := ancestors[depth.getNat]? |
      Macro.throwErrorAt depth "ancestor reference goes above the authored phrase tree"
    let anchor := mkIdentFrom text path
    let (selected, slot) ← match relation with
      | some (.projected name _) => pure (.projected name false, some anchor)
      | some (.pair first second _) => pure (.pair first second anchor, none)
      | _ => Macro.throwErrorAt depth "the selected ancestor must declare a typed relation"
    let marker ← `(articleIndentedLine| | $tag $text [] $[at_slot $slot]? $[, $note]?)
    lowerIndentedLine (← inheritParentRelation (some selected) marker) mapping ancestors path
  | `(articleIndentedLine| | ($node:term)) => `(labelledTree| ($node))
  | `(articleIndentedLine| | $tag:ident $text:str ($name:ident := $value:term) $[, $review:term]?) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let note ← wordReview review
    let model := markWordModel (← `(model root_field $name : (type_of% $value) := $value =>
      reviewedWord spelling $name $note))
    `(labelledTree| (ClauseTree.writtenTokenUsing $pos $text (fun spelling => $model)))
  | `(articleIndentedLine| | $tag:ident $text:str ($value:ident) $[, $review:term]?) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let note ← wordReview review
    `(labelledTree| (index_shared_organization% $value in
      (ClauseTree.indexLexical (ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
        ClauseTree.word (reviewedWord spelling $value $note))) $value)))
  | `(articleIndentedLine| | $tag:ident $text:str [$reference:ident $[, $second:ident]?]
        $[at_slot $anchor:ident]? , $annotation:term) => do
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let anchor := anchor.map fun id => quote id.getId
    let review ← do
      let `({ $fields:structInstField,* }) := annotation |
        Macro.throwErrorAt annotation "expected named review fields"
      `(({ text := $text, category := "", value := .fromSyntax, $fields,* } :
          CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
    let direct := mkIdentFrom tag `NodeProjection.localWord
    let reused := mkIdentFrom tag `NodeProjection.refWord
    let paired := mkIdentFrom tag `NodeProjection.pairedWord
    let render ← match second, anchor with
      | none, none => `($direct $reference $review)
      | none, some slot => `($reused $reference $slot $review)
      | some second, some slot => `($paired $reference $second $slot $review)
      | some _, none => Macro.throwErrorAt line "give the coordination its own anchor with at_slot"
    `(labelledTree| (ClauseTree.writtenTokenUsing $pos $text (fun _ => $render)))
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]? , $annotation:term) =>
    let `({ $fields:structInstField,* }) := annotation |
      Macro.throwErrorAt annotation "expected named review fields"
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let tree ← `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
      ClauseTree.word ({ text := spelling, category := "", $fields,* } :
        CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding)))
    let tree ← lowerDependency tree relation
    `(labelledTree| ($tree))
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]?
        $[export_term $exported:ident]? $[condition_input%$input]? => $render:term) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    -- The node header supplies the quotation and, when present, the export.
    -- Lower it to the same stable term ID and interpretation collector.
    let render : TSyntax `term := ⟨← supplyWordReviewText text render.raw⟩
    let condition ← input.mapM fun marker =>
      match conditionWordName? render with
      | some name => pure name
      | none => Macro.throwErrorAt marker "condition_input requires a word model on this token"
    let render ← match exported with
      | some id =>
        let render ← if tag.getId == `PROPN || tag.getId == `NOUN then
            `(owned_organization_word% $text in $render)
          else pure render
        `(export_term $id => $render)
      | none => pure render
    let spelling := mkIdentFrom text `spelling
    let tree ← lowerDependency
      (← `(ClauseTree.writtenTokenUsing $pos $text (fun $spelling => $render))) relation
    let tree ← match condition with
      | some key => `(ClauseTree.withConditionInput $tree $(quote key.getId))
      | none => pure tree
    `(labelledTree| ($tree))
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]?) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let tree ← lowerDependency (← `(ClauseTree.writtenToken $pos $text)) relation
    `(labelledTree| ($tree))
  | `(articleIndentedLine| | $tag:ident ⟨$word⟩) => `(labelledTree| [$tag ⟨$word⟩])
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $review:term]?) => do
    let parent ← match name, pair with
      | some _, some anchor =>
        Macro.throwErrorAt anchor "a parent must select exactly one relation for its inherited markers"
      | some name, none =>
        let markers := children.filterMap fun child => match child with
          | `(articleIndentedLine| | $tag:ident $_text:str [] $[, $_note:term]?) => some tag.getId
          | _ => none
        pure (some (.projected name ((markers.filter (· != `PART)) == #[`ADP, `VERB])) : Option IndentedParentRelation)
      | none, some anchor =>
        let members := children.filter fun child =>
          (directPhraseRelation child).isSome || directConjunct child
        let #[left, right] := members |
          Macro.throwErrorAt anchor "a paired parent requires exactly two direct named relations"
        let (some first, some second) := (directPhraseRelation left, directPhraseRelation right) |
          Macro.throwErrorAt anchor "both members of a paired parent must name their relations"
        pure (some (.pair first second anchor))
      | none, none =>
        if hasGrammarRelation marks children then
          pure (some (.grammatical (some (String.join (children.toList.map (writtenQuotation ·.raw))))))
        else pure none
    -- A conjunction linking this collection denotes its actual ordered
    -- members. It does not decide how evidence for those members combines.
    let collections := exports.filterMap fun spec => match spec with
      | `(articlePhraseExport| collect $id:ident) => some id
      | _ => none
    if collections.size > 1 then
      Macro.throwErrorAt line "expected one collection per coordination"
    let governed := if collections.isEmpty then none else scopedCoordination tag children
    let native ← children.mapIdxM fun index (child : TSyntax `articleIndentedLine) => do
      if let some (id, pos, text) := collectionLink? line child then
        let members := mkIdentFrom id (mapping ++ id.getId)
        return ← lowerIndentedLine (← `(articleIndentedLine| | $pos $text ,
          { explanation := "连接本短语内按原文顺序列举的成员。", value := .term $members })) mapping
      lowerIndentedLine (← inheritParentRelation parent child line.raw) mapping (parent :: ancestors) (path.num index)
        (governed.isSome && (directPhraseRelation child).isSome)
    let tree ← lowerPhraseTags tag marks native
    let child ← attachPhraseReview tree review
    let child ← match name, relation with
      | some name, some relation =>
        if shared then
          let some note := review | Macro.throwErrorAt name "expected a distribution reading"
          `(model root_field $name : (type_of% $relation) :=
              (let _ : ($note : PhraseReview).adjunctDistribution = AdjunctDistribution.distributive := by rfl
               $relation) => $child)
        else `(model $name:ident := ($relation:term) => $child:term)
      | _, _ => pure child
    let mut child := child
    if (exports.filterMap phraseSource?).size > 1 then
      Macro.throwErrorAt line "use one source binding per node"
    for spec in exports.reverse do
      match spec with
      | `(articlePhraseExport| source $article:num $address:articleSourceParagraph) =>
        let `(articleSourceParagraph| $position:str) := address
          | Macro.throwErrorAt spec "edition-specific source requires a retained clause"
        let declared ← positionTerm position
        child ← `(ClauseTree.withAuthoredSource $child $article $declared)
      | `(articlePhraseExport| export_term $id:ident [$parts:str,*]) =>
        -- Validate selectors once against the elaborated tree and its exact offsets.
        child ← `(export_term $id [$parts:str,*] => $child)
      | `(articlePhraseExport| export_term $id:ident) =>
        child ← `(export_term $id => $child)
      | `(articlePhraseExport| collect $id:ident) =>
        if mapping.isAnonymous then Macro.throwErrorAt id "expected a fixed sentence owner"
        let values ← fixedNominalGroup mapping id tag (governed.getD children)
        child ← `(model root_field $id : (type_of% $values) := $values => $child)
      | _ => Macro.throwErrorAt spec "invalid phrase term export"
    `(labelledTree| ($child))
  | _ =>
    if line.raw.isOfKind `CnLaw.Syntax.articleParentRelationLeaf then
      Macro.throwErrorAt line "an inherited relation requires one relation on the direct parent"
    Macro.throwErrorAt line "expected a Linglib category or a typed child node"

syntax:max (name := articleIndentedTerm) withPosition(
  "(|" ident ("." ident)* colGt many1Indent(ppLine colEq articleIndentedLine)
  (colGt "," term:max)? ")") : term

private def lowerIndentedTerm (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let `((| $tag:ident $[. $marks:ident]* $children:articleIndentedLine* $[, $review:term]?)) := tree
    | Macro.throwErrorAt tree "expected an indented tree"
  let native ← children.mapIdxM (fun index child => lowerIndentedLine child (path := .num `inheritedRelation index))
  let tree ← lowerPhraseTags tag marks native
  attachPhraseReview tree review

@[macro articleIndentedTerm] private def expandIndentedTerm : Macro :=
  fun stx => return (← lowerIndentedTerm ⟨stx⟩).raw

/-- AI: Lower nested indented phrases before collecting their named model fields,
including phrases inside an explicit Lean expression. -/
private partial def lowerNestedIndentedTerms (tree : Syntax) : MacroM Syntax := do
  if tree.isOfKind `CnLaw.Syntax.articleIndentedTerm then
    let lowered ← lowerIndentedTerm ⟨tree⟩
    lowerNestedIndentedTerms lowered.raw
  else
    match tree with
    | .node info kind children =>
      return .node info kind (← children.mapM lowerNestedIndentedTerms)
    | other => pure other

syntax (name := articleSourceAddressInForce) withPosition(
  "|" &"S" ident &" source " num articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleDeclaredSourceModel) withPosition(
  "|" &"S" ident &" source " num articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceAddress) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceModel) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

-- Macro-only forms after resolving the author's source coordinate.
-- Neither form belongs to the author-facing sentence category.
declare_syntax_cat loweredArticleSentence
syntax (name := articleSourceAddressAtRoot) withPosition(
  "|" &"S" ident &" source " term:max num articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

syntax (name := articleSourceAtRoot) withPosition(
  "|" &"S" ident &" source " term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

/-- AI: An alternative starts at the same retained_from boundary as a sentence;
the outer tree supplies its edition family. Use 'absent' only for an actual insertion/removal. -/
syntax "node_version " "retained_from " term:max (&" through " term:max)? " => " term : term
syntax "node_version " "retained_from " term:max (&" through " term:max)? &" absent" : term

macro_rules
  | `(node_version retained_from $first:term $[through $last:term]? absent) => do
    let ending ← match last with
      | none => `(none)
      | some last => `(some $last)
    `(RetainedNode.Branch.mk $first $ending none)
  | `(node_version retained_from $first:term $[through $last:term]? => $node:term) => do
    let ending ← match last with
      | none => `(none)
      | some last => `(some $last)
    `(RetainedNode.Branch.mk $first $ending (some $node))

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

private structure SelectedPhrase where
  name : TSyntax `ident
  value : Option (TSyntax `term)
  members : Array Name
  windows : Array (Option (TSyntax `term) × Option (TSyntax `term))
  numbered : Bool := false
  operandType : Option (TSyntax `term) := none

-- A distributed binary relation requires coordinated subjects and a
-- distributive marker. Endpoint, predicate and role readers belong to each
-- individual predicate, independently of where a malformed input puts them.
-- The retained-tree planner anchors words before the ordinary word review
-- is lowered. Normalize only the reviewed lexical leaf, not phrase offers.
private partial def lowerLexicalModelTerms (s : Syntax) : MacroM Syntax := do
  if (wordModel? s).isSome then return s
  if let some model := articleModelTerm? s then
    return (← lowerNodeModel model).raw
  match s with
  | .node info kind children =>
    return .node info kind (← children.mapM lowerLexicalModelTerms)
  | _ => pure s

private def normalizeLexicalLine (s : Syntax) : MacroM Syntax := do
  if s.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
      s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then
    lowerLexicalModelTerms s
  else pure s

private partial def relationAnchors (subjects : Array Name) (s : Syntax) : MacroM Syntax := do
  let s ← normalizeLexicalLine s
  if let some model := wordModel? s then
    if let `(model $id:ident : $ty:term := $v:term => $body:term) := model then
      let expected ← if subjects.contains id.getId || ty.raw.isIdent && ty.raw.getId.getString! == "RelationalNormEffect" then
          `(PhraseKind.coordination) else `(PhraseKind.predicate)
      let key := quote id.getId
      return (markWordModel (← `(model $id:ident : $ty:term := $v:term at_slot (⟨$key, $expected⟩ : Anchor) => $body))).raw
  match s with
  | .node info k args => return .node info k (← args.mapM (relationAnchors subjects))
  | _ => return s

/-- A selected word inherits its immediate phrase, never an adjacent
phrase's role. The checked source projection independently verifies the
actual parent in each printing, including optional conjuncts. -/
private partial def selectedAnchors (role : TSyntax `term) (s : Syntax) : MacroM Syntax := do
  let s ← normalizeLexicalLine s
  if let some model := wordModel? s then
    if let `(model $id:ident : $ty:term := $v:term => $body:term) := model then
      let key := quote id.getId
      return (markWordModel (← `(model $id:ident : $ty:term := $v:term at_slot (⟨$key, $role⟩ : Anchor) => $body))).raw
  match s with
  | .node info k args => return .node info k (← args.mapM (selectedAnchors role))
  | _ => return s

private partial def anchorSelectedLine (parent : TSyntax `term)
    (line : TSyntax `articleIndentedLine) : MacroM (TSyntax `articleIndentedLine) := do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $review:term]?) := line |
    return ⟨← selectedAnchors parent line.raw⟩
  let role ← if tag.getId == `S then `(PhraseKind.sentence)
    else if children.any (fun c => directConjunct c && !containsVersionedNode c.raw) then `(PhraseKind.coordination)
    else if marks.any (·.getId == `adjunction) then `(PhraseKind.modifier)
    else if [`NOUN, `PROPN].contains tag.getId then `(PhraseKind.nominal)
    else if [`VERB, `AUX, `ADJ].contains tag.getId then `(PhraseKind.predicate)
    else pure parent
  let nested ← children.mapM (anchorSelectedLine role)
  `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $nested:articleIndentedLine* $[, $review:term]?)

private def numberedChild (child : TSyntax `articleIndentedLine) :=
  child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    child.raw[4].getArgs.any fun spec =>
      match phraseSource? ⟨spec⟩ with
      | some (_, address) =>
        let first : TSyntax `str := ⟨address.raw[0]⟩
        match CnLaw.LawSource.ArticlePosition.parse? first.getString with
        | some (.sentence _ _ path) => !path.isEmpty
        | _ => false
      | none => false

/-- A local phrase reference can reuse the typed leaves of a previously
exported collection. Match the authored positions before generating bindings.
A different reading, nested window or computed member needs its own evidence. -/
private structure CollectedSource where
  owner : Name
  scope : Option (TSyntax `articleEditionScope)
  line : TSyntax `articleIndentedLine

/-- Only a complete flat export with one plain model per word supplies an
ordered selection. Do not infer homogeneity from the surface category. -/
private def flatTerm? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × Option (TSyntax `articleNodeWindow) ×
      Array (TSyntax `articleIndentedLine)) := do
  let `(articleIndentedLine| | $root:ident $[$range:articleNodeWindow]? export_term $key:ident $words:articleIndentedLine*) := line | none
  guard (!words.isEmpty)
  let mut types := #[]
  for word in words do
    let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? => $render:term) := word | none
    let `(model $_:ident : $ty:term := $_:term => { $_:structInstField,* }) := render | none
    types := types.push ty
  guard (types.all (· == types[0]!))
  return (key, root, range, words)

/-- Project just the language categories of this one production. An explicit
adjectival dependent requires a unique unmarked head. With no dependency
claim only the original order is available. -/
private def termSelection (root key : TSyntax `ident)
    (words : Array (TSyntax `articleIndentedLine)) : MacroM (TSyntax `articlePhraseExport) := do
  let mut labels := #[]
  let mut modifiers := #[]
  for word in words do
    let `(articleIndentedLine| | $pos:ident $_:str $[. $dep:ident]? => $render:term) := word |
      Macro.throwErrorAt word "expected a direct term member"
    let some name := conditionWordName? render | Macro.throwErrorAt word "expected a typed member"
    if let some dep := dep then
      unless dep.getId == `amod && pos.getId == `ADJ do
        Macro.throwErrorAt dep "expected an adjectival modifier"
      modifiers := modifiers.push name
    labels := labels.push (PhraseStructure.Tree.terminal pos.getId name)
  if modifiers.isEmpty then return ← `(articlePhraseExport| collect $key:ident)
  let production := PhraseStructure.Tree.node root.getId labels.toList
  let (some i, #[modifier], 2) := (PhraseStructure.Tree.headIndex? production, modifiers, words.size) |
    Macro.throwErrorAt root "expected one head and one adjectival modifier"
  let some child := labels[i]? | Macro.throwErrorAt root "missing head"
  let PhraseStructure.Tree.Label.terminal _ head := child.value | Macro.throwErrorAt root "expected a lexical head"
  if head.getId == modifier.getId then Macro.throwErrorAt root "modifier cannot also be the head"
  `(articlePhraseExport| model $key:ident := ($head:ident, $modifier:ident))

private def inheritCollectedWords (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope)) (termId tag : TSyntax `ident)
    (window : Option (TSyntax `articleNodeWindow)) (spelling : TSyntax `str) :
    MacroM (TSyntax `ident × Array (TSyntax `articleIndentedLine)) := do
  let mut matchesFound := #[]
  for src in sources do
    let some (key, root, range, words) := flatTerm? src.line | continue
    unless termExportName src.owner key.getId == termId.getId do continue
    unless root.getId == tag.getId && src.scope == scope && range == window do
      Macro.throwErrorAt termId "collected term has a different category or edition window"
    matchesFound := matchesFound.push (src.owner, key, words)
  let #[(owner, collection, words)] := matchesFound |
    Macro.throwErrorAt termId "expected one earlier exported collection in this article"
  let mut printed := ""
  let mut inherited := #[]
  for word in words do
    let `(articleIndentedLine| | $pos:ident $text:str $[. $dep:ident]? => $render:term) := word |
      Macro.throwErrorAt word "expected a direct typed member in the exported collection"
    printed := printed ++ text.getString
    let localPos := mkIdentFrom tag pos.getId
    let localText : TSyntax `str := ⟨Syntax.mkStrLit text.getString (info := spelling.raw.getHeadInfo)⟩
    let `(model $id:ident : $ty:term := $_:term => { $fields:structInstField,* }) := render |
      Macro.throwErrorAt word "expected a single plain model on the exported member"
    let ref := mkIdentFrom localPos (owner ++ id.getId)
    let localId := mkIdentFrom localPos id.getId
    inherited := inherited.push (← `(articleIndentedLine| | $localPos $localText $[. $dep:ident]? =>
      model $localId:ident : $ty:term := $ref:ident => { $fields:structInstField,* }))
  unless !words.isEmpty && printed == spelling.getString do
    Macro.throwErrorAt spelling "collected term differs from its exported spelling"
  return (mkIdentFrom termId collection.getId, inherited)

/-- Collect phrase bindings in dependency order before lowering the native tree.
A collection owns its lexical children, including version-specific alternatives. -/
private partial def selectedPhrases (inlineModel : Bool) (line : TSyntax `articleIndentedLine)
    (bindings : Array SelectedPhrase) (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope))
    (windows : Array (Option (TSyntax `term) × Option (TSyntax `term)) := #[]) :
    MacroM (TSyntax `articleIndentedLine × Array SelectedPhrase) := do
  let line ← match line with
    | `(articleIndentedLine| | $tag:ident $spelling:str $[$window:articleNodeWindow]?
        use_term $termId:ident $[, $note:term]?) => do
      unless inlineModel && windows.isEmpty do
        Macro.throwErrorAt termId "expected an inline model without an enclosing edition window"
      let (collection, words) ← inheritCollectedWords sources scope termId tag window spelling
      let field := mkIdentFrom termId `formalization
      let review ← if let some note := note then
        let `({ $key:ident := $description:str }) := note |
          Macro.throwErrorAt note "only a local description is allowed on a collected term"
        unless key.getId == `description do
          Macro.throwErrorAt key "only a local description is allowed on a collected term"
        `({ $key:ident := $description:str, $field:ident := fun node => use_term $termId => node })
      else
        `({ $field:ident := fun node => use_term $termId => node })
      let selection ← termSelection tag collection words
      `(articleIndentedLine| | $tag:ident $[$window:articleNodeWindow]? $selection:articlePhraseExport $words:articleIndentedLine* , $review:term)
    | _ => pure line
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $review:term]?) := line | return (line, bindings)
  let windows ← match window with
    | none => pure windows
    | some window => do pure (windows.push (← nodeWindowBounds window))
  let start := bindings.size
  let mut bindings := bindings
  let mut nested := #[]
  for child in children do
    let (child, more) ← selectedPhrases inlineModel child bindings sources scope windows
    nested := nested.push child
    bindings := more
  -- A reference acquires its member bindings during descent. Collect them
  -- from the expanded children, including when nested inside another group.
  let selectedMembers := fun _ : Unit => nested.flatMap fun child => selectedWords child.raw
  let numbered := children.size > 1 && children.all numberedChild
  let mut keep := #[]
  for spec in exports do
    match spec with
    | `(articlePhraseExport| collect $id:ident $[: $operandType:term]?) =>
      if (operandType.isSome || children.any numberedChild) && !numbered then
        Macro.throwErrorAt id "each direct item needs its own source address"
      -- A stable coordination inside a changing sentence still has the
      -- same member boundaries as a fixed sentence. Compose its checked
      -- locals instead of flattening multi-word members into one list.
      let value ← if inlineModel && windows.isEmpty && !containsVersionedNode line.raw &&
          children.any directConjunct then
        pure (some (← fixedCoordination .anonymous id children))
      else pure none
      bindings := bindings.push ⟨id, value, selectedMembers (), windows, numbered, operandType⟩
    | `(articlePhraseExport| model $id:ident := $value:term) =>
      let members := selectedMembers () ++ (bindings.extract start bindings.size).map (·.name.getId)
      bindings := bindings.push ⟨id, some value, members, windows, false, none⟩
    | _ => keep := keep.push spec
  let result ← `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $keep:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $nested:articleIndentedLine* $[, $review:term]?)
  return (result, bindings)

/-- Numbered children select the edition-specific evaluator on their own.
A target type is useful only when operands need a common coercion. -/
private partial def hasDerivedSelection (s : Syntax) : Bool :=
  if let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$_window:articleNodeWindow]? $exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $[[$_pair:ident]]? $children:articleIndentedLine* $[, $_review:term]?) :=
      (⟨s⟩ : TSyntax `articleIndentedLine) then
    let declared := exports.any fun spec =>
      match spec with
      | `(articlePhraseExport| collect $_:ident $[: $target:term]?) =>
        target.isSome || children.any numberedChild
      | _ => false
    declared || children.any (hasDerivedSelection ·.raw)
  else s.getArgs.any hasDerivedSelection

/-- Compare grammatical structure before reusing a selected evaluator. The
preorder with child counts preserves nesting even for identical token streams.
Review notes and executable payloads are deliberately not syntax. -/
def ClauseTree.grammar {Component : Type u} (tree : ClauseTree Component) :=
  tree.fold fun label children =>
    let node := match label with
      | .terminal _ w => Sum.inl w.text
      | .phrase _ k => Sum.inr (Sum.inl k)
      | .trace i _ => Sum.inr (Sum.inr (false, i))
      | .bind i _ => Sum.inr (Sum.inr (true, i))
    (node, children.length, label.cat.linguistic, label.cat.dependency,
      label.cat.kind, label.cat.anchor) :: children.flatten

/-- A distributed relation may reuse a printing only when the supplied
tree has the requested subject bindings, dependencies and word order.
Equal printings can share a tree across editions. -/
def RetainedSource.forGrammar {Edition Value : Type} {Component : Type u}
    (syntaxAt : RetainedNode Edition Component) (source : RetainedSource Edition Component Value) :
    RetainedSource Edition Component Value :=
  { source with evaluate := fun edition tree => do
      guard (((syntaxAt edition).join).any fun expected =>
        ClauseTree.grammar expected == ClauseTree.grammar tree)
      source.evaluate edition tree }

private abbrev SelectedWindows :=
  Array (Option (TSyntax `term) × Option (TSyntax `term))

/-- A separately modeled word can declare its own presence window. The
same role reader then distinguishes inactive, missing, and repeated words. -/
private partial def selectedLeafWindows (line : TSyntax `articleIndentedLine)
    (acc : NameMap SelectedWindows) (parents : SelectedWindows := #[]) :
    MacroM (NameMap SelectedWindows) := do
  if let `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
      $window:articleNodeWindow => $render:term) := line then
    let some word := conditionWordName? render | return acc
    return acc.insert word.getId (parents.push (← nodeWindowBounds window))
  if let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_value:term)]? $[[$_pair:ident]]? $children:articleIndentedLine* $[, $_review:term]?) := line then
    let parents ← match window with
      | none => pure parents
      | some window => pure (parents.push (← nodeWindowBounds window))
    children.foldlM (fun acc child => selectedLeafWindows child acc parents) acc
  else pure acc

/-- A required node must be present. A collection discards only absent branches;
a repeated slot or a role mismatch fails the entire evaluation. -/
private def selectedEvaluator (editions : TSyntax `term) (syntaxAt : TSyntax `ident) (words : Array NamedModelWord) (phrases : Array SelectedPhrase)
    (result : TSyntax `term) (wordWindows : NameMap SelectedWindows := {}) :
    MacroM (TSyntax `term) := do
  let tree ← MonadQuotation.addMacroScope `selectedTree
  let tree := mkIdent tree
  let index := mkIdent (← MonadQuotation.addMacroScope `selectedAnchors)
  let readLocal (word : NamedModelWord) : MacroM (TSyntax `term) := do
    let some anchor := word.anchor | Macro.throwErrorAt word.name "selected words require a typed slot"
    let bound := word.bound
    `(ClauseTree.localIndexedValueAt $index $anchor $bound)
  let edition := mkIdent (← MonadQuotation.addMacroScope `selectedEdition)
  let isActive (windows : SelectedWindows) : MacroM (TSyntax `term) := do
    let mut active ← `(true)
    for (first, last) in windows do
      let lo ← match first with
        | some x => `(List.idxOf $x $editions)
        | none => `(0)
      let hi ← match last with
        | some x => `(List.idxOf $x $editions)
        | none => `(List.length $editions - 1)
      active ← `($active && decide ($lo ≤ List.idxOf $edition $editions ∧ List.idxOf $edition $editions ≤ $hi))
    return active
  let mut body := result
  let mut names := NameSet.empty
  let mut grouped := NameSet.empty
  for phrase in phrases.reverse do
    let id := phrase.name
    if names.contains id.getId || words.any (·.name.getId == id.getId) then
      Macro.throwErrorAt id "duplicate selected node name"
    names := names.insert id.getId
    let active ← isActive phrase.windows
    if let some value := phrase.value then
      let outside := (words.map (·.name) ++ phrases.map (·.name)).filter fun key =>
        !names.contains key.getId && !phrase.members.contains key.getId
      if phrase.windows.isEmpty then
        body ← `(let $id := selected_scope% [$outside,*] ($value); $body)
      else
        -- A versioned binding consumes its heterogeneous inputs as a unit.
        -- Reject a partial group in either direction. Reader failure is never absence.
        if phrase.members.isEmpty then Macro.throwErrorAt id "empty versioned binding"
        let mut present ← `(some (selected_scope% [$outside,*] ($value)))
        let mut absent ← `(true)
        for key in phrase.members.reverse do
          let some word := words.find? (·.name.getId == key) |
            Macro.throwErrorAt id "a versioned binding requires direct lexical inputs"
          if word.anchor.isNone || grouped.contains key then
            Macro.throwErrorAt word.name "a selected member needs one unique anchored role"
          grouped := grouped.insert key
          let localName := word.name
          let reader ← readLocal word
          present ← `(do
            let $localName ← ($reader).join
            ($present:term))
          absent ← `($absent && ($reader).any (·.isNone))
        body ← `(do
          let $id ← (if $active then Option.map some $present
            else if $absent then some none else none)
          ($body:term))
    else
      if phrase.members.isEmpty then Macro.throwErrorAt id "empty selected group"
      let mut readers := #[]
      for key in phrase.members do
        let some word := words.find? (·.name.getId == key) |
          Macro.throwErrorAt id "unknown selected group member"
        if word.anchor.isNone || grouped.contains key then
          Macro.throwErrorAt word.name "a selected member needs one unique anchored role"
        grouped := grouped.insert key
        let reader ← readLocal word
        let reader ← if phrase.numbered then
          let some anchor := word.anchor | Macro.throwErrorAt word.name "expected a typed slot"
          if let some target := phrase.operandType then
            let sourceType := word.type
            `(($reader).map (Option.map (fun (value : $sourceType) => ($anchor, (↑value : $target)))))
          else `(($reader).map (Option.map (fun value => ($anchor, value))))
        else pure reader
        readers := readers.push reader
      if phrase.numbered then
        body ← `(do
          let $id ← ([$readers,*].mapM id).map List.reduceOption
          guard ((!List.isEmpty $id) == $active)
          let $id ← if $active then ClauseTree.numberedSelection $tree $id else some []
          ($body:term))
      else
        body ← `(do
          let $id ← ([$readers,*].mapM id).map List.reduceOption
          guard ((!List.isEmpty $id) == $active)
          ($body:term))
  for word in words.reverse do
    if grouped.contains word.name.getId then continue
    if word.anchor.isNone then Macro.throwErrorAt word.name "selected words require a typed slot"
    let reader ← readLocal word
    let id := word.name
    if let some windows := wordWindows.find? id.getId then
      let active ← isActive windows
      body ← `(do
        let $id ← if $active then ($reader).join.map some
          else if ($reader).any (·.isNone) then some none else none
        ($body:term))
    else
      body ← `(do
        let $id ← ($reader).join
        ($body:term))
  `(fun $edition $tree => do
      guard ((($syntaxAt $edition).join).any fun expected =>
        expected.layout.requiredAnchors == ($tree).layout.requiredAnchors &&
        ClauseTree.grammar expected == ClauseTree.grammar $tree)
      let $index := ($tree).localAnchorIndex
      ($body:term))

private def inferredNumberedInterpretation (authoredItem : TSyntax `articleSentenceSpec)
    (editions : TSyntax `term) (retainedSyntax : TSyntax `ident) (words : Array NamedModelWord)
    (selected : Array SelectedPhrase) : MacroM (TSyntax `term) := do
  let #[group] := selected |
    Macro.throwErrorAt authoredItem "a derived numbered sentence needs exactly one typed collection"
  unless group.numbered do
    Macro.throwErrorAt group.name "expected a numbered collection"
  let operand ← match group.operandType with
    | some target => pure target
    | none => do
      let some first := words.find? (fun word => group.members.contains word.name.getId) |
        Macro.throwErrorAt group.name "empty numbered collection"
      -- Without an explicit coercion target, the checked reader list must
      -- elaborate at the common type declared by its members.
      pure first.type
  let mut contextType ← `(Unit)
  let mut context ← `(())
  for word in words.reverse do
    if group.members.contains word.name.getId then continue
    let some anchor := word.anchor |
      Macro.throwErrorAt word.name "a numbered sentence context needs a typed anchor"
    let ty := word.type
    let name := word.name
    contextType ← `((Anchor × $ty) × $contextType)
    context ← `((($anchor, $name), $context))
  let derivation := mkIdent (← MonadQuotation.addMacroScope `numberedSentence)
  let items := group.name
  let result ← `(NumberedSentence.evaluate $context $items)
  let evaluate ← selectedEvaluator editions retainedSyntax words selected result
  `(letI $derivation : NumberedSentence $contextType $operand _ := inferInstance
    ({ conclusion := NumberedSentence.conclusion (self := $derivation)
       scopeNote := NumberedSentence.scopeNote (self := $derivation)
       evaluate := $evaluate } : RetainedInterpretation _ _ _))

private def retainedEditionsTerm (family : TSyntax `ident) (windows first : TSyntax `term)
    (last : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match last with
  | some last => `(CnLaw.Edition.Family.between $family $first $last)
  | none => `(CnLaw.Edition.Family.recordedFrom $family $windows $first)

/-- All declared coordinates use the same range and uniqueness rules.
The caller supplies coordinates of the appropriate type for its layer. -/
private def sourceAddressWindows (context : Option (TSyntax `ident × TSyntax `term))
    (entries : Array (TSyntax `term × TSyntax `articleSourceWindow)) : MacroM (TSyntax `term) := do
  let alternatives ← entries.mapM fun (coordinate, window) => do
    let some (family, windows) := context |
      Macro.throwErrorAt window "source windows require the registered edition family"
    let `(articleSourceWindow| retained_from $first:term $[through $last:term]?) := window |
      Macro.throwErrorAt window "expected an edition window"
    let editions ← retainedEditionsTerm family windows first last
    `(($editions, $coordinate))
  `(RetainedSource.addressInWindows [$alternatives,*])

private def articleParagraphAt (path : TSyntax `articleSourceParagraph) (article : TSyntax `num)
    (context : Option (TSyntax `ident × TSyntax `term))
    (lower : TSyntax `str → MacroM (TSyntax `term) := fun spelling => pure ⟨spelling.raw⟩) :
    MacroM (TSyntax `term) := do
  match path with
  | `(articleSourceParagraph| $literal:str) => do
    let position ← lower literal
    `(fun _ => some $position)
  | _ => do
    unless path.raw.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows do
      Macro.throwErrorAt path "expected a source address or edition windows"
    let mut entries := #[(← lower ⟨path.raw[0]⟩, ⟨path.raw[1]⟩)]
    for row in path.raw[2].getArgs do
      let number : Option (TSyntax `num) := (row[1].getArgs[0]?).map fun stx => ⟨stx⟩
      if number.any (·.getNat != article.getNat) then
        Macro.throwErrorAt row "declare article number changes at the article source"
      entries := entries.push (← lower ⟨row[2]⟩, ⟨row[3]⟩)
    sourceAddressWindows context entries

-- Lower only the changed native spine. Unaffected children still
-- use the ordinary authoring pipeline. The independent quotation is bound later.
private partial def lowerRetainedLine (inlineModel : Bool) (defaults editions : TSyntax `term)
    (line : TSyntax `articleIndentedLine) : MacroM (TSyntax `term) := do
  if !containsVersionedNode line.raw then
    let child ← lowerIndentedLine line
    return ← `(RetainedNode.fixedFor (CnLaw.Edition.ArticleDefaults.family $defaults) (ltree% $child))
  let restrict (window : TSyntax `articleNodeWindow) (child : TSyntax `term) : MacroM (TSyntax `term) := do
    let (first, last) ← nodeWindowBounds window
    let first ← match first with
      | some edition => `(some $edition)
      | none => `(none)
    let last ← match last with
      | some edition => `(some $edition)
      | none => `(none)
    `(RetainedNode.within $defaults $editions $first $last $child)
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? $window:articleNodeWindow
      $[=> $review:term]?) => do
    let plain ← match review with
      | some termValue => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? => $termValue)
      | none => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]?)
    let child ← lowerIndentedLine plain
    restrict window (← `(RetainedNode.fixed (ltree% $child)))
  | `(articleIndentedLine| | ([$branches:term,*])) =>
    for branch in branches.getElems do
      unless containsVersionedNode branch.raw do
        Macro.throwErrorAt branch "all alternatives must specify an edition range"
    `(RetainedNode.byEdition $defaults [$branches,*])
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $review:term]?) => do
    if let some window := window then
      let plain ← `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $[[$pair:ident]]? $children:articleIndentedLine* $[, $review:term]?)
      return ← restrict window (← lowerRetainedLine inlineModel defaults editions plain)
    let sources := exports.filterMap phraseSource?
    unless sources.size == exports.size && sources.size ≤ 1 && name.isNone &&
        relation.isNone && pair.isNone do
      Macro.throwErrorAt line "edition-dependent export or model binding is not yet supported on the varied parent"
    let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
    unless kinds.size ≤ 1 && relations.size ≤ 1 do
      Macro.throwErrorAt tag "expected at most one attachment and one dependency"
    let selected := mkIdentFrom tag `selectedChildren
    let attachment := kinds[0]?.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let native ← if tag.getId == `S then
        `(ClauseTree.nativeClause $attachment $selected)
      else do
        unless kinds.size == 1 || [`NOUN, `VERB, `ADJ, `PROPN].contains tag.getId do
          Macro.throwErrorAt tag "the varied parent requires S or a native phrase category"
        let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
        `(ClauseTree.nativePhrase $pos $attachment $selected)
    let built ← lowerDependency native relations[0]?
    let built ← attachPhraseReview built review
    let built ← if inlineModel && children.any directConjunct then
        `(ClauseTree.selectConjuncts $built) else pure built
    -- Only stable direct children can establish the shared grammatical role.
    -- The parent quotation itself depends on the selected edition.
    let stable := children.filter hasStablePrinting
    let parent : Option IndentedParentRelation := if hasGrammarRelation marks stable then some (.grammatical none) else none
    let retained ← children.mapM fun child => do
      if let `(articleIndentedLine| | $tag:ident $text:str [] $window:articleNodeWindow
          $[at_slot $slot:ident]? $[, $note:term]?) := (child : TSyntax `articleIndentedLine) then
        let plain ← `(articleIndentedLine| | $tag $text [] $[at_slot $slot]? $[, $note]?)
        let inherited ← inheritParentRelation parent plain
        restrict window (← lowerRetainedLine inlineModel defaults editions inherited)
      else
        lowerRetainedLine inlineModel defaults editions (← inheritParentRelation parent child line.raw)
    let tree ← `(RetainedNode.assemble [$retained,*] (fun $selected => $built))
    if let some (article, address) := sources[0]? then
      let family := mkIdent (← MonadQuotation.addMacroScope `sourceFamily)
      let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
      let addressAt ← articleParagraphAt address article (some (family, windows)) positionTerm
      `(let $family := CnLaw.Edition.ArticleDefaults.family $defaults
        RetainedNode.withAuthoredSource $tree $article $addressAt)
    else pure tree
  | _ => Macro.throwErrorAt line "put the edition range on the changed word or phrase"

declare_syntax_cat articleRootSource
syntax num : articleRootSource
syntax (name := articleRootSourceWindows) atomic(
  num articleSourceWindow
  (ppLine colGt &" source " num articleSourceWindow)+) : articleRootSource

private def rootArticleAt (source : TSyntax `articleRootSource) (family : TSyntax `ident)
    (windows : TSyntax `term) : MacroM (TSyntax `term) := do
  let first : TSyntax `num := ⟨source.raw[0]⟩
  if !source.raw.isOfKind `CnLaw.Syntax.articleRootSourceWindows then
    return ← `(RetainedSource.addressInWindows
      [(CnLaw.Edition.Family.registered $family |>.map Prod.fst, CnLaw.ArticleId.ordinary $first)])
  let mut entries := #[(← `(CnLaw.ArticleId.ordinary $first), ⟨source.raw[1]⟩)]
  for row in source.raw[2].getArgs do
    let number : TSyntax `num := ⟨row[1]⟩
    entries := entries.push (← `(CnLaw.ArticleId.ordinary $number), ⟨row[2]⟩)
  sourceAddressWindows (some (family, windows)) entries

syntax (name := formalizedArticleCmd) "formalized_article " ident
  (" retained_from " term:max (&" through " term:max)? (" in " ident " with_windows " term)?)?
  (&" source " articleRootSource)? " where " articleSentenceSpec+ : command

/-- A root family explicitly abstracts over the sentence's time type.
Only specialize the first binder. The generated composedFieldAt checks
the family in Lean, leaving clock and other arguments untouched. -/
private partial def timeFamilyType (ty : TSyntax `term) : Bool :=
  match ty with
  | `(($inner:term)) => timeFamilyType inner
  | `(($_:ident : Type) → $_:term) | `(Type → $_:term) => true
  | _ => false

private def temporalRoot (word : NamedModelWord) : Bool :=
  word.role.isSome && timeFamilyType word.type

/-- A qualified field such as `sentence.view.id` reads `sentence.view`.
The identity generated for an owned organization already exists before
its view, so constructing the view from that identity is not a cycle. -/
private partial def readsSentenceNode (word : NamedModelWord) (stx : Syntax) : Bool :=
  if stx.isIdent then
    let name := stx.getId
    word.bound.getId.isPrefixOf name &&
      !word.organization.any (fun org => org.id.getId.isPrefixOf name)
  else stx.getArgs.any (readsSentenceNode word)

/-- A phrase can depend on root fields of its own children. Schedule only
qualified references within this sentence. The constructor below still uses
the original field order. -/
private partial def scheduleModelNode (words : Array NamedModelWord) (node : NamedModelWord)
    (active : NameSet) (done : NameSet) (order : Array NamedModelWord) :
    MacroM (NameSet × Array NamedModelWord) := do
  let key := node.name.getId
  if done.contains key then return (done, order)
  if active.contains key then
    Macro.throwErrorAt node.name "cyclic dependency between typed sentence nodes"
  let mut seen := done
  let mut scheduled := order
  for child in words do
    if !seen.contains child.name.getId &&
        (readsSentenceNode child node.value.raw ||
         readsSentenceNode child node.type.raw) then
      let (next, earlier) ← scheduleModelNode words child (active.insert key) seen scheduled
      seen := next
      scheduled := earlier
  return (seen.insert key, scheduled.push node)

private def compileSentenceModel (mapping reading : TSyntax `ident) (words : Array NamedModelWord)
    (initial : Array (TSyntax `command)) :
    MacroM (TSyntax `term × TSyntax `ident × TSyntax `ident × NameSet × Array (TSyntax `command)) := do
  let roots := words.filter (·.role.isSome)
  if roots.isEmpty then Macro.throwErrorAt mapping "the sentence needs a typed root field"
  let model := mkIdentFrom mapping (mapping.getId.str "model")
  let shape := mkIdentFrom mapping (model.getId.str "Shape")
  let timeParam := mkIdentFrom mapping `Instant
  let indexed := roots.any temporalRoot
  let mut commands := initial
  let mut boundWords : NameSet := {}
  let mut fields : Array Syntax := #[]
  let mut values : Array (TSyntax `term) := #[]
  let mut order := #[]
  for root in roots do
    let (seen, scheduled) ← scheduleModelNode words root {} boundWords order
    boundWords := seen
    order := scheduled
  for node in order do
    let (bound, nodeType, nodeValue) := (node.bound, node.type, node.value)
    let description := Syntax.mkStrLit (if node.role.isSome then
      "AI: typed value of the named syntax node"
      else "AI: typed source node referenced by a later root field")
    commands := commands.push (← `(@[formalized_node_payload, legal_auxiliary $description:str]
      def $bound : $nodeType := $nodeValue))
  for node in roots do
    let (slot, bound, nodeType) := (node.name, node.bound, node.type)
    let (fieldType, fieldValue) ← if temporalRoot node then
      pure (← `(composedFieldAt $bound $timeParam), ← `($bound $timeParam))
      else pure (nodeType, ← `($bound))
    let one ← `(structure $shape where $(slot):ident : $fieldType)
    let some binder := findGeneratedModelField one.raw |
      Macro.throwErrorAt slot "internal error locating generated model field"
    fields := fields.push binder
    values := values.push fieldValue
  let template ← if indexed then
    `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
      structure $shape ($timeParam:ident : Type) where modelFieldPlaceholder : Unit)
    else `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
      structure $shape where modelFieldPlaceholder : Unit)
  commands := commands.push ⟨replaceGeneratedModelFields fields template.raw⟩
  let ctor := mkIdentFrom model (shape.getId.str "mk")
  let result ← if indexed then do
    commands := commands.push (← `(@[legal_model] def $model ($timeParam:ident : Type) :
      LegalModel ($shape $timeParam) := ⟨$reading, $ctor $values*⟩))
    `($model CnLaw.TemporalValidity.Day)
  else do
    commands := commands.push (← `(@[legal_model] def $model : LegalModel $shape :=
      ⟨$reading, $ctor $values*⟩))
    `($model)
  return (result, model, shape, boundWords, commands)

/-- Assemble one authored article; declaration names come directly from the tree. -/
macro_rules
  | `(formalized_article $name:ident
      $[retained_from $first:term $[through $last:term]? $[in $retainedFamily:ident with_windows $windows:term]?]?
      $[source $rootSource:articleRootSource]? where $items:articleSentenceSpec*) => do
    let mut commands : Array (TSyntax `command) := #[]
    -- AI: Without explicit compatibility inputs, resolve the single declaration
    -- from the authored namespace, not by searching or guessing an instrument.
    let explicitFamily := retainedFamily.join
    let explicitWindows := windows.join
    let (retainedFamily, windows, defaultSuffixes) ← match first, explicitFamily, explicitWindows with
      | some _, none, none =>
        let defaults := mkIdentFrom name (Name.mkSimple "articleEditionDefaults")
        let family := mkIdentFrom name (name.getId.str "editionFamily")
        commands := commands.push (← `(@[legal_auxiliary "AI: reference to the registered article edition family"]
          private def $family := CnLaw.Edition.ArticleDefaults.family $defaults))
        let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
        let suffixes ← `(CnLaw.Edition.ArticleDefaults.historySuffixes $defaults)
        pure (some family, some windows, some suffixes)
      | _, family, windows => pure (family, windows, none)
    let articleWindows := retainedFamily.bind fun family => windows.map (family, ·)
    let mut rootReader : Option (TSyntax `ident × TSyntax `num) := none
    if let some source := rootSource then
      let some (family, retainedWindows) := articleWindows
        | Macro.throwErrorAt source "article source requires a registered edition family"
      let reader := mkIdentFrom name (name.getId.str "sourceArticleAt")
      let address ← rootArticleAt source family retainedWindows
      commands := commands.push (← `(def $reader (edition : _) := $address edition))
      rootReader := some (reader, ⟨source.raw[0]⟩)
    let declared := mkIdentFrom name (name.getId.str "retainedEditions")
    if let (some first, some family, some evidence) := (first, retainedFamily, windows) then
      let window := mkIdentFrom name (name.getId.str "retainedWindow")
      let retained ← retainedEditionsTerm family evidence first last.join
      commands := commands.push (← `(def $declared := $retained))
      commands := commands.push (← `(def $window :=
        CnLaw.Edition.Family.retainedWindow $family $evidence $declared))
      let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
      commands := commands.push (← `(@[legal_auxiliary "AI: exact delegated windows for the article's source references"]
        def $sourceWindow := CnLaw.LegalModel.editionWindowFor? $family $evidence))
      let sourceInForceAt := mkIdentFrom name (name.getId.str "sourceInForceAt")
      commands := commands.push (← `(@[legal_auxiliary "AI: retained article evidence at the case's legal day"]
        def $sourceInForceAt {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant)
            (instant : Instant) (source : CnLaw.LawSource.SourceText) : Bool :=
          CnLaw.LegalModel.sourceInForce $sourceWindow
            (clock.legalDay instant) source))
    let mut clauseCommands : Array (TSyntax `command) := #[]
    let mut competitionCommands : Array (TSyntax `command) := #[]
    let mut reviewFamily : Option (TSyntax `ident) := none
    let mut views : Array (TSyntax `term) := #[]
    let mut inheritedChecks : Array (TSyntax `term) := #[]
    let mut insertions : Array (TSyntax `term) := #[]
    let mut collectedSources : Array CollectedSource := #[]
    for item in items do
      let authoredItem : TSyntax `articleSentenceSpec := ⟨item.raw.rewriteBottomUp inferCollectedDependencies⟩
      if rootReader.isSome &&
          (authoredItem.raw.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel ||
            authoredItem.raw.isOfKind `CnLaw.Syntax.articleSourceAddressInForce) then
        Macro.throwErrorAt authoredItem
          "declare the article number on the article source, then give the sentence's relative position"
      -- All sentence forms put the optional edition scope before the children.
      -- Keep the event on its own edition while reusing the retained window.
      let derivedAddress (s : Syntax) :=
        s.isOfKind `CnLaw.Syntax.articleInheritedSourceAddress && hasDerivedSelection s
      let derived := if authoredItem.raw.isOfKind `choice then
          authoredItem.raw.getArgs.find? derivedAddress
        else if derivedAddress authoredItem.raw then some authoredItem.raw else none
      let inferred := derived.isSome
      let authoredItem : TSyntax `articleSentenceSpec := ⟨derived.getD authoredItem.raw⟩
      let inheritedFixed := authoredItem.raw.isOfKind `CnLaw.Syntax.articleInheritedSourceAddress
      let mut normalized := authoredItem
      do
        let raw := authoredItem.raw
        let idx := raw.getNumArgs - 2
        if let some scope := raw[idx].getArgs[0]? then
          if let `(articleEditionScope| inserted_from $start:term $[through $stop:term]?) :=
              (⟨scope⟩ : TSyntax `articleEditionScope) then
            let some (family, _) := articleWindows |
              Macro.throwErrorAt scope "inserted_from requires a registered article edition family"
            let key := quote raw[2].getId
            insertions := insertions.push (← `( ($key, CnLaw.Edition.Family.reference? $family $start) ))
            let retained ← `(articleEditionScope| retained_from $start:term $[through $stop:term]?)
            normalized := (⟨normalized.raw.setArg idx (raw[idx].setArg 0 retained.raw)⟩ : TSyntax `articleSentenceSpec)
      let (authoredItem, sourceAddress) :
          TSyntax `articleSentenceSpec × Option (TSyntax `term) ←
        if normalized.raw.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel then do
          let args := normalized.raw.getArgs
          unless args.size == 9 do
            Macro.throwErrorAt normalized "unexpected declared source structure"
          let sentence := Syntax.node normalized.raw.getHeadInfo `CnLaw.Syntax.articleSourceAtRoot
            (args.extract 0 4 ++ args.extract 6 9)
          let number : TSyntax `num := ⟨args[4]!⟩
          let paragraphAt ← articleParagraphAt ⟨args[5]!⟩ number articleWindows
          let address ← `(fun edition => ($paragraphAt edition).map
            (fun path => (CnLaw.ArticleId.ordinary $number, path)))
          pure (⟨sentence⟩, some address)
        else if inferred || normalized.raw.isOfKind `CnLaw.Syntax.articleInheritedSourceModel then do
          let some (articleAt, firstNumber) := rootReader
            | Macro.throwErrorAt normalized "a relative sentence source needs an article source"
          let args := normalized.raw.getArgs
          let fields ← if inferred then do
            let emptyModel ← `(())
            pure (args.extract 0 4 ++ #[emptyModel.raw] ++ args.extract 5 7)
          else pure (args.extract 0 4 ++ args.extract 5 8)
          let sentence := Syntax.node normalized.raw.getHeadInfo `CnLaw.Syntax.articleSourceAtRoot fields
          let paragraphAt ← articleParagraphAt ⟨args[4]!⟩ firstNumber articleWindows
          let address ← `(fun edition => do
            let article ← ($articleAt edition)
            let path ← ($paragraphAt edition)
            return (article, path))
          pure (⟨sentence⟩, some address)
        else pure (normalized, none)
      -- AI: Use the retained start as the candidate witness, not as proof
      -- of text identity. Explicit edition locators remain available.
      let authoredItem ←
        if (inheritedFixed && !inferred) ||
            authoredItem.raw.isOfKind `CnLaw.Syntax.articleSourceAddressInForce then do
          let args := authoredItem.raw.getArgs
          let scopeIndex := if inheritedFixed then 5 else 6
          let scope := args[scopeIndex]!
          let version ← if scope.getArgs.isEmpty then
            match first with
            | some starts => pure starts.raw
            | none => Macro.throwErrorAt authoredItem "a source locator needs a retained start"
          else if scope[0][0].getAtomVal == "retained_from" then
            pure scope[0][1]
          else
            Macro.throwErrorAt authoredItem "a noncontiguous retained selection needs an explicit source edition"
          let headArgs := (args.extract 0 4).push version
          let fields ← if inheritedFixed then do
            let some (_, number) := rootReader
              | Macro.throwErrorAt authoredItem "a relative sentence source needs an article source"
            pure (headArgs.push number.raw ++ args.extract 4 7)
          else pure (headArgs ++ args.extract 4 8)
          pure (⟨Syntax.node authoredItem.raw.getHeadInfo `CnLaw.Syntax.articleSourceAddressAtRoot
            fields⟩ : TSyntax `articleSentenceSpec)
        else pure authoredItem
      -- A versioned source term already carries independent per-edition
      -- quotations and values. Only the changed tree route uses it; the ordinary
      -- source-address branch below continues to reject unchecked alternatives.
      if let `(loweredArticleSentence| | S $mapping:ident source $history:term
          $[$editionScope:articleEditionScope]? $children:articleIndentedLine*) :=
          (⟨authoredItem.raw⟩ : TSyntax `loweredArticleSentence) then
        -- Inline tree models use the same checked readers even when only
        -- the whole sentence has a retention window.
        let inlineModel := match history with
          | `(({ conclusion := $_:str, scopeNote := $_:str, value := $_:term })) => true
          | _ => inferred
        if sourceAddress.isSome || inlineModel || children.any (fun node => containsVersionedNode node.raw) then
          let some (family, windows) := articleWindows |
            Macro.throwErrorAt authoredItem "edition-varying syntax requires a registered family and windows"
          let (editions, family) ← match editionScope with
            | none => pure ((⟨declared.raw⟩ : TSyntax `term), family)
            | some scope => match scope with
              | `(articleEditionScope| retained_from $first:term $[through $last:term]?) =>
                pure (← retainedEditionsTerm family windows first last, family)
              | _ => Macro.throwErrorAt scope "unsupported sentence edition scope"
          if reviewFamily.isNone then reviewFamily := some family
          let defaults ← `(({ family := $family, windows := $windows } : CnLaw.Edition.ArticleDefaults _))
          let mut selected := #[]
          let mut prepared := children
          let mut subjectGroup : Option SelectedPhrase := none
          if inlineModel then
            prepared := #[]
            for child in children do
              -- Use an exported phrase's own name for its ordered value when
              -- requested. An unrelated export must not consume the word locals.
              let child ← match flatTerm? child with
                | some (key, root, range, words) =>
                  if history.raw.find? (fun s => s.isIdent && s.getId == key.getId) |>.isSome then
                    let selection ← termSelection root key words
                    `(articleIndentedLine| | $root:ident $[$range:articleNodeWindow]? $selection:articlePhraseExport export_term $key:ident $words:articleIndentedLine*)
                  else pure child
                | none => pure child
              let (child, bindings) ← selectedPhrases true child selected collectedSources editionScope
              selected := bindings
              prepared := prepared.push (← anchorSelectedLine (← `(PhraseKind.sentence)) child)
            for child in children do
              collectedSources := collectedSources.push ⟨mapping.getId, editionScope, child⟩
          else if let some first := children[0]? then
            let (subject, groups) ← selectedPhrases false first #[] collectedSources editionScope
            if let #[group] := groups then
              if group.value.isSome || group.members.isEmpty then Macro.throwErrorAt first "expected coordinated subjects"
              subjectGroup := some group
              prepared ← (children.set! 0 subject).mapM fun child => do
                pure ⟨← relationAnchors group.members child.raw⟩
          let rows ← prepared.mapM (lowerRetainedLine inlineModel defaults editions)
          let assembled ← `(RetainedNode.assemble [$rows,*] (PhraseStructure.Tree.node ClauseCategory.S))
          let termScope ← `(Terminology.editionRefs $family $editions)
          let (assembled, words) ← lowerNamedModelWords mapping.getId
            (← lowerNestedIndentedTerms assembled.raw) #[] none (some termScope)
          let mut seen : NameSet := {}
          for word in words do
            if seen.contains word.name.getId then
              Macro.throwErrorAt word.name "a typed node must have one stable name across the alternatives"
            seen := seen.insert word.name.getId
            if word.role.isSome || word.field.isSome || word.organization.isSome then
              Macro.throwErrorAt word.name "edition-varying root field or organization export is not supported by this route"
            let (bound, nodeType, nodeValue) := (word.bound, word.type, word.value)
            -- A later sentence's typed fields can cite an earlier retained
            -- node. Schedule its stable value before later root models, just
            -- as for fixed author-tree fields; its occurrence remains versioned.
            commands := commands.push (← `(
              @[formalized_node_payload, legal_auxiliary "AI: typed payload of the retained source node"]
              def $bound : $nodeType := $nodeValue))
            if let some anchor := word.anchor then
              let atNode := mkIdentFrom bound (bound.getId.appendAfter "AtNode")
              let read ← if inlineModel then `(ClauseTree.localValueAt) else `(ClauseTree.boundValueAt)
              clauseCommands := clauseCommands.push (← `(
                @[legal_auxiliary "AI: edition-local access to this typed retained node"]
                def $atNode (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :=
                  $read tree $anchor $bound))
          if let some group := subjectGroup then
            let collection := mkIdentFrom group.name (mapping.getId ++ group.name.getId)
            let readers := group.members.map fun key =>
              mkIdentFrom group.name ((mapping.getId ++ key).appendAfter "AtNode")
            clauseCommands := clauseCommands.push (← `(
              @[legal_auxiliary "AI: subject readers collected from the direct nominal phrase"]
              def $collection := [$readers,*]))
          -- Keep the same phrase-level declarations on fixed and varying trees.
          -- A phrase can share one effect across edition-local coordinated children.
          let (assembled, reports) ← collectAuthoredCompetitions mapping.getId assembled
          competitionCommands := competitionCommands ++ reports
          let (assembled, phraseCommands) ← bindModelPhrases mapping.getId words assembled
          clauseCommands := clauseCommands ++ phraseCommands
          let (assembled, termExports) ← bindTermExports mapping.getId assembled
          clauseCommands := clauseCommands ++ termExports
          let retainedSyntax := mkIdentFrom mapping (mapping.getId.str "retainedSyntax")
          let assembled : TSyntax `term := ⟨assembled⟩
          clauseCommands := clauseCommands.push (← `(def $retainedSyntax := $assembled))
          let some addressAt := sourceAddress
            | Macro.throwErrorAt authoredItem "declare a source address before the sentence model"
          let interpretation ← match history with
            | `(({ conclusion := $conclusion:str, scopeNote := $scope:str, value := $model:term })) => do
              let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
              let evaluate ← selectedEvaluator editions retainedSyntax words selected model wordWindows
              `(({ conclusion := $conclusion, scopeNote := $scope, evaluate := $evaluate } :
                RetainedInterpretation _ _ _))
            | _ =>
              if inferred then
                inferredNumberedInterpretation authoredItem editions retainedSyntax words selected
              else pure history
          let history ← `(RetainedSource.fromDeclaredTree $family
            $addressAt $retainedSyntax $interpretation)
          let history ← if subjectGroup.isSome then
              `(RetainedSource.forGrammar $retainedSyntax $history)
            else pure history
          let retainedSource := mkIdentFrom mapping (mapping.getId.str "retainedSource")
          clauseCommands := clauseCommands.push (← `(
            @[legal_auxiliary "AI: one retained source and evaluation for all article projections"]
            def $retainedSource := ($history : RetainedSource _ CnLaw.LegalModel.ReviewTypeBinding _)))
          let readingAt := mkIdentFrom mapping (mapping.getId.str "readingAt")
          clauseCommands := clauseCommands.push (← `(
            @[legal_auxiliary "AI: exact source lookup without reducing the typed model"]
            def $readingAt := RetainedSource.readingAt $retainedSource))
          let binding := mkIdentFrom mapping (mapping.getId.str "retainedBinding")
          let view := mkIdentFrom mapping (mapping.getId.str "retainedView")
          let modelAt := mkIdentFrom mapping (mapping.getId.str "modelAt")
          let key := quote mapping.getId
          clauseCommands := clauseCommands.push (← `(
            set_option maxRecDepth 4096 in
            run_cmd validateRetainedSyntaxReferences $key $family $editions $retainedSyntax))
          let modelIn := mkIdentFrom mapping (mapping.getId.str "modelInEdition")
          if sourceAddress.isSome then
            clauseCommands := clauseCommands.push (← `(
              def $binding :=
                ArticleSentence.declaredViewBinding? $key $family $editions $retainedSource $retainedSyntax))
            clauseCommands := clauseCommands.push (← `(
              def $modelAt := RetainedSource.declaredModelAt? $editions $retainedSource $retainedSyntax))
            clauseCommands := clauseCommands.push (← `(
              def $modelIn (edition : CnLaw.Edition.Selection $editions)
                  (available : ($modelAt edition.val).isSome = true := by decide +kernel) :=
                ($modelAt edition.val).get available))
          else
            let coverage := mkIdentFrom mapping (mapping.getId.str "retainedCoverageProof")
            -- This bound is local to elaborating a single closed equality.
            -- Full multi-edition compilations can include longer, heavily annotated sentences.
            -- This does not change the tested property, accepted axioms, or audit budget.
            clauseCommands := clauseCommands.push (← `(
              set_option maxRecDepth 4096 in
              set_option maxHeartbeats 900000 in
              @[legal_auxiliary "AI: reuse one kernel-checked retained coverage proof"]
              private theorem $coverage :
                  ArticleSentence.retainedCoverage $key $family $editions $retainedSource $retainedSyntax =
                    true := by decide +kernel))
            clauseCommands := clauseCommands.push (← `(
              def $binding :=
                ArticleSentence.checkedRetainedSourceFor $key $family $editions $retainedSource $retainedSyntax $coverage))
            clauseCommands := clauseCommands.push (← `(
              def $modelAt := fun edition => ($binding edition).map RetainedSentenceBinding.model))
            clauseCommands := clauseCommands.push (← `(
              def $modelIn := fun edition =>
                ArticleSentence.checkedRetainedModelAt $key $family $editions $retainedSource $retainedSyntax edition $coverage))
          clauseCommands := clauseCommands.push (← `(
            def $view := fun edition => ($binding edition).map RetainedSentenceBinding.view))
          let occurrences := mkIdentFrom mapping (mapping.getId.str "termOccurrencesAt")
          clauseCommands := clauseCommands.push (← `(
            def $occurrences := ArticleSentence.retainedTermEntries $family $windows $retainedSyntax $view))
          let entries := mkIdentFrom mapping (mapping.getId.str "termEntries")
          clauseCommands := clauseCommands.push (← `(
            @[terminology_projection, legal_auxiliary "AI: selected retained trees and edition-local term spans"]
            def $entries := (($editions).flatMap $occurrences).map fun occurrence =>
              { occurrence with printedProjection := some $(quote entries.getId), varyingTree := true }))
          views := views.push ⟨view.raw⟩
          inheritedChecks := inheritedChecks.push (← `(
            ArticleSentence.checkProjectedModels $editions
              (fun edition => (($retainedSyntax edition).join).map ClauseTree.layout) $view))
          continue
      let (mapping, reading, evidence, editionScope, tree, declaredAddress) ←
        match (⟨authoredItem.raw⟩ : TSyntax `loweredArticleSentence) with
        | `(loweredArticleSentence| | S $mapping:ident source $edition:term $article:num $paragraph:articleSourceParagraph
            $[$editionScope:articleEditionScope]? $children:articleIndentedLine*) => do
          let some family := retainedFamily |
            Macro.throwErrorAt authoredItem "a compact source requires the article's registered family"
          if children.any (fun node => containsVersionedNode node.raw) then
            Macro.throwErrorAt authoredItem "give a version-specific source for a tree with textual alternatives"
          let text := String.join (children.toList.map (fun node => writtenQuotation node.raw))
          if text.isEmpty then
            Macro.throwErrorAt authoredItem "compact source requires explicit original words"
          let quotation := quote text
          let reading := mkIdentFrom mapping (mapping.getId.str "reading")
          let native ← children.mapIdxM (fun index child =>
            lowerIndentedLine child mapping.getId (path := .num `inheritedRelation index))
          let (number, path, declared) ← if inheritedFixed then do
            let some (articleAt, _) := rootReader
              | Macro.throwErrorAt paragraph "a relative sentence source needs an article source"
            let paragraphAt ← articleParagraphAt paragraph article articleWindows
            let addressAt ← `(fun edition => do
              let article ← ($articleAt edition)
              let path ← ($paragraphAt edition)
              return (article, path))
            let number ← `(($articleAt $edition).getD (CnLaw.ArticleId.ordinary $article))
            pure (number, ← `(RetainedSource.baseParagraph $family $paragraphAt $edition), some addressAt)
          else if let `(articleSourceParagraph| $literal:str) := paragraph then
            pure (← `(CnLaw.ArticleId.ordinary $article), ⟨literal.raw⟩, none)
          else do
            let paragraphAt ← articleParagraphAt paragraph article articleWindows
            let number ← `(CnLaw.ArticleId.ordinary $article)
            let addressAt ← `(fun edition => ($paragraphAt edition).map (fun path => ($number, path)))
            pure (number, ← `(RetainedSource.baseParagraph $family $paragraphAt $edition), some addressAt)
          let evidence ← `(
            { source := CnLaw.Edition.Family.source $family $edition $number $path $quotation
              methods := [.literal], conclusion := $quotation
              scopeNote := "逐处的解释、适用条件和证明见对应句法节点。" })
          pure (mapping, reading, evidence, editionScope, ← `(ltree% [S $native*]), declared)
        | _ => Macro.throwErrorAt authoredItem "expected a sentence with a source"
      let component ← `(CnLaw.LegalModel.ReviewTypeBinding)
      let (editions, family) ← match editionScope with
        | some scope =>
          match scope with
          | `(articleEditionScope| retained_from $first:term $[through $last:term]?) =>
            let some (family, windows) := articleWindows |
              Macro.throwErrorAt scope "a sentence's retained_from requires the article's registered edition family"
            let editions ← retainedEditionsTerm family windows first last
            pure (editions, family)
          | _ => Macro.throwErrorAt scope "unsupported sentence edition scope"
        | none =>
          let some family := retainedFamily |
            Macro.throwErrorAt authoredItem "specify the retained editions on the article or this sentence"
          pure ((⟨declared.raw⟩ : TSyntax `term), family)
      if reviewFamily.isNone then reviewFamily := some family
      -- AI: Allocate a stable history name when this sentence's tree owns it.
      let history := mkIdentFrom mapping (mapping.getId.appendAfter "History")
      let suffixes ← match defaultSuffixes with
        | some known => pure known
        | none => `([])
      let stem := quote history.getId.getString!
      let names ← `(CnLaw.Edition.Family.historyAliases $family $editions $stem $suffixes)
      let (reading, withSource) ← if declaredAddress.isSome then do
        -- The retained source exposes the selected address rather than a
        -- synthetic history at the first edition's position.
        let baseReading ← `(private def $reading : CnLaw.LegalModel.ConceptReading := $evidence)
        pure (⟨reading.raw⟩, commands.push baseReading)
      else bindNamedSource reading evidence family editions articleWindows commands
      commands := withSource
      let tree ← lowerNestedIndentedTerms tree.raw
      let reuseScope ← `(Terminology.editionRefs $family $editions)
      let termScope := if containsVersionedNode tree then none else some reuseScope
      let (loweredWords, words) ← lowerNamedModelWords mapping.getId tree #[] none (some reuseScope)
      let mut authoredTree : TSyntax `term := ⟨loweredWords⟩
      let mut seen : NameSet := {}
      for word in words do
        if seen.contains word.name.getId then
          Macro.throwErrorAt word.name "a typed node must have a unique name in this syntax tree"
        seen := seen.insert word.name.getId
      for word in words do
        let some org := word.organization | continue
        let model := mkIdentFrom word.name (word.bound.getId.str "organizationIdentity")
        let names := mkIdentFrom word.name (word.bound.getId.str "organizationNames")
        let type ← if org.categoryReadings.isSome then `(CnLaw.Organization.OrgType)
          else `(CnLaw.Objects.ObjectId)
        commands := commands.push (← `(@[legal_auxiliary "AI: organization key from the exported word"]
          def $(org.id) : $type := ⟨$(org.key)⟩))
        clauseCommands := clauseCommands.push (← `(@[legal_model]
          def $model : CnLaw.LegalModel $type := ⟨$reading, $(org.id)⟩))
        clauseCommands := clauseCommands.push (← `(@[legal_model, legal_organization]
          def $names : CnLaw.Organization.IdentityNames $model :=
            ⟨[$(org.spelling)], by decide, by decide, by decide, false, []⟩))
      let (base, model, shape, boundWords, withModel) ←
        compileSentenceModel mapping ⟨reading.raw⟩ words commands
      commands := withModel
      for word in words do
        let slot := word.name
        if boundWords.contains slot.getId then continue
        let (bound, nodeType, nodeValue) := (word.bound, word.type, word.value)
        clauseCommands := clauseCommands.push (← `(@[formalized_node_payload, legal_auxiliary "AI: typed value of the named syntax node"]
          def $bound : $nodeType := $nodeValue))
      for word in words do
        let some exported := word.exportedTerm | continue
        let some termScope := termScope | continue
        let exportedModel := modelExportName (mkIdentFrom exported (termExportName mapping.getId exported.getId))
        let declaration ← `(@[legal_auxiliary "AI: typed model of the exported word"]
          def $exportedModel := (⟨$(word.bound), $termScope⟩ : Terminology.ExportedModel _))
        if boundWords.contains word.name.getId then
          commands := commands.push declaration
        else
          clauseCommands := clauseCommands.push declaration
      let (authoredTreeWithProofs, reports) ← collectAuthoredCompetitions mapping.getId authoredTree.raw
      competitionCommands := competitionCommands ++ reports
      let (loweredTree, phraseCommands) ← bindModelPhrases mapping.getId words authoredTreeWithProofs termScope
      authoredTree := ⟨loweredTree⟩
      let (lowered, termCommands) ← bindTermExports mapping.getId authoredTree.raw
      authoredTree := ⟨lowered⟩
      -- AI: The typed subject already comes from the word in the root model.
      let binding := mkIdentFrom mapping (mapping.getId.str "subjectBinding")
      if mentionsBinding binding.getId authoredTreeWithProofs then
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: sentence-to-subject projection"]
          private def $binding :=
            CnLaw.LegalModel.BoundSentenceSyntax.mk (Sentence := $shape) $model (·.subject.id)))
      if articleWindows.isSome && words.any temporalRoot then
        let retained := mkIdentFrom mapping ((mapping.getId.str "reading").str "retained")
        let validity := mkIdentFrom mapping ((mapping.getId.str "reading").str "retainedWindow")
        let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
        authoredTree ← `(letI : CnLaw.LegalModel.SentenceReviewContext :=
          ⟨$shape, $model, $validity, $retained, $sourceWindow⟩
          $authoredTree)
      authoredTree ← `(ClauseTree.withReview $authoredTree ($base).reading.conclusion
        (some ``$model) (scope := [("适用范围", ($base).reading.scopeNote)]))
      let authored := mkIdentFrom mapping (mapping.getId.str "syntax")
      -- A phrase query may consume the finished tree. Preserve declaration order
      -- from that query onward, leaving tree inputs ahead of the tree itself.
      let split := phraseCommands.findIdx fun cmd => mentionsBinding authored.getId cmd.raw
      clauseCommands := clauseCommands ++ termCommands ++ phraseCommands.extract 0 split
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "定稿句法树的机器生成引用"]
        def $authored : ClauseTree $component := $authoredTree))
      clauseCommands := clauseCommands ++ phraseCommands.extract split phraseCommands.size
      if mentionsBinding `syntaxCandidates authoredTree.raw then
        let key := quote mapping.getId
        clauseCommands := clauseCommands.push (← `(run_cmd validateSyntaxReferences $key $authored))
      if !termCommands.isEmpty then
        clauseCommands := clauseCommands.push (← `(run_cmd validateTermParts $authored))
      if let some addressAt := declaredAddress then
        if words.any (fun word => temporalRoot word || word.field.isSome || word.organization.isSome) then
          Macro.throwErrorAt authoredItem "printed source lookup does not yet support temporal fields, exposed fields or local organization exports"
        let key := quote mapping.getId
        let fixed := mkIdentFrom mapping (mapping.getId.str "retainedSyntax")
        let checked := mkIdentFrom mapping (mapping.getId.str "retainedBinding")
        let view := mkIdentFrom mapping (mapping.getId.str "retainedView")
        let modelAt := mkIdentFrom mapping (mapping.getId.str "modelAt")
        clauseCommands := clauseCommands.push (← `(
          @[legal_auxiliary "AI: the same sentence tree at every printed location"]
          def $fixed := RetainedNode.fixedFor $family $authored))
        let source := mkIdentFrom mapping (mapping.getId.str "retainedSource")
        clauseCommands := clauseCommands.push (← `(
          def $source := RetainedSource.fromDeclaredTree $family $addressAt $fixed {
            conclusion := ($base).reading.conclusion
            scopeNote := ($base).reading.scopeNote
            methods := ($base).reading.methods
            evaluate := fun _ _ => some ($base).expected }))
        clauseCommands := clauseCommands.push (← `(
          def $checked := ArticleSentence.declaredViewBinding? $key $family $editions $source $fixed))
        clauseCommands := clauseCommands.push (← `(
          def $modelAt := RetainedSource.declaredModelAt? $editions $source $fixed))
        clauseCommands := clauseCommands.push (← `(
          @[legal_auxiliary "AI: edition review projected from the exact printed source"]
          def $view := fun edition => ($checked edition).map RetainedSentenceBinding.view))
        if !termCommands.isEmpty || registersTermModels authoredTree.raw then
          let evidence ← match windows with | some known => pure known | none => `([])
          let name := mkIdentFrom mapping (mapping.getId.str "termEntries")
          clauseCommands := clauseCommands.push (← `(
            @[terminology_projection, legal_auxiliary "AI: exact edition-specific terminology occurrences"]
            def $name := (($editions).flatMap (ArticleSentence.retainedTermEntries $family $evidence $fixed $view)).map
              fun occurrence => { occurrence with printedProjection := some $(quote name.getId) }))
        views := views.push ⟨view.raw⟩
        inheritedChecks := inheritedChecks.push (← `(
          ArticleSentence.checkProjectedModels $editions
            (fun edition => (($fixed edition).join).map ClauseTree.layout) $view))
        continue
      let adapter := mkIdentFrom mapping (mapping.getId.str "adaptReview")
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: edition review projected from the syntax tree"]
        def $adapter := ClauseTree.adaptReview $authored))
      clauseCommands := clauseCommands.push (← `(reviewed_clause $mapping : $component of $base at .retained
        $editions in $family as $history aliases_by_edition $names with_review_adapter $adapter :=
        ClauseTree.review $authored (fun binding _ => binding) $base))
      for input in words do
        let (some anchor, some field) := (input.anchor, input.field) | continue
        let word := input.name
        let reference := mkIdentFrom word (mapping.getId.str (word.getId.getString! ++ "Ref"))
        let node := mkIdentFrom word (mapping.getId ++ word.getId)
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: typed citation generated by the target word"]
          def $reference :=
            let projection := clause_field $field
            have : projection.select ($base).expected = $node := rfl
            ClauseTree.bindField $authored $anchor projection $base (($history).rules)))
      let cached := mkIdentFrom mapping (mapping.getId.str "preparedLayout")
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: reuse the verified text layout across retained editions"]
        private def $cached :=
          (ClauseTree.layout $authored).prepareForReview (($mapping).components.map CnLaw.LegalModel.SourceComponent.text)))
      let key := quote mapping.getId
      let view ← `(fun edition =>
        ArticleSentence.atEdition? $key $history $mapping (ClauseTree.layout $authored) $adapter edition
          (fun _ => []) (fun source => ClauseTree.references source $authored)
          (ClauseTree.editionSubreadings $authored) (some $cached))
      if !words.isEmpty || !termCommands.isEmpty || registersTermModels authoredTree.raw then
        let registered := mkIdentFrom mapping (mapping.getId.str "termEntries")
        let evidence ← match windows with | some known => pure known | none => `([])
        clauseCommands := clauseCommands.push (← `(@[terminology_projection,
            legal_auxiliary "AI: term and model discovery derived from the authored syntax node"]
          def $registered : List Terminology.Entry :=
            let source := ($base).reading.source
            -- The same prepared layout and token sequence determine the same tree.
            -- Keep only actual bindings, never a location inferred from a window.
            let locations := ($editions).filterMap fun edition =>
              match ($view) edition with
              | none => none
              | some sentence =>
                let target := sentence.tree.reading.source
                if target.provision == { source.provision with edition := target.provision.edition } &&
                    target.quotation == source.quotation &&
                    sentence.reviewTokens == ($mapping).components.map CnLaw.LegalModel.SourceComponent.text
                then some target else none
            ((ClauseTree.termEntries ($base).reading.source 0 $authored).2).map fun entry =>
              { (Terminology.Entry.withRetainedWindows $family $evidence $editions entry) with
                fixedSources := some locations }))
      views := views.push view
      inheritedChecks := inheritedChecks.push (← `(
        ArticleSentence.checkProjectedModels $editions
          (fun _ => some (ClauseTree.layout $authored)) $view))
    let grouped ← `(@[legal_auxiliary "同一个条文的各版句法、类型化模型和定序复核字段"]
      def $name := fun edition =>
        ([$views,*]).filterMap fun clause => clause edition)
    let compiled := ((commands ++ clauseCommands).push grouped) ++ competitionCommands
    if let some family := reviewFamily then
      let published := mkIdentFrom name (name.getId.str "reviewProjection")
      let entry ← `(@[article_review_projection] def $published : ArticleProjection :=
        Article.projectForReview $name $family [$insertions,*])
      let readings := mkIdentFrom name (name.getId.str "readingProjection")
      let typedEntry ← `(@[legal_auxiliary "AI: per-edition typed candidates with their word coordinates"]
        def $readings : List SentenceReadingProjection := Article.projectReadings $name $family)
      let coverage := mkIdentFrom name (name.getId.str "projectedModelCoverage")
      let checked ← `(@[article_projected_model_coverage, legal_auxiliary "AI: verify inherited models at each actual edition occurrence"]
        def $coverage : List String := List.flatten [$inheritedChecks,*])
      return mkNullNode (compiled.push entry |>.push typedEntry |>.push checked)
    else
      return mkNullNode compiled

end CnLaw.Syntax
