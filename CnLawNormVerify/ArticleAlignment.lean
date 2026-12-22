import CnLawNormVerify.Comparison
import CnLaw.Syntax.Article
import CnLaw.Kernel.LegalModel.NormProjection

/-! Join compiler-owned article sentences to independently extracted Norms.
A text match is a prerequisite for model comparison, not a coverage result. -/
namespace CnLawNormVerify.ArticleAlignment
open CnLaw CnLaw.LawSource CnLaw.Syntax NormSemanticsPilot

inductive Alignment where
  | missingSentence
  | duplicateSentence
  | inconsistentTree
  | positionUnavailable (reason : Lookup)
  | missingExactQuote
  | aligned (records : List Norm)
  deriving DecidableEq, Repr

/-- An exact source can carry several different Norms. Preserve them all;
do not choose the first role or deduplicate extractor observations by value. -/
def align (snapshot : Snapshot) (projections : List ArticleProjection)
    (source : SourceText) : Alignment := Id.run do
  let candidates := projections.flatMap (·.sentences) |>.filter (·.source == source)
  let [sentence] := candidates |
    return if candidates.isEmpty then .missingSentence else .duplicateSentence
  if source.quotation.isEmpty || String.join sentence.tree.tokens != source.quotation then
    return .inconsistentTree
  let found := lookup source.provision snapshot
  let rules ← match found with
    | .found rules | .foundThroughParent _ rules => pure rules
    | _ => return .positionUnavailable found
  let exact := rules.filter (·.quote == source.quotation)
  if exact.isEmpty then return .missingExactQuote
  return .aligned exact

/-- Article discovery is edition-scoped; no file paths or paragraph lists are
needed from an author. The returned rows have not passed semantic comparison. -/
def discover (snapshot : Snapshot) (projections : List ArticleProjection) :
    List (SourceText × Alignment) :=
  let sources := (projections.flatMap (·.sentences) |>.map (·.source)).eraseDups.filter fun s =>
    s.provision.edition == snapshot.edition && match s.provision.law with
    | .registered law => snapshot.acceptsLaw law
    | .pending .. => false
  sources.map fun source => (source, align snapshot projections source)

inductive Result where
  | agrees
  | differs
  | unavailable
  deriving DecidableEq, Repr

/-- The inputs are a typed effect from the author model and the already
compiled sentence. Only the supported simple case is projected: exactly one
nominal subject and one verbal or adjectival predicate, optionally followed
by a terminal punctuation leaf. No normative kind is
inferred from spelling, and a predicate with additional semantic roles must
use a richer projection instead of pretending those roles are absent. -/
def simplePredication (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  guard (sentence.tree.value.cat.linguistic == some .S)
  let subject :: predicate :: tail := sentence.tree.children | none
  guard (subject.value.cat.linguistic == some (.lex .NOUN) ||
    subject.value.cat.linguistic == some (.lex .PROPN))
  guard (predicate.value.cat.linguistic == some (.lex .VERB) ||
    predicate.value.cat.linguistic == some (.lex .ADJ))
  let ending ← match tail with
    | [] => pure ""
    | [.node (.terminal cat mark) []] => do
      guard (cat.linguistic == some (.lex .PUNCT) && cat.dependency.isNone && !mark.isEmpty)
      pure mark
    | _ => none
  let who := String.join (Tree.tokens subject)
  let what := String.join (Tree.tokens predicate)
  guard (!who.isEmpty && !what.isEmpty && who ++ what ++ ending == sentence.source.quotation)
  return { kind, who, what, quote := sentence.source.quotation }

section
private def sampleSentence (tail : List Tree) (quote : String) : SentenceProjection :=
  { key := `sample, legacyDeclarationKey := `sample, fieldUses := []
    source := ⟨⟨.registered "sample", "v", .ordinary 1, "1"⟩, quote⟩
    tree := PhraseStructure.Tree.node { linguistic := some .S }
      (PhraseStructure.Tree.terminal { linguistic := some (.lex .NOUN) } "A" ::
       PhraseStructure.Tree.terminal { linguistic := some (.lex .VERB) } "B" :: tail) }

#guard (simplePredication (sampleSentence [] "AB") .definition).isSome
#guard [".", "।", "።", "..."].all fun mark =>
  let leaf := fun (cat : ReviewCategory) => PhraseStructure.Tree.terminal cat mark
  let stop := leaf { linguistic := some (.lex .PUNCT) }
  let query := fun nodes => simplePredication (sampleSentence nodes ("AB" ++ mark)) .definition
  (query [stop]).any (fun r => r.who == "A" && r.what == "B" && r.quote == "AB" ++ mark) &&
  (query [leaf { linguistic := some (.lex .NOUN) }]).isNone &&
  (query [leaf { linguistic := some (.lex .PUNCT), dependency := some .punct }]).isNone &&
  (query [PhraseStructure.Tree.node {} [stop]]).isNone &&
  (simplePredication (sampleSentence [stop] "AB") .definition).isNone
end

/-- Compare complete records for the supported shape, including empty fields.
An unmatched source or a non-singleton independent result is not agreement. -/
def compareSimple (snapshot : Snapshot) (projections : List ArticleProjection)
    (sentence : SentenceProjection) (kind : NKind) : Result :=
  match simplePredication sentence kind, align snapshot projections sentence.source with
  | some expected, .aligned [actual] => if expected == actual then .agrees else .differs
  | _, _ => .unavailable

/-- The generated review declaration and its lexical namespace are discovered
together, so a short sentence identifier never searches unrelated namespaces. -/
structure CompiledArticle where
  ownerNamespace : Lean.Name
  projection : ArticleProjection

structure CompiledPayload (α : Type) where
  /-- Keep node identity until the comparison has checked all branches. -/
  declaration : Lean.Name
  effect : α

def CompiledPayload.sentence (row : CompiledPayload α) : Lean.Name :=
  row.declaration.getPrefix

abbrev CompiledModality := CompiledPayload CnLaw.NKind
abbrev CompiledEffect := CompiledPayload CnLaw.LegalModel.SimpleNormEffect
abbrev CompiledRelation := CompiledPayload CnLaw.LegalModel.RelationalNormEffect

open Lean Elab Term in
elab "normverify_compiled_articles" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if articleProjectionTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let rows ← names.toArray.mapM fun n => do
    let ref := mkIdent n
    let owner := quote n.getPrefix.getPrefix
    `((⟨$owner, $ref⟩ : CompiledArticle))
  elabTerm (← `([$rows,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``CompiledArticle)))

open Lean Elab Term in
private def discoverEffects (payload row : Name) : TermElabM Expr := do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, info) =>
    if info.type.isConstOf payload &&
      formalizedNodePayloadTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let rows ← names.toArray.mapM fun n => do
    let ref := mkIdent n
    let declaration := quote n
    `((⟨$declaration, $ref⟩ : $(mkIdent row)))
  elabTerm (← `([$rows,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst row)))

/-- A bare modality needs a separate role projection before comparison. -/
elab "normverify_modalities" : term =>
  discoverEffects ``CnLaw.NKind ``CompiledModality

elab "normverify_simple_effects" : term =>
  discoverEffects ``CnLaw.LegalModel.SimpleNormEffect ``CompiledEffect

elab "normverify_relational_effects" : term =>
  discoverEffects ``CnLaw.LegalModel.RelationalNormEffect ``CompiledRelation

/-- Discover comparisons for all sentences in the snapshot, preserving
unsupported or ambiguous rows as unavailable rather than counting them. -/
def comparePayloads (snapshot : Snapshot) (articles : List CompiledArticle)
    (effects : List (CompiledPayload α))
    (project : Lean.Name → SentenceProjection → α → Option Norm) : List (SourceText × Result) :=
  let projections := articles.map (·.projection)
  (discover snapshot projections).map fun (source, aligned) =>
    let candidates := articles.flatMap fun article =>
      (article.projection.sentences.filter (·.source == source)).map fun sentence =>
        (article.ownerNamespace ++ sentence.legacyDeclarationKey, sentence)
    let result := match candidates with
      | [(name, sentence)] =>
        match effects.filter (·.sentence == name) with
        | [row] =>
          match project name sentence row.effect, aligned with
          | some expected, .aligned [actual] => if expected == actual then .agrees else .differs
          | _, _ => .unavailable
        | _ => .unavailable
      | _ => .unavailable
    (source, result)

def compareDiscovered (snapshot : Snapshot) (articles : List CompiledArticle)
    (effects : List CompiledEffect) : List (SourceText × Result) :=
  comparePayloads snapshot articles effects fun _ sentence effect =>
    simplePredication sentence effect.kind

end CnLawNormVerify.ArticleAlignment
