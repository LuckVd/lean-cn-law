import CnLaw.Syntax.Projection
import CnLaw.Syntax.EditionRegistry
import CnLaw.Kernel.Objects

/-! AI: A synthetic source and a complete author tree, not a statement of law. -/
namespace CnLaw.AuthorMinimalArticle
open CnLaw.Syntax CnLaw.Objects

-- The authoring prefix must not reserve an ordinary Lean name.
example (model : Nat → Nat) : model (1 + 0) = model 1 := rfl

edition_family for registered "fixture-author-minimal" titled "最小作者示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  -- AI 层级原文：句子｜机关登记事项。
  | S registration source 1 "1"
    | NOUN "机关"
    | VERB "登记"
    | NOUN "事项" =>
        (model root_field subject := (⟨"example.item"⟩ : ObjectId) =>
          { explanation := "登记所指事项，不断言该行为已经发生。" })
    | PUNCT "。"

#guard registration.model.quotation == "机关登记事项。"
#guard exampleArticle.reviewProjection.sentences.length == 1

/-! Relative selections distinguish a direct relation from a non-nearest
ancestor. Intervening nodes need not themselves declare a model. -/
formalized_article ancestorExample retained_from .enacted2020 where
  | S nesting source 2 "1"
    | NOUN "甲" =>
        model root_field subject : (Type → CnLaw.Organization.TemporalOrganization) :=
          fun _ => ⟨⟨"example.outer"⟩⟩ =>
          { explanation := "外层模型。", value := .termAtType subject }
    | NOUN "乙" =>
        model root_field innerValue : ObjectId := ⟨"example.inner"⟩ =>
          { explanation := "内层模型。" }
    | VERB .adjunction (outerRef := NodeProjection.field nesting.subjectBinding
        `outer .modifier (fun shape => shape.subject))
      | NOUN .adjunction (innerRef := NodeProjection.field nesting.subjectBinding
          `inner .modifier (fun shape => shape.innerValue))
        | PART "的" []
        | PART "之" [-1]
        | VERB .adjunction
          | PART "在" [-2]
          | NOUN .adjunction
            | PART "所" [-3]
    | PUNCT "。"

#guard (nesting.model Nat).reading.source.quotation == "甲乙的之在所。"

example : ((nesting.components.filter fun word =>
    ["的", "之", "在", "所"].contains word.text).map (·.value)) =
    [nesting.innerRef.review, nesting.outerRef.review, nesting.outerRef.review,
      nesting.outerRef.review] := rfl

/-! A default review exposes the full typed payload. An explicit projection
must survive even when the two words have the same underlying value. -/
formalized_article projectionExample retained_from .enacted2020 where
  -- AI 层级原文：句子｜甲乙。
  | S showFields source 3 "1"
    | NOUN "甲" =>
        model root_field pair : (ObjectId × ObjectId) :=
          (⟨"fixture.left"⟩, ⟨"fixture.right"⟩) =>
            { explanation := "两端。" }
    | NOUN "乙" =>
        model root_field selected := showFields.pair =>
          { explanation := "仅第二端。", value := .term selected.2 }
    | PUNCT "。"

example : ((showFields.components.filter fun word =>
    ["甲", "乙"].contains word.text).map (·.value)) =
    [.term showFields.pair, .term (⟨"fixture.right"⟩ : ObjectId)] := rfl

/- Only the Type binder is supplied. The next argument and ordinary
functions in the same sentence must remain available to the caller. -/
formalized_article familyExample retained_from .enacted2020 where
  | S mixed source 4 "1"
    | NOUN "甲" =>
        model root_field dependent : ((T : Type) → T → T) :=
          (fun _ x => x) =>
            { explanation := "保留实例参数。", value := .termAtType dependent }
    | NOUN "乙" =>
        model root_field ordinary : (Nat → Nat) := Nat.succ =>
          { explanation := "普通函数。" }
    | PUNCT "。"

example : (mixed.model Bool).expected.dependent true = true := rfl
example : (mixed.model Nat).expected.dependent 7 = 7 := rfl
example : (mixed.model Bool).expected.ordinary 7 = 8 := rfl

/- A coordinator inherits the direct collection, even with an unrelated
spelling. An explicit review outside that collection keeps its own value. -/
formalized_article collectionExample retained_from .enacted2020 where
  | S grouped source 5 "1"
    | NOUN collect members
      | NOUN "A" =>
          model root_field first : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "&"
      | NOUN "B" .conj =>
          model second : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
    | CCONJ "or" , { explanation := "Explicit.", value := .term grouped.first }

example : ((grouped.components.filter fun word =>
    ["&", "or"].contains word.text).map (·.value)) =
    [.term grouped.members, .term grouped.first] := rfl

/- The author can explain a connector without restating its direct syntax
relation. The surrounding phrase must still have a direct conjunct. -/
formalized_article reviewedExample retained_from .enacted2020 where
  | S described source 6 "1"
    | NOUN collect names
      | NOUN "A" =>
          model left : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | CCONJ "+", { explanation := "Together." }
      | NOUN "B" .conj =>
          model right : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }

#guard described.components.any fun word =>
  word.text == "+" && word.explanation == "Together." &&
    word.scopeFacets.any (fun facet => facet.description == "A+B")

/- Syntactic scope is local. It does not supply edition dates or a
legal interpretation for a modifier. -/
formalized_article modifierExample retained_from .enacted2020 where
  | S qualified source 7 "1"
    | NOUN
      | NOUN .adjunction
        | ADP "of"
        | NOUN "A" =>
            model root_field entity : ObjectId := ⟨"fixture.a"⟩ => { explanation := "Entity." }
        | PART "x", { explanation := "Local modifier." }
      | NOUN "B" =>
          model root_field target : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Target." }

#guard (qualified.components.filter fun w => ["of", "x"].contains w.text).map
    (fun w => w.scopeFacets.map (·.description)) == [["ofAx"], ["ofAx"]]
#guard qualified.components.any (fun w => w.text == "x" && w.explanation == "Local modifier.")

formalized_article implicitCollection retained_from .enacted2020 where
  | S choices source 8 "1"
    | NOUN collect alternatives
      | NOUN "A" =>
          model a : ObjectId := ⟨"fixture.a"⟩ => { explanation := "First." }
      | PUNCT "/"
      | NOUN "B" =>
          model b : ObjectId := ⟨"fixture.b"⟩ => { explanation := "Second." }
      | CCONJ "or" =>
          model anyOf := (fun (xs : List Bool) => xs.any id) => { explanation := "Alternative." }
      | NOUN "C" =>
          model c : ObjectId := ⟨"fixture.c"⟩ => { explanation := "Third." }

#guard choices.alternatives == [choices.a, choices.b, choices.c]

open Lean in
run_cmd do
  -- Quoted identifiers carry macro scopes unlike tags in parsed author input.
  let parsed := fun (line : TSyntax `articleIndentedLine) =>
    line.raw.rewriteBottomUp fun
      | .ident info raw id pre => .ident info raw id.eraseMacroScopes pre
      | other => other
  let optional ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+"
    | NOUN "B" .conj retained_from .amended2018)
  let projection ← `(articleIndentedLine|
  | NOUN .adjunction (ref := someValue)
    | PART "x")
  let shared ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "+"
    | NOUN "B" .conj
    | NOUN "head")
  let list ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | PUNCT "/"
    | NOUN "B" .conj
    | CCONJ "+"
    | NOUN "C" .conj)
  let detached ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | PUNCT "/"
    | NOUN "B"
    | CCONJ "+"
    | NOUN "C" .conj)
  let mixed ← `(articleIndentedLine|
  | NOUN
    | NOUN "A"
    | CCONJ "&"
    | NOUN "B" .conj
    | CCONJ "+"
    | NOUN "C" .conj)
  unless directGrammarMarker (parsed list) `CCONJ && !directGrammarMarker (parsed detached) `CCONJ &&
      !directGrammarMarker (parsed mixed) `CCONJ do
    throwError "only a single explicit group can inherit its coordinator"
  if directGrammarMarker (parsed shared) `CCONJ || directGrammarMarker (parsed optional) `CCONJ || directGrammarMarker (parsed projection) `PART then
    throwError "a dated alternative or an explicit projection cannot supply an implicit link"

end CnLaw.AuthorMinimalArticle
