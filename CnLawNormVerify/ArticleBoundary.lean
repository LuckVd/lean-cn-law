import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Syntax.SharedAdjunct
import Lean.Parser.Module

/-! Inspect original commands, before macro expansion. A model emitted by the
article itself is inside the tree. Comments and test blocks are not commands. -/
namespace CnLawNormVerify.ArticleBoundary
open Lean

private def article (cmd : Syntax) : Bool :=
  cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd

/-- Finite elaboration budgets may scope one article without changing its
authored command boundary. Other wrapped commands are still outside the tree. -/
private partial def articleBody? (cmd : Syntax) : Option Syntax :=
  if article cmd then some cmd else
  if cmd.isOfKind `Lean.Parser.Command.in &&
      cmd[0].isOfKind `Lean.Parser.Command.set_option &&
      #[`maxHeartbeats, `maxRecDepth].contains cmd[0][1].getId &&
      (cmd[0][3].isNatLit?).any (· > 0) then
    articleBody? cmd[2]
  else none

private partial def containsArticle (cmd : Syntax) : Bool :=
  article cmd || cmd.getArgs.any containsArticle

-- Legacy tree expressions still elaborate in compatibility tests. In production,
-- report each original expression once, before expansion can erase its origin.
private partial def handSlot (stx : Syntax) : Bool :=
  stx.getAtomVal == "at_slot" || stx.getArgs.any handSlot

private partial def opaqueNodes (stx : Syntax) : Array Syntax :=
  if ([`CnLaw.Syntax.articleNodeModel, `CnLaw.Syntax.articleParentRelationLeaf,
       `CnLaw.Syntax.articleWrittenLinkedLeaf].contains stx.getKind && handSlot stx) ||
     stx.isOfKind `CnLaw.Syntax.articleOpaqueLine ||
     stx.isOfKind `CnLaw.Syntax.articleIndentedTerm || stx[0].getAtomVal == "node_version" then
    #[stx]
  else stx.getArgs.flatMap opaqueNodes

private partial def hasModelAttribute (stx : Syntax) : Bool :=
  [.str .anonymous "legal_model", .str .anonymous "legal_auxiliary", .str .anonymous "norm_projection",
    .str .anonymous "legal_source"].contains stx.getId || stx.getArgs.any hasModelAttribute

/-- Types and review display metadata do not declare legal facts or evaluations.
Defining a model, writing a transparent value alias, or registering a type
with a legal model attribute still has to be done at its formal tree. -/
private def vocabularyOnly (cmd : Syntax) : Bool :=
  if !cmd.isOfKind `Lean.Parser.Command.declaration || hasModelAttribute cmd[0] then false
  else
    let decl := cmd[1]
    if [`Lean.Parser.Command.inductive, `Lean.Parser.Command.structure].contains decl.getKind then true
    else if decl.isOfKind `Lean.Parser.Command.abbrev then
      match (⟨decl[2][1][0][1]⟩ : TSyntax `term) with
      | `(term| Type) => true
      | _ => false
    else if decl.isOfKind `Lean.Parser.Command.instance then
      let target := decl[4][1][1]
      target.isOfKind `Lean.Parser.Term.app &&
        target[0].getId == `CnLaw.Syntax.ReviewDomain &&
        decl[5][1].isOfKind `Lean.Parser.Term.anonymousCtor
    else false

def inspect (path src : String) (migratedChapter : Bool := false) : CoreM Unit := do
  -- Keep source slices in the same newline convention as the parser positions.
  let src := src.replace "\r\n" "\n"
  let commands := (← Parser.testParseModule (← getEnv) path src)[1].getArgs
  -- A migrated chapter also owns its otherwise unmarked siblings.
  unless migratedChapter || commands.any containsArticle do return
  let map := src.toFileMap
  let inputs := commands.flatMap fun cmd =>
    match articleBody? cmd with
    | some body => opaqueNodes body
    | none => #[cmd]
  for cmd in inputs do
    if [`Lean.Parser.Command.namespace, `Lean.Parser.Command.open,
        `Lean.Parser.Command.end, `Lean.Parser.Command.moduleDoc,
        `Lean.Parser.Command.eoi].contains cmd.getKind || vocabularyOnly cmd then continue
    let some start := cmd.getPos? | throwError "Missing command start in {path}"
    let some stop := cmd.getTailPos? | throwError "Missing command end in {path}"
    IO.println (Json.mkObj [("path", toJson path), ("line", toJson (map.toPosition start).line),
      ("command", toJson (String.Pos.Raw.extract src start stop))]).compress

end CnLawNormVerify.ArticleBoundary
