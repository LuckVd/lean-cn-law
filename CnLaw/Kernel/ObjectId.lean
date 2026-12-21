import Lean.Data.Name

/-! Stable object identifiers shared by the legal kernels. -/
namespace CnLaw.Objects

private def parseObjectPath (text : String) : Option Lean.Name :=
  let segments := text.splitOn "."
  if segments.all (fun segment => !segment.isEmpty) then
    some (segments.foldl Lean.Name.str .anonymous)
  else none

private structure ObjectKey where
  text : String
  parsed : Option Lean.Name
  consistent : parsed = parseObjectPath text
  deriving Repr

private instance : Coe String ObjectKey where
  coe text := ⟨text, parseObjectPath text, rfl⟩

/-- AI: A neutral object identity carries no classification premise. Create
one with a dotted string literal, for example `⟨"property.degree"⟩`. -/
structure ObjectId where
  identity : ObjectKey
  deriving Repr

namespace ObjectId

/-- Construct an identity from its published spelling. -/
def ofString (key : String) : ObjectId := ⟨key⟩

instance : Inhabited ObjectId := ⟨ofString ""⟩

/-- The verbatim key used by existing equality proofs and public exports. -/
def key (id : ObjectId) : String := id.identity.text

@[simp] private theorem key_ofString (text : String) : (ofString text).key = text := rfl

instance : Hashable ObjectId where
  hash id := hash id.key

private theorem keyInjective : Function.Injective key := by
  rintro ⟨⟨text, parsed, consistent⟩⟩ ⟨⟨otherText, otherPath, otherConsistent⟩⟩ equal
  change text = otherText at equal
  subst otherText
  have samePath : parsed = otherPath := consistent.trans otherConsistent.symm
  cases samePath
  rfl

instance : DecidableEq ObjectId := fun left right =>
  decidable_of_iff (left.key = right.key) ⟨fun equal => keyInjective equal, congrArg key⟩

/-- The already-parsed identifier, if it has a nonempty name at every segment. -/
def path? (id : ObjectId) : Option Lean.Name := id.identity.parsed

def under (id ancestor : ObjectId) : Bool :=
  match id.path?, ancestor.path? with
  | some path, some head => head.isPrefixOf path
  | _, _ => false

end ObjectId

/-- A specific object, a category in a specified system, or an unidentified referent. -/
inductive ObjectRef where
  | object (identity : ObjectId)
  | category (system category : ObjectId)
  | unidentified
  deriving DecidableEq, Repr, Inhabited

end CnLaw.Objects
