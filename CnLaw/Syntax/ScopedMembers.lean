import CnLaw.Syntax.Article
import CnLaw.Kernel.Organization

namespace CnLaw.Syntax

open CnLaw.Organization

/-- Split one clause at its unique governing child. Conditions before the
governor and its target after it stay in this clause; an ambiguous governor
cannot be resolved by looking at a neighboring clause. -/
def SelectedNode.governedBranches
    (readGovernor : RoseTree (SelectedNode Operand) → List Governor)
    (clause : RoseTree (SelectedNode Operand)) :
    Option (List (RoseTree (SelectedNode Operand)) × List Governor ×
      RoseTree (SelectedNode Operand)) := do
  let children := clause.children
  let candidates := children.zipIdx.filterMap fun (child, index) =>
    match readGovernor child with
    | [] => none
    | governors => some (index, governors)
  let [(index, governors)] := candidates | none
  return (children.take index, governors, .node {} (children.drop (index + 1)))

/-- Read selected values within their grammatical owner. An owner token can
govern its parent phrase only through a modifying child. Competing owners in
one phrase and a member reached through the wrong owner are both rejected. -/
def SelectedNode.ownedMembers
    (classify : Operand → Owner ⊕ Member)
    (recognizes : String → Owner → Bool)
    (belongsTo : Owner → Member → Bool)
    (tree : RoseTree (SelectedNode Operand)) : Option (List (Owner × Member)) :=
  let interpret (node : SelectedNode Operand)
      (children : List (Option Owner × (Option Owner → Option (List (Owner × Member))))) :
      Option Owner × (Option Owner → Option (List (Owner × Member))) :=
    match node.binding.map classify with
    | some (.inl owner) =>
      (some owner, fun _ => do
        guard (recognizes node.spelling owner && children.isEmpty)
        return [])
    | some (.inr member) =>
      (none, fun inherited => do
        let owner ← inherited
        guard (belongsTo owner member && children.isEmpty)
        return [(owner, member)])
    | none =>
      let governing := if node.isModifier then
        match children with
        | [(some owner, _)] => some owner
        | _ => none
      else none
      (governing, fun inherited => do
        let owner ← match children.filterMap Prod.fst with
          | [] => some inherited
          | [owner] => some (some owner)
          | _ => none
        return (← children.mapM (fun (_, visit) => visit owner)).flatten)
  (tree.fold interpret).2 none

/-- Project the members when the caller already owns an independent check of the
expected owner. The traversal still computes ownership from the selected tree. -/
def SelectedNode.scopedMembers [BEq Owner]
    (classify : Operand → Owner ⊕ Member)
    (recognizes : String → Owner → Bool)
    (ownerOf : Member → Owner)
    (tree : RoseTree (SelectedNode Operand)) : Option (List Member) :=
  (SelectedNode.ownedMembers classify recognizes
    (fun owner member => owner == ownerOf member) tree).map (List.map Prod.snd)

/-- A personnel list denotes holders of its specified offices, with
the owner of each office supplied by its own numbered item. -/
structure ListedOfficeHolders (Owner Member : Type) where
  select : List (List (Owner × Member)) → Option (List (List (Owner × Member)))

/-- A closed list fixes the scope to the mentioned office-holder pairs.
A repeated pair cannot count as another person or another authorization. -/
def ListedOfficeHolders.exact [BEq (Owner × Member)] : ListedOfficeHolders Owner Member :=
  ⟨fun groups => do
    let pairs := groups.flatten
    guard (!pairs.isEmpty && pairs.eraseDups.length == pairs.length)
    return groups⟩

/-- Preserve each group, its office holders and its attached owner.
The context records the interpretation of the introductory phrase as well
as the actor, modality and action at their actual anchors. -/
instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × Mode) × (Anchor × Action) ×
      (Anchor × ListedOfficeHolders Owner Member) × Unit)
    (Owner ⊕ Member) (CnLaw.Objects.ObjectId × Mode × Action × List (List (Owner × Member))) where
  conclusion := "按统领句与各编号项的语法支配关系读取权限。"
  scopeNote := "保留各项的所属关系和顺序；不判断该行为是否已经发生。"
  evaluate
    | ((subject, actor), (_, mode), (verb, action), (target, holders), ()), items => do
      guard (subject.role == .sentence && verb.role == .predicate && target.role == .nominal)
      let .object actorId := actor | none
      let groups ← items.mapM fun (_, item) => do
        let members ← SelectedNode.ownedMembers id (fun _ _ => true) (fun _ _ => true) item
        guard (!members.isEmpty)
        pure members
      return (actorId, mode, action, ← holders.select groups)


/-- A node's object identity indexed by its grammatical or legal role.
This prevents implicit injections into a different slot of a selected clause.
The role is erased at runtime and does not establish a classification fact. -/
structure ClauseKey (role : Lean.Name) where
  id : CnLaw.Objects.ObjectId
  deriving DecidableEq, Repr

/-- The types on the clause's original nodes determine whether a binding
governs a branch, supplies a detail, or describes an open-ended clause. -/
inductive ClauseOperand (Action Detail Open : Type) where
  | action (value : Action)
  | detail (value : Detail)
  | openClause (value : Open)

/-- Inject a value into its declared position in a list of distinct types.
This is only used by the scoped clause reader, not a global coercion on sums. -/
class ClauseAlternative (Value Choices : Type) where
  inject : Value → Choices

instance : ClauseAlternative Value Value := ⟨id⟩
instance : ClauseAlternative Value (Value ⊕ Rest) := ⟨.inl⟩
instance [ClauseAlternative Value Rest] : ClauseAlternative Value (First ⊕ Rest) :=
  ⟨.inr ∘ ClauseAlternative.inject⟩

instance [ClauseAlternative Value Action] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.action (ClauseAlternative.inject value)⟩

instance [ClauseAlternative Value Detail] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.detail (ClauseAlternative.inject value)⟩

instance [ClauseAlternative Value Open] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.openClause (ClauseAlternative.inject value)⟩

/-- The binding types, source location and original order of the parts of
a numbered item remain available to the provision's queries. -/
structure GovernedClause (Action Detail : Type) where
  conditions : List (RoseTree (SelectedNode Detail))
  actions : List Action
  /-- Keep qualifiers that modify the action phrase itself. -/
  actionScope : RoseTree (SelectedNode Detail)
  target : RoseTree (SelectedNode Detail)

/-- Read a single coordinated object phrase with shared initial modifiers.
Only explicit distributive readings justify applying the modifiers separately.
Keep each modifier subtree intact (including its own arguments), without
pooling bindings across unrelated phrases or adjacent numbered items. -/
def GovernedClause.distributedTargets? (clause : GovernedClause Action Detail) :
    Option (List (RoseTree (SelectedNode Detail)) × List Detail) := do
  let [(.node head children)] := clause.target.children | none
  guard (!head.isModifier && head.binding.isNone)
  let modifiers := children.takeWhile fun | .node node _ => node.isModifier
  guard (!modifiers.isEmpty && modifiers.all fun
    | .node node rest => node.adjunctDistribution == .distributive &&
        (node.binding.isSome || rest.any fun child => child.values.any (·.binding.isSome)))
  -- The entire coordinated group is the single sister of the modifiers.
  -- Never flatten nested restrictions or neighboring document groups.
  let [.node group members] := children.drop modifiers.length | none
  guard (!group.isModifier && group.binding.isNone && !group.isPunctuation && !group.isCoordinator)
  let mut targets := #[]
  for child in members do
    let .node node rest := child
    guard (!node.isModifier && rest.isEmpty)
    if !node.isPunctuation && !node.isCoordinator then
      let some value := node.binding | none
      targets := targets.push value
  guard (targets.size > 1)
  return (modifiers, targets.toList)

inductive GovernedItem (Action Detail Open : Type) where
  | governed (clauses : List (GovernedClause Action Detail))
  | openClause (basis : Open) (context : RoseTree (SelectedNode Detail))

structure NumberedAuthority (Mode Action Detail Open : Type) where
  actor : CnLaw.Objects.ObjectId
  exercise : CnLaw.Objects.ObjectId
  mode : Mode
  items : List (String × GovernedItem Action Detail Open)

def SelectedNode.governedItem
    (item : RoseTree (SelectedNode (ClauseOperand Action Detail Open))) :
    Option (GovernedItem Action Detail Open) := do
  let detail (node : SelectedNode (ClauseOperand Action Detail Open)) : SelectedNode Detail :=
    { spelling := node.spelling
      binding := node.binding.bind fun | .detail value => some value | _ => none
      isModifier := node.isModifier
      adjunctDistribution := node.adjunctDistribution
      sourceAddress := node.sourceAddress
      isPunctuation := node.isPunctuation
      isCoordinator := node.isCoordinator }
  let acts (branch : RoseTree (SelectedNode (ClauseOperand Action Detail Open))) :=
    branch.values.filterMap fun node => node.binding.bind fun
      | .action value => some value
      | _ => none
  let openClauses := item.values.filterMap fun node => node.binding.bind fun
    | .openClause basis => some basis
    | _ => none
  match openClauses with
  | [basis] =>
    guard ((acts item).isEmpty)
    return .openClause basis (item.map detail)
  | [] =>
    let branches := item.children.filter (fun branch =>
      branch.values.any (·.binding.isSome))
    -- A distributive item-level modifier governs all clauses in this item.
    -- A modifier nested inside a clause remains local to that clause.
    let shared := branches.takeWhile fun branch =>
      match branch with
      | .node node _ => node.isModifier && node.adjunctDistribution == .distributive && (acts branch).isEmpty
    let clauses := branches.drop shared.length
    guard (!clauses.isEmpty)
    let parts ← clauses.mapM fun clause => do
      let (conditions, actions, target) ← SelectedNode.governedBranches acts clause
      let actionScope ← clause.children[conditions.length]?
      guard (!target.children.isEmpty)
      return { conditions := (shared ++ conditions).map (·.map detail)
               actions := actions
               actionScope := actionScope.map detail
               target := target.map detail }
    return .governed parts
  | _ => none

instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × CnLaw.Objects.ObjectId) × (Anchor × Mode) × Unit)
    (ClauseOperand Action Detail Open) (NumberedAuthority Mode Action Detail Open) where
  conclusion := "从统领句与各编号项确定主体、行为、对象和分句条件。"
  scopeNote := "项内各分句分别读取；这里只确定职权，不判断具体行权。"
  evaluate
    | ((subject, actor), (predicate, exercise), (nominal, mode), ()), items => do
      guard (subject.role == .sentence && predicate.role == .predicate && nominal.role == .nominal)
      let .object identity := actor | none
      return ⟨identity, exercise, mode,
        ← items.mapM fun (number, item) => (number, ·) <$> SelectedNode.governedItem item⟩

end CnLaw.Syntax
