import CnLaw.Semantics.Constitution.Shared.CongressPowerTypes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.ScopedMembers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-! 第六十二条、第六十三条和既有查询共用的动作、职位与机关类型。
权能适用和原文位置由正式条文树提供。 -/



namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization

/-- 罢免项中的机关指称和职务分居各自的原词节点。 -/
@[legal_auxiliary "向逐项读取器传送原节点的机关和职务，构造子本身不是法定分类",
  deprecated "Read the owner and member directly from the selected typed subtree." (since := "2026-12-20")]
inductive RemovalOperand where
  | body (identity : CnLaw.Objects.ObjectId)
  | position (office : Office)

open CnLaw.Semantics.OrganizationAuthority CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

@[legal_auxiliary "用具名机关身份检验职务所属，不决定罢免行为是否发生"]
private def officeBody (office : Office) : CnLaw.Objects.ObjectId :=
  match office with
  | .president | .vicePresident => stateNature.subject.id
  | .premier | .vicePremier | .stateCouncillor | .minister | .commissionDirector
  | .auditorGeneral | .secretaryGeneral => stateCouncilOrgId
  | .militaryChair | .militaryMember => centralMilitaryCommissionOrgId
  | .supervisionDirector => nationalSupervisionCommissionOrgId
  | .courtPresident => supremeCourtOrgId
  | .procuratorGeneral => supremeProcuratorateOrgId

@[legal_auxiliary "核对职务短语中的机关名称和已登记的稳定身份"]
private def namedRemovalBody (word : String) : Option CnLaw.Objects.ObjectId :=
  if word == "中华人民共和国" then some stateNature.subject.id
  else stateCouncilNames.decode (α := CnLaw.Objects.ObjectId) word <|>
    centralMilitaryCommissionNames.decode (α := CnLaw.Objects.ObjectId) word <|>
    nationalSupervisionCommissionNames.decode (α := CnLaw.Objects.ObjectId) word <|>
    supremeCourtNames.decode (α := CnLaw.Objects.ObjectId) word <|>
    supremeProcuratorateNames.decode (α := CnLaw.Objects.ObjectId) word

/-- In a personnel subtree, a named body is a candidate owner. The
scope reader still checks the actual supplied identity against the spelling. -/
@[legal_auxiliary "Convert a recognized owner token to the legacy operand.",
  deprecated "Read the owner role directly from the selected typed subtree." (since := "2026-12-21")]
def namedOwnerOperand (spelling : String) (identity : CnLaw.Objects.ObjectId) : Option RemovalOperand :=
  (namedRemovalBody spelling).map (fun _ => .body identity)

/-- Resolve the owner token using the same vocabulary and scope check as the legacy reader. -/
@[legal_auxiliary "Read the selected office and its actual owner under the same grammatical scope."]
def scopedOffices (tree : RoseTree (SelectedNode (CnLaw.Objects.ObjectId ⊕ Office))) :
    Option (List Office) :=
  let offices := tree.map fun node =>
    { node with binding := node.binding.filter fun
        | .inl _ => (namedRemovalBody node.spelling).isSome
        | .inr _ => true }
  SelectedNode.scopedMembers id
    (fun spelling identity => namedRemovalBody spelling == some identity)
    officeBody offices

@[legal_auxiliary "按句法所属范围读取原文列明的职务",
  deprecated "Use the selected typed subtree to read the owner and member." (since := "2026-12-20")]
def officesInScope (tree : RoseTree (SelectedNode RemovalOperand)) :
    Option (List Office) :=
  SelectedNode.scopedMembers
    (fun | .body identity => .inl identity | .position office => .inr office)
    (fun spelling identity => namedRemovalBody spelling == some identity)
    officeBody tree

end CnLaw.Semantics.Constitution.Personnel
