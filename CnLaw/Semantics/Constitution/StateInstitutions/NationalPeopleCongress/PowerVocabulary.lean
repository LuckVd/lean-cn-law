import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.ScopedMembers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization CnLaw.Syntax


/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 第62条选举、决定人选与第63条罢免的动作不同，即使职务相同也不合并。 -/
@[legal_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

/-- 第62条明列的提名职务，不能从机关身份推定本次提名已经作出。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。
人事权限记录包含有权机关、动作、职位及可能的提名来源。none 是本条没有明列提名条件，不意味着所有程序均可省略。 -/
@[deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] structure Power where
  actor : CnLaw.Objects.ObjectId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Office.ofClauseKey (key : (ClauseKey `office)) : Option Office :=
  match key.id.key with
  | "cn.office.president" => some .president
  | "cn.office.vicePresident" => some .vicePresident
  | "cn.office.premier" => some .premier
  | "cn.office.vicePremier" => some .vicePremier
  | "cn.office.stateCouncillor" => some .stateCouncillor
  | "cn.office.minister" => some .minister
  | "cn.office.commissionDirector" => some .commissionDirector
  | "cn.office.auditorGeneral" => some .auditorGeneral
  | "cn.office.secretaryGeneral" => some .secretaryGeneral
  | "cn.office.militaryChair" => some .militaryChair
  | "cn.office.militaryMember" => some .militaryMember
  | "cn.office.supervisionDirector" => some .supervisionDirector
  | "cn.office.courtPresident" => some .courtPresident
  | "cn.office.procuratorGeneral" => some .procuratorGeneral
  | _ => none

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Nominator.ofClauseKey (key : (ClauseKey `nominator)) : Option Nominator :=
  match key.id.key with
  | "cn.office.president" => some .president
  | "cn.office.premier" => some .premier
  | "cn.office.militaryChair" => some .militaryChair
  | _ => none

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Action.ofClauseKey (key : (ClauseKey `personnelAction)) : Option Action :=
  match key.id.key with
  | "cn.action.elect" => some .elect
  | "cn.action.decideNominee" => some .decideNominee
  | "cn.action.remove" => some .remove
  | _ => none

end CnLaw.Semantics.Constitution.Personnel

namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization CnLaw.Syntax


/-- 第62条第1—3项明列的行为类别。立法与监督分别建模，不把监督等同制定法律。 -/
@[legal_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 其他基本法律仍须属于基本法律；不由兜底词自动认定某一普通法律应
由全国人大制定。实际基本法律性质可能须独立认定。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive BasicLawClass where
  | criminal | civil | stateInstitutions | otherBasicLaw
  deriving DecidableEq

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Function.ofClauseKey (key : (ClauseKey `legislativeAction)) : Option Function :=
  match key.id.key with
  | "cn.action.amendConstitution" => some .amendConstitution
  | "cn.action.superviseImplementation" => some .superviseImplementation
  | "cn.action.enactBasicLaw" => some .enactBasicLaw
  | "cn.action.amendBasicLaw" => some .amendBasicLaw
  | _ => none

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def BasicLawClass.ofClauseKey (key : (ClauseKey `lawClass)) : Option BasicLawClass :=
  match key.id.key with
  | "cn.lawClass.criminal" => some .criminal
  | "cn.lawClass.civil" => some .civil
  | "cn.lawClass.stateInstitutions" => some .stateInstitutions
  | "cn.lawClass.otherBasicLaw" => some .otherBasicLaw
  | _ => none

end CnLaw.Semantics.Constitution.LegislativePowers

namespace CnLaw.Semantics.Constitution.ListedPowers
open CnLaw.Organization CnLaw.Syntax


/-- 第62条第10—15项中的审查、批准、改变、撤销和决定为不同法定动作，不能仅凭同一事项认定所有动作都属于职权。 -/
@[legal_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

/-- 第62条第10—15项按计划、预算、常委会决定、区划、特别行政区及战争和平区分对象。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第16项是真正开放的其他职权依据：某事项是否应由最高国家权力机关
行使须独立确认，不将本项当作自授权或任意决定权。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive ResidualPowerBasis where
  | highestStatePowerOrganMatter deriving DecidableEq

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Action.ofClauseKey (key : (ClauseKey `disposition)) : Option Action :=
  match key.id.key with
  | "cn.action.examine" => some .examine
  | "cn.action.approve" => some .approve
  | "cn.action.change" => some .change
  | "cn.action.revoke" => some .revoke
  | "cn.action.decide" => some .decide
  | _ => none

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Subject.ofClauseKey (key : (ClauseKey `subject)) : Option Subject :=
  match key.id.key with
  | "cn.subject.developmentPlan" => some .developmentPlan
  | "cn.subject.planExecutionReport" => some .planExecutionReport
  | "cn.subject.stateBudget" => some .stateBudget
  | "cn.subject.budgetExecutionReport" => some .budgetExecutionReport
  | "cn.subject.standingCommitteeDecision" => some .standingCommitteeDecision
  | "cn.subject.provinceEstablishment" => some .provinceEstablishment
  | "cn.subject.autonomousRegionEstablishment" => some .autonomousRegionEstablishment
  | "cn.subject.municipalityEstablishment" => some .municipalityEstablishment
  | "cn.subject.sarEstablishment" => some .sarEstablishment
  | "cn.subject.sarSystem" => some .sarSystem
  | "cn.subject.warAndPeace" => some .warAndPeace
  | _ => none

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def ResidualPowerBasis.ofClauseKey (key : (ClauseKey `delegation)) : Option ResidualPowerBasis :=
  match key.id.key with
  | "cn.delegation.highestStatePowerOrganMatter" => some .highestStatePowerOrganMatter
  | _ => none

end CnLaw.Semantics.Constitution.ListedPowers

namespace CnLaw.Semantics.Constitution.CongressPowerSelection

open CnLaw.Objects

/-- 兜底事项中来自同一机关称谓的三个不同限定。 -/
@[deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive ResidualQualifier where
  | rank (id : ObjectId)
  | domain (id : ObjectId)
  | category (id : ObjectId)
  deriving DecidableEq

end CnLaw.Semantics.Constitution.CongressPowerSelection

/-! 旧查询的动作、职位与机关类型，仅从正式条文向旧接口转换。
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
