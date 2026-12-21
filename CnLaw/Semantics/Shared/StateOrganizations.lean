import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.Semantics.Shared.StateOrganizations

open CnLaw.Organization
open CnLaw.Semantics.Constitution.GeneralPrinciple

/-- 仅为旧接口保留；来源节点负责定义和登记中华人民共和国。 -/
@[legal_auxiliary "旧接口兼容；对象由宪法第一条相应节点定义",
  deprecated "Use the named organization at the Constitution Article 1 source node."
    (since := "2026-12-18")]
abbrev PRC : TemporalOrganization := stateNature.subject

@[legal_auxiliary "旧接口兼容；不另行声明组织标识",
  deprecated "Use the organization identifier from the Constitution Article 1 source node."
    (since := "2026-12-18")]
abbrev prcOrgId : CnLaw.Objects.ObjectId := stateNature.subject.id

end CnLaw.Semantics.Shared.StateOrganizations
