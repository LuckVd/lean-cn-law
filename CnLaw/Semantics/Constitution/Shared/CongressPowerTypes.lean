import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization


/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_non_action] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 第62条选举、决定人选与第63条罢免的动作不同，即使职务相同也不合并。 -/
@[legal_action] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

/-- 第62条明列的提名职务，不能从机关身份推定本次提名已经作出。 -/
@[legal_non_action] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。
人事权限记录包含有权机关、动作、职位及可能的提名来源。none 是本条没有明列提名条件，不意味着所有程序均可省略。 -/
structure Power where
  actor : CnLaw.Objects.ObjectId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.Personnel

namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization


/-- 第62条第1—3项明列的行为类别。立法与监督分别建模，不把监督等同制定法律。 -/
@[legal_action] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 其他基本法律仍须属于基本法律；不由兜底词自动认定某一普通法律应
由全国人大制定。实际基本法律性质可能须独立认定。 -/
@[legal_non_action] inductive BasicLawClass where
  | criminal | civil | stateInstitutions | otherBasicLaw
  deriving DecidableEq

end CnLaw.Semantics.Constitution.LegislativePowers

namespace CnLaw.Semantics.Constitution.ListedPowers
open CnLaw.Organization


/-- 第62条第10—15项中的审查、批准、改变、撤销和决定为不同法定动作，不能仅凭同一事项认定所有动作都属于职权。 -/
@[legal_action] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

/-- 第62条第10—15项按计划、预算、常委会决定、区划、特别行政区及战争和平区分对象。 -/
@[legal_non_action] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第16项是真正开放的其他职权依据：某事项是否应由最高国家权力机关
行使须独立确认，不将本项当作自授权或任意决定权。 -/
@[legal_non_action] inductive ResidualPowerBasis where
  | highestStatePowerOrganMatter deriving DecidableEq

end CnLaw.Semantics.Constitution.ListedPowers

namespace CnLaw.Semantics.Constitution.CongressPowerSelection

open CnLaw.Objects

/-- 兜底事项中来自同一机关称谓的三个不同限定。 -/
inductive ResidualQualifier where
  | rank (id : ObjectId)
  | domain (id : ObjectId)
  | category (id : ObjectId)
  deriving DecidableEq

end CnLaw.Semantics.Constitution.CongressPowerSelection
