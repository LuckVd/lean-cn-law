import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人大的人事选举、决定人选与罢免（第62条第4—9项、第63条第1—6项）

2018年修正文本以职务、行为、必要提名依据分别建模；个案资格、投票与程序不在本模块内。

## 职务列举与提名证据
第62条既包括选举主席、副主席、军委主席以及监察、法院、检察机关负责人，也包括按特定提名者决定国务院或军委有关人选。
“选举”与“决定人选”不是同一动作；模型中提名依据由职务路线确定，缺证不得等同于提名条件满足。
第63条罢免列举与第62条人选路线共用职务类型，但本条并未明示与选择路线相同的提名条件。
具体资格、投票有效性、提名提请是否真实及实际任免程序由其他法源与事实核对。
-/

namespace CnLaw.Semantics.Constitution.CongressRemoval
open CnLaw.Semantics.Constitution

private def convertedRemoval : Option (Personnel.Action × List (List Personnel.Power)) :=
  let model := (StateInstitution.removals.modelAt .amended2018).get (by rfl)
  let (identity, _, action, groups) := model.expected
  let converted : Option (Personnel.Action × List (List Personnel.Power)) := do
    let act ← Personnel.Action.ofClauseKey action
    let members ← groups.mapM fun group => group.mapM fun (_, office) => do
      return (⟨identity, act, ← Personnel.Office.ofClauseKey office, none⟩ : Personnel.Power)
    return (act, members)
  converted

@[legal_model]
def current : CnLaw.LegalModel
    (CnLaw.Organization.OrgId × CnLaw.NKind × Personnel.Action × List (List Personnel.Power)) :=
  let model := (StateInstitution.removals.modelAt .amended2018).get (by rfl)
  let result := convertedRemoval.get (by decide +kernel)
  ⟨model.reading, (model.expected.1, model.expected.2.1, result.1, result.2)⟩

end CnLaw.Semantics.Constitution.CongressRemoval

namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第4—9项：选举与决定人选 -/

/-- 有限表示类型的全部构造子，用于穷尽输入而非法定范围假设。 -/
@[legal_auxiliary "穷尽表示类型供选任与罢免模型计算，不作为任何版本的法定职务名单"]
def officeUniverse : List Office :=
  [.president,.vicePresident,.premier,.vicePremier,.stateCouncillor,.minister,
   .commissionDirector,.auditorGeneral,.secretaryGeneral,.militaryChair,.militaryMember,
   .supervisionDirector,.courtPresident,.procuratorGeneral]

@[legal_auxiliary "有限类型全集的覆盖证明，不是法律职权判断"]
theorem officeUniverse_complete (office : Office) : office ∈ officeUniverse := by
  cases office <;> decide

@[legal_auxiliary "从正式条文树读取按印刷项分组的权能"]
def selectionItemRoutes : List (List Power) :=
  CongressPowers.current.expected.2.2.2.2.2.1

@[legal_auxiliary "查询第六十二条 2018 年版的选择路线"]
private def selectionRoutes : List Power := selectionItemRoutes.flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
@[legal_auxiliary "以正式句树证明既有全域查询覆盖 2018 年职务"]
private theorem selectionHasOffice :
    officeUniverse.all (fun office => (selectionRoutes.find? (·.office == office)).isSome) = true := by
  decide +kernel

@[legal_auxiliary "对已证明覆盖职务全集的路线执行全域查询"]
private def coveredOfficeRoute (routes : List Power)
    (covers : officeUniverse.all (fun office => (routes.find? (·.office == office)).isSome) = true)
    (office : Office) : Power :=
  (routes.find? (·.office == office)).get
    ((List.all_eq_true (l := officeUniverse)
      (p := fun candidate => (routes.find? (·.office == candidate)).isSome)).mp
        covers office (officeUniverse_complete office))

/-- 既有全域入口读取第六十二条 2018 年版的树模型。 -/
@[legal_model] def selectionForOffice : Office → Power :=
  coveredOfficeRoute selectionRoutes selectionHasOffice

@[deprecated selectionForOffice (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev selection : Office → Power := selectionForOffice

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。
有提名者时核对相应外部认定，没有本条明列提名条件时不增造该事实要求；不判断其他任职手续。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment


private def selectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
    { source := (constitutionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大按所列职务分别选举或根据特定提名人决定人选。"
      scopeNote := "提名须针对该次人选；决定人选不等同于任命生效。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }

@[legal_model] def selectionRouteModelBinding :=
  CnLaw.LegalModel.mk selectionReading (selectionForOffice, Power.nominationEvidence)

/-! ## 第63条第1—6项：罢免职务 -/

@[legal_auxiliary "按正式条文树读取 2018 年版罢免各项"]
def removalItemRoutes : List (List Power) :=
  CongressRemoval.current.expected.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
@[legal_auxiliary "由正式树核验 2018 年兼容查询覆盖全部职位值"]
private theorem removalHasOffice :
    officeUniverse.all (fun office => (removalItemRoutes.flatten.find? (·.office == office)).isSome) = true := by
  decide +kernel

/-- 2018 年罢免职务查询使用同一正式条文树。 -/
@[legal_model] def removalForOffice : Office → Power :=
  coveredOfficeRoute removalItemRoutes.flatten removalHasOffice

@[deprecated removalForOffice (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev removal : Office → Power := removalForOffice

@[legal_model] def removalRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := (editionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大有权罢免各项所列职务。"
      scopeNote := "本条未列提名条件，其他程序法源另查。"
      supporting := [⟨(editionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((removalForOffice))

end CnLaw.Semantics.Constitution.Personnel
