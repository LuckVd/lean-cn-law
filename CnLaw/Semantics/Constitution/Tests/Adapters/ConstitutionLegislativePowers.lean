-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers
import CnLaw.Kernel.LegalModel.EnumerationProjection

/-! Independent typed checks for the Article 62 legislative powers.
The comparison reads the formal article's expected values and independent Norm items. -/

namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.LegalModel

@[legal_auxiliary "核对第六十二条原有的独立规范短语"]
private def constitutionalAmendmentEntries : List (String × List Function) :=
  [("修改宪法",[.amendConstitution])]

@[legal_auxiliary "核对第六十二条原有的独立规范短语"]
private def supervisionEntries : List (String × List Function) :=
  [("监督宪法的实施",[.superviseImplementation])]

@[legal_auxiliary "核对第六十二条原有的独立规范短语"]
private def basicLegislationEntries : List (String × List (Function × BasicLawClass)) :=
  [("制定和修改刑事、民事、国家机构的和其他的基本法律",
    [(.enactBasicLaw,.criminal),(.amendBasicLaw,.criminal),(.enactBasicLaw,.civil),(.amendBasicLaw,.civil),
     (.enactBasicLaw,.stateInstitutions),(.amendBasicLaw,.stateInstitutions),(.enactBasicLaw,.otherBasicLaw),(.amendBasicLaw,.otherBasicLaw)])]

@[legal_auxiliary "核对第六十二条原有的独立规范短语"]
private def congressIntroductionEntries : List (String × List CnLaw.Objects.ObjectId) :=
  [("全国人民代表大会行使下列职权",[npcOrgId])]

@[legal_auxiliary "第六十二条前段核验所用的行为、类别和共同主体"]
private abbrev LegislativeCoverage :=
  List Function × List Function × List (Function × BasicLawClass) × List CnLaw.Objects.ObjectId

@[legal_auxiliary "以同一次读取取得正式条文树的明列立法和监督权能"]
private def legislativeCoverage : LegislativeCoverage :=
  let expected := CongressPowers.current.expected
  ([expected.2.2.1], [expected.2.2.2.1], expected.2.2.2.2.1, [expected.1])

@[legal_auxiliary "供完整性核验的独立短语及配对"]
private def independentLegislativeCoverage : LegislativeCoverage :=
  (constitutionalAmendmentEntries.flatMap Prod.snd, supervisionEntries.flatMap Prod.snd,
    basicLegislationEntries.flatMap Prod.snd, congressIntroductionEntries.flatMap Prod.snd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
@[legal_auxiliary "一次核验全部立法权能及其正式条文共同主体"]
private theorem legislativeCoverageMatches :
    independentLegislativeCoverage = legislativeCoverage := by
  decide +kernel

@[legal_auxiliary "合并经核对的明列行为类别，保留对应查询顺序"]
private def aggregateLegislativeFunctions (coverage : LegislativeCoverage) : List Function :=
  coverage.1 ++ coverage.2.1 ++ (coverage.2.2.1.map Prod.fst).eraseDups

@[legal_model] def legislativeFunctions : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading (aggregateLegislativeFunctions legislativeCoverage)

@[legal_model] def legislativeFunctionMapping : CnLaw.LegalModel.EnumerationMapping legislativeFunctions :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality legislativeFunctionsModelBinding.reading legislativeCoverage aggregateLegislativeFunctions
    [("修改宪法",[.amendConstitution]), ("监督宪法的实施",[.superviseImplementation]),
     ("制定和修改",[.enactBasicLaw,.amendBasicLaw])] legislativeCoverageMatches (by decide)

@[legal_model] def constitutionalAmendmentPower : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading (legislativeCoverage.1)

@[legal_model] def constitutionalAmendmentPowerMapping : EnumerationMapping constitutionalAmendmentPower :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality legislativeFunctionsModelBinding.reading legislativeCoverage (·.1) constitutionalAmendmentEntries legislativeCoverageMatches rfl

@[norm_projection] def constitutionalAmendmentPowerProjection : EnumerationProjection constitutionalAmendmentPower :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := constitutionalAmendmentPowerMapping.decode }

private def superviseConstitutionImplementationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.2" "（二）监督宪法的实施；"
  methods := [.literal]
  conclusion := "全国人大监督宪法实施。"
  scopeNote := "不排除第67条另授予常委会的监督权。"

@[legal_model] def superviseConstitutionImplementation : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk superviseConstitutionImplementationReading (legislativeCoverage.2.1)

@[legal_model] def superviseConstitutionImplementationMapping : EnumerationMapping superviseConstitutionImplementation :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality superviseConstitutionImplementationReading legislativeCoverage (·.2.1) supervisionEntries legislativeCoverageMatches rfl

@[norm_projection] def superviseConstitutionImplementationProjection : EnumerationProjection superviseConstitutionImplementation :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := superviseConstitutionImplementationMapping.decode }

private def basicLegislationPowersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.3" "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"
  methods := [.literal]
  conclusion := "全国人大制定及修改所列基本法律，其他基本法律保留其法定范围。"
  scopeNote := "基本法律性质另查，不把兜底等同于任何法律。"

@[legal_model] def basicLegislationPowers : CnLaw.LegalModel (List (Function × BasicLawClass)) :=
  CnLaw.LegalModel.mk basicLegislationPowersReading (legislativeCoverage.2.2.1)

@[legal_model] def basicLegislationMapping : EnumerationMapping basicLegislationPowers :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality basicLegislationPowersReading legislativeCoverage (·.2.2.1) basicLegislationEntries legislativeCoverageMatches rfl

@[norm_projection] def basicLegislationProjection : EnumerationProjection basicLegislationPowers :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := basicLegislationMapping.decode }

/-- 第62条的统领句确定各项共同机关及职权性质，子项须分别核验。 -/
private def congressPowerIntroductionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1" "全国人民代表大会行使下列职权："
  methods := [.literal]
  conclusion := "各编号项共同的权能行使主体为全国人大。"
  scopeNote := "具体职权及条件来自各项，不由总句推出其他权限。"

@[legal_model] def congressPowerIntroduction : CnLaw.LegalModel (List CnLaw.Objects.ObjectId) :=
  CnLaw.LegalModel.mk congressPowerIntroductionReading (legislativeCoverage.2.2.2)

@[legal_model] def congressPowerIntroductionMapping : EnumerationMapping congressPowerIntroduction :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality congressPowerIntroductionReading legislativeCoverage (·.2.2.2) congressIntroductionEntries legislativeCoverageMatches rfl

@[legal_model, legal_organization_use] def congressPowerIntroductionRefs : OrganizationReferences congressPowerIntroductionMapping :=
  ⟨fun organ => some (.organization organ)⟩

@[norm_projection] def congressPowerIntroductionProjection : EnumerationProjection congressPowerIntroduction :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],introductionSuffix := some "行使下列职权："
    decode := fun text => do
      let phrase ← text.dropSuffix? "："
      congressPowerIntroductionMapping.decode phrase.toString }

end CnLaw.Semantics.Constitution.LegislativePowers
