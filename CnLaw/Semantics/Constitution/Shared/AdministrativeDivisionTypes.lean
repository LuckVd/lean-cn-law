import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.Constitution.LocalOrgans

/-- 宪法第30、31、95条所用行政区划类别的统一类型。
保留原地方机关专题的名称以便调用方复用同一类型；地区、人民公社是历史制度的分类，不能放进2018年各款的现行名单。 -/
@[legal_model, legal_non_action] inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty | specialAdministrativeRegion
  | region | peopleCommune
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.LocalOrgans
