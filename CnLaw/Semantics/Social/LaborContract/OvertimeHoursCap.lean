import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# CnLaw.Semantics.OvertimeHoursCap — 《劳动法》第 41 条延长工作时间上限语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国劳动法》（1994 年 7 月 5 日第八届全国人民代表大会常务委员会第八次会议通过，
2009 年 8 月 27 日第一次修正，2018 年 12 月 29 日第二次修正，全国库版别键 `2018-12-29`）第四十一条
（语料 `corpus/labor_law.md` 第 213 行），
对用人单位延长工作时间的协商程序要件、一般每日上限、特殊原因每日上限及每月累计上限进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 41 条简称指代。

计量口径：统一以分钟（`Nat`，1 小时 = 60 分钟）为时间计量单位，避免非整小时加班截断；
每日延长工作时间与当月累计延长工作时间均以 `Option Nat` 承载（`none` 表示尚未核定，返回待核定，不静默归零）。

1. **三项法定时间上限与精确换算**（第 41 条）：“一般每日不得超过一小时；因特殊原因需要延长工作时间的，
   在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。”
   对应分钟上限分别为 60 分钟（1 小时）、180 分钟（3 小时）与 2160 分钟（36 小时），
   经证明三项法定上限严格递增且与小时换算精确一致（`art41_statutory_caps_exact`）。

2. **日上限与月上限余量、超限守恒**（第 41 条）：在法定上限以内时，实际延长分钟数与剩余可延长分钟数之和恒等于法定上限
   （`art41_daily_allowance_conserved`、`art41_monthly_allowance_conserved`）；
   超出法定上限时，法定上限与超限分钟数之和恒等于实际延长分钟数且超限分钟数严格大于 0
   （`art41_daily_excess_conserved`、`art41_monthly_excess_conserved`）。

3. **协商程序、健康保障与超限违法要件**（第 41 条）：“用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间”，
   欠缺生产经营需要、未与工会协商或未与劳动者协商的，均不合法（`art41_consultation_required`）；
   因特殊原因延长工作时间但未满足身体健康保障条件的，不合法（`art41_special_reason_requires_health`）；
   一般情形每日超过 1 小时、特殊原因每日超过 3 小时或每月累计超过 36 小时的，均不合法
   （`art41_general_daily_over_one_hour_unlawful`、`art41_special_daily_over_three_hours_unlawful`、
   `art41_monthly_over_36_hours_unlawful`）；每日或每月延长工作时间未核定（`none`）时保持待核定
   （`art41_missing_daily_pending`、`art41_missing_monthly_pending`）；合法性全称充要条件一并获证
   （`art41_lawful_iff`）。

4. **具体算例**（第 41 条）：一般情形下，每日延长 1 小时（60 分钟）合法，延长 1 小时 1 分钟（61 分钟）即违法且超限 1 分钟
   （`art41_general_daily_boundary_concrete`）；特殊原因且保障身体健康条件下，每日延长 3 小时（180 分钟）合法，
   延长 3 小时 1 分钟（181 分钟）即违法且超限 1 分钟，未保障身体健康时即使仅延长 3 小时亦违法
   （`art41_special_daily_boundary_concrete`）；当月累计延长 36 小时（2160 分钟）合法，累计 37 小时（2220 分钟）
   或 36 小时 1 分钟（2161 分钟）均违法，每日或每月时长为 `none` 时返回待核定
   （`art41_monthly_and_none_concrete`）。

建模边界：本模块不建模《劳动法》第 42 条紧急情形下不受第 41 条限制的例外情形，不建模经批准实行的综合计算工时工作制
或不定时工作制（第 39 条），不建模违法延长工作时间的行政处罚（第 90 条），亦不建模何为生产经营需要、特殊原因或
保障劳动者身体健康的个案事实认定——上述裁量事实由审理者认定。与既有 `CnLaw/Semantics/Social/LaborContract/Overtime.lean`
（《劳动法》第 44 条与人社部〔2025〕2 号文加班工资支付标准）条文不重叠、分工互补，本模块不改动第 44 条加班费计算规则。
-/

namespace CnLaw.Semantics.OvertimeHoursCap

open CnLaw CnLaw.LawSource CnLaw.Interpretation

/-! ## 一、法定延长工作时间上限与精确分钟换算（第 41 条） -/

/-- 每小时折合 60 分钟。 -/
@[legal_auxiliary "公历时间小时与分钟的通用计量换算常量，不构成独立法律判断"]
def minutesPerHour : Nat := 60

/-- 第 41 条：“一般每日不得超过一小时”（60 分钟）。 -/
@[legal_model] def normalDailyCapMinutes : Nat := 60

/-- 第 41 条：“因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时”（180 分钟）。 -/
@[legal_model] def specialDailyCapMinutes : Nat := 180

/-- 第 41 条：“但是每月不得超过三十六小时”（2160 分钟）。 -/
@[legal_model] def monthlyCapMinutes : Nat := 2160

/-- 第 41 条：延长工作时间的事由类型（一般情形与特殊原因情形）。 -/
@[legal_model, legal_non_action] inductive OvertimeReason where
  | general
  | specialReason
  deriving Repr, DecidableEq

/-- 第 41 条：依事由类型确定适用的每日延长工作时间法定上限（单位：分钟）。 -/
@[legal_model] def applicableDailyCapMinutes (r : OvertimeReason) : Nat :=
  match r with
  | .general => normalDailyCapMinutes
  | .specialReason => specialDailyCapMinutes

/-- 第 41 条：当日延长工作时间未超限时，剩余可延长分钟数。 -/
@[legal_model] def remainingDailyAllowanceMinutes (r : OvertimeReason) (dailyMins : Nat) : Nat :=
  applicableDailyCapMinutes r - dailyMins

/-- 第 41 条：当日延长工作时间超出法定上限的分钟数。 -/
@[legal_model] def excessDailyMinutes (r : OvertimeReason) (dailyMins : Nat) : Nat :=
  dailyMins - applicableDailyCapMinutes r

/-- 第 41 条：当月累计延长工作时间未超限时，剩余可延长分钟数。 -/
@[legal_model] def remainingMonthlyAllowanceMinutes (monthlyMins : Nat) : Nat :=
  monthlyCapMinutes - monthlyMins

/-- 第 41 条：当月累计延长工作时间超出 36 小时法定上限的分钟数。 -/
@[legal_model] def excessMonthlyMinutes (monthlyMins : Nat) : Nat :=
  monthlyMins - monthlyCapMinutes

/-! ## 二、协商程序、健康保障与时长上限合法性判定（第 41 条） -/

/-- 第 41 条：延长工作时间安排输入——是否因生产经营需要、是否经与工会和劳动者协商、
事由类型、是否满足保障劳动者身体健康条件，以及每日与当月累计延长工作时间（单位：分钟，`none` 表示未核定）。 -/
@[legal_model] structure OvertimeSchedule where
  businessNeed : Bool
  unionConsulted : Bool
  workerConsulted : Bool
  reason : OvertimeReason
  healthSafeguarded : Bool
  dailyOvertimeMinutes : Option Nat
  monthlyOvertimeMinutes : Option Nat
  deriving Repr, DecidableEq

/-- 第 41 条：延长工作时间合法性评估结果（合法、违法、时长未核定待核验）。 -/
@[legal_auxiliary "延长工作时间合法性评估的三值判定状态，非法条明列对象或动作类别"]
inductive OvertimeLegality where
  | lawful
  | unlawful
  | pendingVerification
  deriving Repr, DecidableEq

/-- 第 41 条：“用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间”的程序前提。 -/
@[legal_model] def proceduralPrerequisitesMet (s : OvertimeSchedule) : Bool :=
  s.businessNeed && s.unionConsulted && s.workerConsulted

/-- 第 41 条：特殊原因延长工作时间须满足“在保障劳动者身体健康的条件下”的前提；一般情形不另设该额外字段限制。 -/
@[legal_model] def healthConditionMet (s : OvertimeSchedule) : Bool :=
  match s.reason with
  | .general => true
  | .specialReason => s.healthSafeguarded

/-- 第 41 条：判断当日延长分钟数是否未超过适用日上限。 -/
@[legal_model] def dailyWithinCap (r : OvertimeReason) (dailyMins : Nat) : Bool :=
  decide (dailyMins ≤ applicableDailyCapMinutes r)

/-- 第 41 条：判断当月累计延长分钟数是否未超过 36 小时（2160 分钟）月上限。 -/
@[legal_model] def monthlyWithinCap (monthlyMins : Nat) : Bool :=
  decide (monthlyMins ≤ monthlyCapMinutes)

/-- 《劳动法》第 41 条：延长工作时间合法性综合判定。
每日或当月累计延长分钟数为 `none` 时返回 `pendingVerification`，不静默归零。 -/
@[legal_model] def assessOvertimeLegality (s : OvertimeSchedule) : OvertimeLegality :=
  match s.dailyOvertimeMinutes, s.monthlyOvertimeMinutes with
  | some d, some m =>
    if proceduralPrerequisitesMet s && healthConditionMet s &&
        dailyWithinCap s.reason d && monthlyWithinCap m then
      .lawful
    else
      .unlawful
  | _, _ => .pendingVerification

/-! ## 三、法源—解释绑定与逐条 NormVerify 机器对照（《劳动法》第 41 条） -/

/-- 第 41 条一般延长工作时间许可范围（已获结构化抽取投影核验层）。
仅核对一般情形“用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时”；
特殊原因须保障劳动者身体健康的分句另行拆分保留原文映射并单列为抽取层未独立核验。 -/
@[legal_model] def art41GeneralOvertimeScope : LegalModel (List OvertimeReason) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 41) "1"
      "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。")
    "用人单位因生产经营需要并经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；特殊原因延长工作时间及其身体健康保障前提由独立模型与业务定理另行约束。"
    "本模型仅将第 41 条前段一般许可（`.general`）接入结构化抽取投影核验；上游快照 `CnLawNational.N.Social.S010.i_55` 的行为短语与条件数组均未抽取“在保障劳动者身体健康的条件下”，故后段特殊原因分支不经本投影固定追加，而由 `art41SpecialOvertimeScope` 保留原文映射并单列为未独立核验。"
    [.general]
    (assumptions := ["统一按分钟精确计量（1 小时 = 60 分钟），不作非整小时截断。"])
    (externalFacts := ["是否具有生产经营需要、是否经与工会和劳动者协商、每日与当月累计延长分钟数。"])

/-- 第 41 条前段一般延长工作时间许可词表（仅映射一般情形分句，不硬编码追加特殊原因）。 -/
@[legal_model] def art41GeneralOvertimeMapping :
    LegalModel.EnumerationMapping art41GeneralOvertimeScope :=
  art41GeneralOvertimeScope.mapSingle
    "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时"

/-- 第 41 条一般许可 `CnLawNational.N` 抽取记录对照投影：仅从 `i_55` 的一般许可短句解码 `[.general]`，
核对许可主体、生产经营需要与协商前提及快照原文数量字段；绝不将固定追加的 `.specialReason` 视作从一般短句解析所得。 -/
@[norm_projection] def art41GeneralOvertimeProjection :
    LegalModel.EnumerationProjection art41GeneralOvertimeScope :=
  art41GeneralOvertimeMapping.statement .permission "用人单位"
    (decode := art41GeneralOvertimeMapping.decodeWrapped
      "用人单位由于生产经营需要，" "，一般每日不得超过一小时")
    (prerequisites := ["由于生产经营需要", "经与工会和劳动者协商"])
    (quantityConstraint := some "一般每日不得超过一小时；特殊原因每日不得超过三小时，每月不得超过三十六小时")
    (variants := [(fun t => t.replace "延长工作时间" "缩短工作时间", none)])
    (wrongActors := ["劳动行政部门"])

/-- 第 41 条后段特殊原因延长工作时间及身体健康保障前提（原文映射层，结构化抽取层未独立核验）。
上游锁定快照 `CnLawNational.N.Social.S010.i_55` 虽保留本段完整引文，但结构化条件数组、行为短语与数量字段均未提取
“在保障劳动者身体健康的条件下”这一实质要件，故此处保留原文词项映射以维持 98/98 字符原文对照，
不声明 `@[norm_projection]`，诚实保持第 41 条结构化抽取为部分覆盖（`partial`）；
实体健康保障门槛由业务函数 `healthConditionMet`、`assessOvertimeLegality` 及定理
`art41_special_reason_requires_health`、`art41_special_reason_health_iff`、`art41_lawful_iff` 独立约束。 -/
@[legal_model] def art41SpecialOvertimeScope : LegalModel (List OvertimeReason) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_06_010", "2018-12-29"⟩ (.ordinary 41) "1"
      "因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。")
    "因特殊原因需要延长工作时间的，必须在保障劳动者身体健康的条件下进行，且每日不得超过三小时、每月累计不得超过三十六小时。"
    "覆盖层次说明：本段已完整完成原文字符映射，但因上游抽取快照 `i_55` 缺少“在保障劳动者身体健康的条件下”结构化前提，在机器抽取对照层单列为未独立核验（无 `@[norm_projection]`）；实体业务校验见 `art41_special_reason_requires_health` 与 `art41_special_reason_health_iff`。"
    [.specialReason]
    (assumptions := ["统一按分钟精确计量（1 小时 = 60 分钟），不作非整小时截断。"])
    (externalFacts := ["是否属特殊原因、是否满足保障劳动者身体健康条件、每日与当月累计延长分钟数。"])

/-- 第 41 条后段特殊原因与健康保障前提的完整原文分句词表（供原文字符映射核对，不冒充抽取前提已核）。 -/
@[legal_model] def art41SpecialOvertimeMapping :
    LegalModel.EnumerationMapping art41SpecialOvertimeScope :=
  art41SpecialOvertimeScope.mapSingle
    "因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时"

/-- 验证一般许可投影仅从一般许可短句解出 `[.general]`（不伪造追加 `.specialReason`），
且将“延长工作时间”改写为“缩短工作时间”时解码失败关闭。 -/
theorem art41_general_projection_scoped_only_to_general :
    art41GeneralOvertimeProjection.decode "经与工会和劳动者协商后可以延长工作时间" = some [.general] ∧
    art41GeneralOvertimeProjection.decode "经与工会和劳动者协商后可以缩短工作时间" = none := by
  simp [art41GeneralOvertimeProjection, LegalModel.EnumerationMapping.statement,
    LegalModel.EnumerationProjection.statement, LegalModel.EnumerationMapping.decodeWrapped,
    art41GeneralOvertimeMapping, LegalModel.mapSingle, LegalModel.EnumerationMapping.single,
    LegalModel.EnumerationMapping.decode, art41GeneralOvertimeScope, LegalModel.literal, guard]

/-- 第 41 条法定上限、余量超限计算与程序/健康/合法性综合判定函数的直接法源绑定。 -/
@[legal_model] def art41OvertimeRulesModel :
    LegalModel ((Nat × Nat × Nat) × (OvertimeReason → Nat) ×
      (OvertimeReason → Nat → Nat) × (OvertimeReason → Nat → Nat) ×
      (Nat → Nat) × (Nat → Nat) × (OvertimeSchedule → Bool) ×
      (OvertimeSchedule → Bool) × (OvertimeReason → Nat → Bool) ×
      (Nat → Bool) × (OvertimeSchedule → OvertimeLegality)) :=
  art41GeneralOvertimeScope.withExpected
    ((normalDailyCapMinutes, specialDailyCapMinutes, monthlyCapMinutes),
     applicableDailyCapMinutes, remainingDailyAllowanceMinutes, excessDailyMinutes,
     remainingMonthlyAllowanceMinutes, excessMonthlyMinutes, proceduralPrerequisitesMet,
     healthConditionMet, dailyWithinCap, monthlyWithinCap, assessOvertimeLegality)
    (conclusion := "将第 41 条三项法定上限、日/月余量与超限计算、程序协商前提、特殊原因健康保障条件及合法性综合判定函数直接绑定至第 41 条原文。")

/-! ## 四、守恒与合法性边界定理（第 41 条） -/

/-- 第 41 条：三项法定上限与小时换算精确一致，且满足 1 小时 < 3 小时 < 36 小时。 -/
theorem art41_statutory_caps_exact :
    normalDailyCapMinutes = 1 * minutesPerHour ∧
    specialDailyCapMinutes = 3 * minutesPerHour ∧
    monthlyCapMinutes = 36 * minutesPerHour ∧
    normalDailyCapMinutes < specialDailyCapMinutes ∧
    specialDailyCapMinutes < monthlyCapMinutes := by
  decide

/-- 第 41 条守恒定理（日上限以内）：当日延长分钟数与剩余可延长分钟数之和恒等于适用日上限。 -/
theorem art41_daily_allowance_conserved (r : OvertimeReason) (d : Nat)
    (h : d ≤ applicableDailyCapMinutes r) :
    d + remainingDailyAllowanceMinutes r d = applicableDailyCapMinutes r := by
  cases r <;> simp [remainingDailyAllowanceMinutes, applicableDailyCapMinutes,
    normalDailyCapMinutes, specialDailyCapMinutes] at h ⊢ <;> omega

/-- 第 41 条守恒定理（超出日上限）：适用日上限与超限分钟数之和恒等于当日实际延长分钟数，且超限分钟数大于 0。 -/
theorem art41_daily_excess_conserved (r : OvertimeReason) (d : Nat)
    (h : applicableDailyCapMinutes r < d) :
    applicableDailyCapMinutes r + excessDailyMinutes r d = d ∧
    0 < excessDailyMinutes r d := by
  cases r <;> simp [excessDailyMinutes, applicableDailyCapMinutes,
    normalDailyCapMinutes, specialDailyCapMinutes] at h ⊢ <;> omega

/-- 第 41 条守恒定理（月上限以内）：当月累计延长分钟数与剩余可延长分钟数之和恒等于 2160 分钟（36 小时）。 -/
theorem art41_monthly_allowance_conserved (m : Nat) (h : m ≤ monthlyCapMinutes) :
    m + remainingMonthlyAllowanceMinutes m = monthlyCapMinutes := by
  simp [remainingMonthlyAllowanceMinutes, monthlyCapMinutes] at h ⊢
  omega

/-- 第 41 条守恒定理（超出月上限）：2160 分钟月上限与超限分钟数之和恒等于当月实际延长分钟数，且超限分钟数大于 0。 -/
theorem art41_monthly_excess_conserved (m : Nat) (h : monthlyCapMinutes < m) :
    monthlyCapMinutes + excessMonthlyMinutes m = m ∧
    0 < excessMonthlyMinutes m := by
  simp [excessMonthlyMinutes, monthlyCapMinutes] at h ⊢
  omega

/-- 第 41 条：每日延长工作时间未核定（`none`）时返回待核定，不静默归零或推定合法。 -/
theorem art41_missing_daily_pending (s : OvertimeSchedule)
    (h : s.dailyOvertimeMinutes = none) :
    assessOvertimeLegality s = .pendingVerification := by
  simp [assessOvertimeLegality, h]

/-- 第 41 条：当月累计延长工作时间未核定（`none`）时返回待核定，不静默归零或推定合法。 -/
theorem art41_missing_monthly_pending (s : OvertimeSchedule)
    (h : s.monthlyOvertimeMinutes = none) :
    assessOvertimeLegality s = .pendingVerification := by
  cases hd : s.dailyOvertimeMinutes <;> simp [assessOvertimeLegality, hd, h]

/-- 第 41 条：欠缺生产经营需要、未与工会协商或未与劳动者协商的，延长工作时间不合法。 -/
theorem art41_consultation_required (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m)
    (h : s.businessNeed = false ∨ s.unionConsulted = false ∨ s.workerConsulted = false) :
    assessOvertimeLegality s = .unlawful := by
  rcases h with h | h | h <;>
    simp [assessOvertimeLegality, proceduralPrerequisitesMet, hd, hm, h]

/-- 第 41 条：因特殊原因延长工作时间而未保障劳动者身体健康的，不合法。 -/
theorem art41_special_reason_requires_health (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m)
    (hr : s.reason = .specialReason) (hh : s.healthSafeguarded = false) :
    assessOvertimeLegality s = .unlawful := by
  simp [assessOvertimeLegality, healthConditionMet, hd, hm, hr, hh]

/-- 第 41 条特殊原因健康保障双态充要对照：在生产经营需要、工会与劳动者协商均具备，
且日、月延长分钟数均已知并在 180 分钟 / 2160 分钟法定上限以内时，延长工作时间合法当且仅当保障劳动者身体健康。 -/
theorem art41_special_reason_health_iff (d m : Nat) (hd : d ≤ specialDailyCapMinutes)
    (hm : m ≤ monthlyCapMinutes) (health : Bool) :
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := health
      , dailyOvertimeMinutes := some d, monthlyOvertimeMinutes := some m } = .lawful ↔
      health = true := by
  cases health <;> simp [assessOvertimeLegality, proceduralPrerequisitesMet, healthConditionMet,
    dailyWithinCap, applicableDailyCapMinutes, monthlyWithinCap, hd, hm]

/-- 第 41 条特殊原因 180 分钟 / 2160 分钟临界正反对照：保障身体健康合法，不保障身体健康即违法。 -/
theorem art41_special_reason_health_contrast :
    let schedule := fun health =>
      ({ businessNeed := true, unionConsulted := true, workerConsulted := true
       , reason := .specialReason, healthSafeguarded := health
       , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 2160 } : OvertimeSchedule)
    assessOvertimeLegality (schedule true) = .lawful ∧
    assessOvertimeLegality (schedule false) = .unlawful := by
  decide

/-- 第 41 条：一般情形下每日延长工作时间超过 1 小时（60 分钟）的，不合法。 -/
theorem art41_general_daily_over_one_hour_unlawful (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m)
    (hr : s.reason = .general) (hover : normalDailyCapMinutes < d) :
    assessOvertimeLegality s = .unlawful := by
  have hnot : ¬ (d ≤ normalDailyCapMinutes) := by omega
  simp [assessOvertimeLegality, dailyWithinCap, applicableDailyCapMinutes, hd, hm, hr, hnot]

/-- 第 41 条：特殊原因情形下每日延长工作时间超过 3 小时（180 分钟）的，不合法。 -/
theorem art41_special_daily_over_three_hours_unlawful (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m)
    (hr : s.reason = .specialReason) (hover : specialDailyCapMinutes < d) :
    assessOvertimeLegality s = .unlawful := by
  have hnot : ¬ (d ≤ specialDailyCapMinutes) := by omega
  simp [assessOvertimeLegality, dailyWithinCap, applicableDailyCapMinutes, hd, hm, hr, hnot]

/-- 第 41 条：无论事由类型如何，当月累计延长工作时间超过 36 小时（2160 分钟）的，均不合法。 -/
theorem art41_monthly_over_36_hours_unlawful (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m)
    (hover : monthlyCapMinutes < m) :
    assessOvertimeLegality s = .unlawful := by
  have hnot : ¬ (m ≤ monthlyCapMinutes) := by omega
  simp [assessOvertimeLegality, monthlyWithinCap, hd, hm, hnot]

/-- 第 41 条全称充要条件：日、月时长均已核定时，延长工作时间合法，当且仅当生产经营需要、
工会与劳动者协商、身体健康保障条件均成立，且日、月延长时长均未超过法定上限。 -/
theorem art41_lawful_iff (s : OvertimeSchedule) (d m : Nat)
    (hd : s.dailyOvertimeMinutes = some d) (hm : s.monthlyOvertimeMinutes = some m) :
    assessOvertimeLegality s = .lawful ↔
      s.businessNeed = true ∧
      s.unionConsulted = true ∧
      s.workerConsulted = true ∧
      healthConditionMet s = true ∧
      d ≤ applicableDailyCapMinutes s.reason ∧
      m ≤ monthlyCapMinutes := by
  simp [assessOvertimeLegality, proceduralPrerequisitesMet, dailyWithinCap, monthlyWithinCap,
    hd, hm, and_assoc]

/-! ## 五、法定上限两侧具体算例核验（第 41 条） -/

/-- 第 41 条具体算例（一）：一般情形下，每日延长 1 小时（60 分钟）合法；
延长 1 小时 1 分钟（61 分钟）即违法且超限 1 分钟；延长 2 小时（120 分钟）在一般情形下违法，
但在特殊原因且保障身体健康条件下合法。 -/
theorem art41_general_daily_boundary_concrete :
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 600
      } = .lawful ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := some 61, monthlyOvertimeMinutes := some 601
      } = .unlawful ∧
    excessDailyMinutes .general 61 = 1 ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := some 120, monthlyOvertimeMinutes := some 600
      } = .unlawful ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := true
      , dailyOvertimeMinutes := some 120, monthlyOvertimeMinutes := some 600
      } = .lawful := by
  decide

/-- 第 41 条具体算例（二）：特殊原因情形下，保障身体健康时每日延长 3 小时（180 分钟）合法；
延长 3 小时 1 分钟（181 分钟）即违法且超限 1 分钟；未保障身体健康时即使仅延长 3 小时亦违法。 -/
theorem art41_special_daily_boundary_concrete :
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := true
      , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 1800
      } = .lawful ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := true
      , dailyOvertimeMinutes := some 181, monthlyOvertimeMinutes := some 1801
      } = .unlawful ∧
    excessDailyMinutes .specialReason 181 = 1 ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := false
      , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 1800
      } = .unlawful := by
  decide

/-- 第 41 条具体算例（三）：当月累计延长 36 小时（2160 分钟）合法且余量为 0；
当月累计延长 37 小时（2220 分钟）违法且超限 60 分钟，36 小时 1 分钟（2161 分钟）亦违法；
每日或当月时长未核定（`none`）时均返回待核定。 -/
theorem art41_monthly_and_none_concrete :
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := true
      , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 2160
      } = .lawful ∧
    remainingMonthlyAllowanceMinutes 2160 = 0 ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .specialReason, healthSafeguarded := true
      , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 2220
      } = .unlawful ∧
    excessMonthlyMinutes 2220 = 60 ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 2161
      } = .unlawful ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := none, monthlyOvertimeMinutes := some 600
      } = .pendingVerification ∧
    assessOvertimeLegality
      { businessNeed := true, unionConsulted := true, workerConsulted := true
      , reason := .general, healthSafeguarded := true
      , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := none
      } = .pendingVerification := by
  decide

/-- Main.lean 演示输出入口：展示第 41 条一般 1 小时、特殊原因 3 小时与月累计 36 小时法定上限判定算例。 -/
@[legal_auxiliary "Main.lean 命令行演示输出入口，仅格式化既有模型结果，不引入额外法律判断"]
def demoOutput : IO Unit := do
  let general1h : OvertimeSchedule :=
    { businessNeed := true, unionConsulted := true, workerConsulted := true
    , reason := .general, healthSafeguarded := true
    , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 600
    }
  let generalOver : OvertimeSchedule := { general1h with dailyOvertimeMinutes := some 61 }
  let special3h : OvertimeSchedule :=
    { businessNeed := true, unionConsulted := true, workerConsulted := true
    , reason := .specialReason, healthSafeguarded := true
    , dailyOvertimeMinutes := some 180, monthlyOvertimeMinutes := some 2160
    }
  let monthly37h : OvertimeSchedule := { special3h with monthlyOvertimeMinutes := some 2220 }
  IO.println ""
  IO.println "《劳动法》第41条延长工作时间法定上限（1小时/3小时/36小时）"
  IO.println s!"    - 一般每日60分钟 / 61分钟: {repr (assessOvertimeLegality general1h)} / {repr (assessOvertimeLegality generalOver)}"
  IO.println s!"    - 特殊原因每日180分钟月累计36小时(2160分) / 37小时(2220分): {repr (assessOvertimeLegality special3h)} / {repr (assessOvertimeLegality monthly37h)}"

end CnLaw.Semantics.OvertimeHoursCap
