import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold

namespace CnLaw.VotingThreshold
open CnLaw.Organization

/-- Evaluate a count against its own reference population. Missing or impossible
    observations cannot establish either side of the threshold. The caller
    selects the event, role and population before supplying the observation. -/
def RatioThreshold.status (threshold : RatioThreshold) : Option (Nat × Nat) → FactStatus
  | some (count, total) =>
    if threshold.valid && total > 0 && count ≤ total then
      FactStatus.ofBool (threshold.meets count total)
    else .undetermined
  | none => .undetermined

end CnLaw.VotingThreshold
