import SQ.Check.Fix

/-! The numerical check of the value of `π` used by the checkers. -/

namespace SQCert

theorem checkPi_ok : SQC.checkPi = true := by native_decide

end SQCert
