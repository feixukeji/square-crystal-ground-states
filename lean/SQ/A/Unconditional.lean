import SQ.A.AHalf
import SQ.A.AFifth
import SQ.A.ALo
import SQ.A.AHi
import SQ.A.Attain
import SQ.Main

/-!
# Theorem A without premises
-/

open Set SQCert

namespace SQ

theorem certificateA_half : Nonempty (CertificateA (1 / 2)) := by
  have h := certificateA_AHalf
  have e : ((dataHalf.an : ℝ) / dataHalf.ad) = 1 / 2 := by norm_num [dataHalf]
  rwa [e] at h

theorem certificateA_four_fifths : Nonempty (CertificateA (4 / 5)) := by
  have h := certificateA_AFifth
  have e : ((dataFifth.an : ℝ) / dataFifth.ad) = 4 / 5 := by norm_num [dataFifth]
  rwa [e] at h

theorem certificateA_lo : Nonempty (CertificateA (495 / 1000)) := by
  have h := certificateA_ALo
  have e : ((dataLo.an : ℝ) / dataLo.ad) = 495 / 1000 := by norm_num [dataLo]
  rwa [e] at h

theorem certificateA_hi : Nonempty (CertificateA (846 / 1000)) := by
  have h := certificateA_AHi
  have e : ((dataHi.an : ℝ) / dataHi.ad) = 846 / 1000 := by norm_num [dataHi]
  rwa [e] at h

/-- Theorems A and 1A for `α ∈ [1/2, 4/5]`. -/
theorem theoremA_half_four_fifths :
    ∀ α ∈ Icc (1 / 2 : ℝ) (4 / 5), TheoremA α ∧ ∃ κ, TheoremAUnequal α κ :=
  theoremA_on_range certificateA_half certificateA_four_fifths

/-- **Theorems A and 1A for `α ∈ [0.495, 0.846]`.** -/
theorem mainStatementA : MainStatementA :=
  mainStatementA_of_certificates certificateA_lo certificateA_hi

/-- `E_sq(α)` is the minimum of the energy for `α ∈ [0.495, 0.846]`. -/
theorem eSqA_is_attained : ∀ α ∈ Icc (495 / 1000 : ℝ) (846 / 1000),
    ∃ (ω : Module.Basis (Fin 2) ℝ ℂ) (u₁ u₂ : ℂ → ℂ), carea ω = (1 : ℕ) ∧ IsLLL u₁ ∧ IsLLL u₂ ∧
      QuasiPeriodic ω u₁ ∧ QuasiPeriodic ω u₂ ∧ mass ω u₁ = 1 ∧ mass ω u₂ = 1 ∧
      energyA α ω u₁ u₂ = eSqA α :=
  fun α hα => eSqA_attained (mainStatementA α hα).1

end SQ
