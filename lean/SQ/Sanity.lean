import SQ.B.Main
import SQ.A.Theorems

/-!
# No junk values in the statements

Every `tsum` and integral occurring in the definitions of `SQ/Statement.lean` converges.
-/

open MeasureTheory Set
open scoped Real

namespace SQ

/-- The intralayer lattice sums of the regularised energy converge. -/
theorem summable_selfSum_term {t : ℝ} (ht : 0 < t) (B : Module.Basis (Fin 2) ℝ Plane)
    {n : ℕ} (x : Fin n → Plane) (i j : Fin n) :
    Summable (fun k : Fin 2 → ℤ =>
      if i = j ∧ k = 0 then 0 else coulomb t (‖x i - x j + latVec B k‖ ^ 2)) := by
  have h := AuxB.summable_coulomb ht le_rfl B (x i - x j)
  simp only [add_zero, ← latVec_eq_lvec] at h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h
  · split
    · exact le_rfl
    · exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · split
    · exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · exact le_rfl

/-- The interlayer lattice sums converge. -/
theorem summable_crossSum_term {t : ℝ} (ht : 0 < t) (d : ℝ) (B : Module.Basis (Fin 2) ℝ Plane)
    (x y : Plane) :
    Summable (fun k : Fin 2 → ℤ => coulomb t (‖x - y + latVec B k‖ ^ 2 + d ^ 2)) := by
  have h := AuxB.summable_coulomb ht (sq_nonneg d) B (x - y)
  simpa only [← latVec_eq_lvec] using h

/-- The background integral converges. -/
theorem integrable_background {t d : ℝ} (ht : 0 < t) (hd : d ≠ 0) :
    Integrable (fun v : Plane => coulomb t (‖v‖ ^ 2) + coulomb t (‖v‖ ^ 2 + d ^ 2)) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have h1 : ∀ c : ℝ, 0 ≤ c → Integrable (fun v : Plane =>
      VLt t (‖v‖ ^ 2 + c) + Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c)) := by
    intro c hc
    refine (integrable_VLt_plane ht hc).add ((integrable_VS_plane hc).bdd_mul (c := 1)
      (by fun_prop : Continuous fun v : Plane => Real.exp (-t * (‖v‖ ^ 2 + c))
        ).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ((h1 0 le_rfl).add (h1 _ hd2.le)).congr ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : Plane)] with v hv
  have hv' : 0 < ‖v‖ ^ 2 := by
    have := norm_pos_iff.mpr hv; positivity
  simp only [Pi.add_apply, add_zero]
  rw [← coulomb_split t hv', ← coulomb_split t (by positivity)]

/-- The lattice sum defining `E_sq(α)` converges. -/
theorem summable_eSqA_term (α : ℝ) :
    Summable (fun k : Fin 2 → ℤ => Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
      * (2 + 2 * α * (-1 : ℝ) ^ (k 0 + k 1))) := by
  refine ((summable_wz.mul_left 2).add (summable_wz_sign.mul_left (2 * α))).congr (fun k => ?_)
  unfold wz; ring

/-- The Fourier series defining `sqDensity` converges. -/
theorem summable_sqDensity_term (x : ℂ) :
    Summable (fun k : Fin 2 → ℤ => (-1 : ℂ) ^ (k 0 * k 1)
      * (Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) / 2) : ℂ)
      * Complex.exp (2 * π * Complex.I * ((k 0 : ℝ) * x.re + (k 1 : ℝ) * x.im : ℝ))) :=
  Torus.summable_sqTerm x

/-- The functions averaged over the cell are continuous. -/
theorem continuous_of_isLLL {u : ℂ → ℂ} (h : IsLLL u) : Continuous u := h.cont

end SQ
