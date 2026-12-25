-- Copied from lennard-jones-crystallization/anc/lean/LJ/Reduction.lean (same authors' project);
-- only the namespace was changed.
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Reduction of the invertibility statement to a finite block

Abstract form of the Schur complement step: if the finite block `1 - P T P` has an inverse of
norm `≤ Λ`, the tail `(1 - P) T` has norm `≤ δ`, `‖T‖ ≤ κ` and `(1 + Λ (1 + κ)) δ < 1`, then
`1 - T` is bijective.  Here `P` is a projection such that `P` and `1 - P` are contractions
(coordinate truncation).
-/

namespace SQ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem bijective_one_sub_of_finite_block (T P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (hPc : ∀ x, ‖P x‖ ≤ ‖x‖) (hQc : ∀ x, ‖x - P x‖ ≤ ‖x‖)
    (V : E →L[ℝ] E) (hV1 : ∀ x, V x - P (T (P (V x))) = x) (hV2 : ∀ x, V (x - P (T (P x))) = x)
    {Λ δ κ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ‖V‖ ≤ Λ) (hδ : ∀ x, ‖T x - P (T x)‖ ≤ δ * ‖x‖)
    (hδ0 : 0 ≤ δ) (hκ : ‖T‖ ≤ κ) (hsmall : (1 + Λ * (1 + κ)) * δ < 1) :
    Function.Bijective (fun x => x - T x) := by
  have hκ0 : 0 ≤ κ := le_trans (norm_nonneg _) hκ
  -- the inverse of `A = 1 - P T`
  set W : E →L[ℝ] E := (1 - P) + V.comp (P + (P.comp T).comp (1 - P)) with hW
  have hWap : ∀ y, W y = (y - P y) + V (P y + P (T (y - P y))) := by
    intro y
    simp [hW]
  -- `V` preserves the range of `P`
  have hVP : ∀ y, P y = y → P (V y) = V y := by
    intro y hy
    have h := hV1 y
    have h2 : V y = y + P (T (P (V y))) := by
      conv_rhs => lhs; rw [← h]
      abel
    calc P (V y) = P (y + P (T (P (V y)))) := by rw [← h2]
      _ = y + P (T (P (V y))) := by rw [map_add, hy, hP]
      _ = V y := h2.symm
  have hPz : ∀ y, P (P y + P (T (y - P y))) = P y + P (T (y - P y)) := by
    intro y; rw [map_add, hP, hP]
  have hAW : ∀ y, W y - P (T (W y)) = y := by
    intro y
    set z := V (P y + P (T (y - P y))) with hz
    have hzP : P z = z := hVP _ (hPz y)
    have h1 : z - P (T (P z)) = P y + P (T (y - P y)) := hV1 _
    rw [hzP] at h1
    rw [hWap, ← hz, map_add, map_add]
    have h2 : (y - P y) + z - (P (T (y - P y)) + P (T z)) =
        (y - P y) + (z - P (T z)) - P (T (y - P y)) := by abel
    rw [h2, h1]; abel
  have hWA : ∀ x, W (x - P (T x)) = x := by
    intro x
    have h1 : (x - P (T x)) - P (x - P (T x)) = x - P x := by
      rw [map_sub, hP]; abel
    have h2 : P (x - P (T x)) = P x - P (T x) := by rw [map_sub, hP]
    rw [hWap, h1, h2]
    have h3 : P x - P (T x) + P (T (x - P x)) = P x - P (T (P (P x))) := by
      rw [hP, map_sub T, map_sub P]; abel
    rw [h3, hV2]; abel
  have hWn : ∀ y, ‖W y‖ ≤ (1 + Λ * (1 + κ)) * ‖y‖ := by
    intro y
    have h1 : ‖P (T (y - P y))‖ ≤ κ * ‖y‖ :=
      (hPc _).trans ((T.le_of_opNorm_le hκ _).trans (mul_le_mul_of_nonneg_left (hQc y) hκ0))
    have h3 : ‖V (P y + P (T (y - P y)))‖ ≤ Λ * (‖y‖ + κ * ‖y‖) :=
      (V.le_of_opNorm_le hΛ _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hPc y) h1)) hΛ0)
    rw [hWap]
    refine (norm_add_le _ _).trans ?_
    have h4 := hQc y
    linarith
  -- Neumann series
  set R : E →L[ℝ] E := W.comp (T - P.comp T) with hR
  have hRap : ∀ x, R x = W (T x - P (T x)) := fun x => by simp [hR]
  have hRn : ‖R‖ < 1 := by
    refine lt_of_le_of_lt (R.opNorm_le_bound (by positivity) (fun x => ?_)) hsmall
    rw [hRap, mul_assoc]
    exact (hWn _).trans (mul_le_mul_of_nonneg_left (hδ x) (by positivity))
  have hbij : Function.Bijective (1 - R : E →L[ℝ] E) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one hRn)
  -- `1 - T = A (1 - R)`
  have hfac : ∀ x, x - T x = (fun z => z - P (T z)) ((1 - R : E →L[ℝ] E) x) := by
    intro x
    have h1 : (1 - R : E →L[ℝ] E) x = x - W (T x - P (T x)) := by
      simp [hRap]
    have h2 := hAW (T x - P (T x))
    change x - T x = (1 - R : E →L[ℝ] E) x - P (T ((1 - R : E →L[ℝ] E) x))
    rw [h1, map_sub T, map_sub P]
    have h3 : x - W (T x - P (T x)) - (P (T x) - P (T (W (T x - P (T x))))) =
        x - P (T x) - (W (T x - P (T x)) - P (T (W (T x - P (T x))))) := by abel
    rw [h3, h2]; abel
  have hA : Function.Bijective (fun z => z - P (T z)) :=
    Function.bijective_iff_has_inverse.mpr ⟨W, hWA, hAW⟩
  have : (fun x => x - T x) = (fun z => z - P (T z)) ∘ (1 - R : E →L[ℝ] E) :=
    funext hfac
  rw [this]
  exact hA.comp hbij

end SQ
