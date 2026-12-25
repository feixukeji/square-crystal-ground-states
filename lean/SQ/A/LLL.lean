import SQ.Statement
import SQ.A.Heisenberg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lowest Landau level on a torus

Magnetic translations, the space `V χ` of quasi-periodic LLL functions, its inner product, the
bound `dim V χ ≤ N`, and the Heisenberg representation of level `N` on it.
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

namespace SQ

/-- `a × b = Im(ā b)`. -/
noncomputable def crs (a b : ℂ) : ℝ := (conj a * b).im

lemma crs_add_left (a b c : ℂ) : crs (a + b) c = crs a c + crs b c := by
  simp [crs, add_mul] <;> ring
lemma crs_add_right (a b c : ℂ) : crs a (b + c) = crs a b + crs a c := by
  simp [crs, mul_add] <;> ring
lemma crs_antisymm (a b : ℂ) : crs b a = -crs a b := by
  simp [crs, Complex.mul_im] <;> ring

lemma magTrans_apply (a : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    magTrans a u z = Complex.exp (π * Complex.I * (crs a z : ℂ)) * u (z - a) := rfl

lemma norm_magTrans (a : ℂ) (u : ℂ → ℂ) (z : ℂ) : ‖magTrans a u z‖ = ‖u (z - a)‖ := by
  rw [magTrans_apply, norm_mul,
    show (π : ℂ) * Complex.I * (crs a z : ℂ) = ((π * crs a z : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma magTrans_magTrans (a b : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    magTrans a (magTrans b u) z =
      Complex.exp (π * Complex.I * (crs a b : ℂ)) * magTrans (a + b) u z := by
  simp only [magTrans_apply]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
    show z - a - b = z - (a + b) by abel]
  congr 2
  have h : crs b (z - a) = crs b z + crs a b := by
    have e : crs b (z - a) = crs b z - crs b a := by simp [crs, mul_sub] <;> ring
    rw [e, crs_antisymm a b]; ring
  rw [h, crs_add_left]
  push_cast
  ring

lemma magTrans_add (a : ℂ) (u v : ℂ → ℂ) : magTrans a (u + v) = magTrans a u + magTrans a v := by
  funext z; simp only [magTrans_apply, Pi.add_apply]; ring

lemma magTrans_smul (a c : ℂ) (u : ℂ → ℂ) : magTrans a (c • u) = c • magTrans a u := by
  funext z; simp only [magTrans_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma magTrans_zero_left (u : ℂ → ℂ) : magTrans 0 u = u := by
  funext z; simp [magTrans_apply, crs]

/-- The entire function `f = u e^{π|z|²/2}`. -/
noncomputable def hf (u : ℂ → ℂ) (z : ℂ) : ℂ := u z * (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ)

lemma eq_hf (u : ℂ → ℂ) (z : ℂ) : u z = hf u z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) := by
  unfold hf
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, mul_one]

lemma IsLLL.cont {u : ℂ → ℂ} (h : IsLLL u) : Continuous u := by
  have h1 : Continuous (hf u) := Differentiable.continuous (𝕜 := ℂ) (f := hf u) h
  have h2 : u = fun z => hf u z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) := funext (eq_hf u)
  rw [h2]
  exact h1.mul (by fun_prop)

lemma norm_sq_sub (z a : ℂ) : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj a * z).re + ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
    mul_comm (conj a) z]
  ring

lemma hf_magTrans (a : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    hf (magTrans a u) z = hf u (z - a) *
      Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2) := by
  have e : (π : ℂ) * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2 =
      π * Complex.I * (crs a z : ℂ) + (π * ‖z‖ ^ 2 / 2 : ℝ) - (π * ‖z - a‖ ^ 2 / 2 : ℝ) := by
    have h := Complex.re_add_im (conj a * z)
    have h2 := norm_sq_sub z a
    have h3 : ((‖z - a‖ : ℂ)) ^ 2 =
        (‖z‖ : ℂ) ^ 2 - 2 * ((conj a * z).re : ℂ) + (‖a‖ : ℂ) ^ 2 := by
      exact_mod_cast h2
    unfold crs
    push_cast
    rw [h3]
    linear_combination -(π : ℂ) * h
  unfold hf
  rw [magTrans_apply, e, Complex.ofReal_exp, Complex.ofReal_exp, Complex.exp_sub,
    Complex.exp_add]
  have h0 : Complex.exp ((π * ‖z - a‖ ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp

lemma isLLL_magTrans (a : ℂ) {u : ℂ → ℂ} (h : IsLLL u) : IsLLL (magTrans a u) := by
  have h1 : Differentiable ℂ (hf u) := h
  have e : hf (magTrans a u) = fun z => hf u (z - a) *
      Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2) := funext (hf_magTrans a u)
  change Differentiable ℂ (hf (magTrans a u))
  rw [e]
  exact (h1.comp (differentiable_id.sub_const a)).mul
    (((differentiable_id.const_mul _).sub_const _).cexp)

lemma isLLL_add {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) : IsLLL (u + v) := by
  have e : hf (u + v) = hf u + hf v := by funext z; simp [hf, add_mul]
  change Differentiable ℂ (hf (u + v))
  rw [e]; exact Differentiable.add hu hv

lemma isLLL_smul (c : ℂ) {u : ℂ → ℂ} (hu : IsLLL u) : IsLLL (c • u) := by
  have e : hf (c • u) = c • hf u := by funext z; simp [hf, mul_assoc]
  change Differentiable ℂ (hf (c • u))
  rw [e]; exact Differentiable.const_smul hu c

lemma isLLL_zero : IsLLL (0 : ℂ → ℂ) := by
  have e : hf (0 : ℂ → ℂ) = fun _ => 0 := by funext z; simp [hf]
  change Differentiable ℂ (hf 0)
  rw [e]; exact differentiable_const 0

/-! ### Oriented lattices -/

/-- A positively oriented period lattice of area `N`. -/
structure Torus where
  ω : Module.Basis (Fin 2) ℝ ℂ
  N : ℕ
  N_pos : 0 < N
  area : crs (ω 0) (ω 1) = N

namespace Torus

variable (T : Torus)

noncomputable def lat (k : Fin 2 → ℤ) : ℂ := clat T.ω k
/-- `a_k = λ_k / N`. -/
noncomputable def ak (k : Fin 2 → ℤ) : ℂ := T.lat k / T.N

lemma N_ne : (T.N : ℂ) ≠ 0 := by exact_mod_cast T.N_pos.ne'
lemma N_neR : (T.N : ℝ) ≠ 0 := by exact_mod_cast T.N_pos.ne'

lemma lat_add (k l : Fin 2 → ℤ) : T.lat (k + l) = T.lat k + T.lat l := by
  simp [lat, clat]; ring
lemma lat_zero : T.lat 0 = 0 := by simp [lat, clat]
lemma lat_neg (k : Fin 2 → ℤ) : T.lat (-k) = -T.lat k := by simp [lat, clat]; ring
lemma lat_zsmul (c : ℤ) (k : Fin 2 → ℤ) : T.lat (c • k) = c * T.lat k := by
  simp [lat, clat]; ring

lemma ak_add (k l : Fin 2 → ℤ) : T.ak (k + l) = T.ak k + T.ak l := by
  simp [ak, lat_add, add_div]
lemma ak_zero : T.ak 0 = 0 := by simp [ak, lat_zero]
lemma ak_smul_N (m : Fin 2 → ℤ) : T.ak ((T.N : ℤ) • m) = T.lat m := by
  have := T.N_ne
  rw [ak, lat_zsmul]
  push_cast
  field_simp

lemma crs_omega : crs (T.ω 1) (T.ω 0) = -T.N := by rw [crs_antisymm, T.area]

lemma crs_self (a : ℂ) : crs a a = 0 := by simp [crs, Complex.mul_im]; ring

lemma crs_comb (x y p q : ℝ) (a b : ℂ) :
    crs ((x : ℂ) * a + (y : ℂ) * b) ((p : ℂ) * a + (q : ℂ) * b) = (x * q - y * p) * crs a b := by
  simp [crs, Complex.mul_im, Complex.mul_re]
  ring

lemma crs_lat (k l : Fin 2 → ℤ) : crs (T.lat k) (T.lat l) = T.N * det2 k l := by
  have h := crs_comb (k 0) (k 1) (l 0) (l 1) (T.ω 0) (T.ω 1)
  simp only [Complex.ofReal_intCast] at h
  unfold lat clat
  rw [h, T.area, det2]
  push_cast
  ring

lemma crs_div_nat (a b : ℂ) (n m : ℕ) : crs (a / n) (b / m) = crs a b / (n * m) := by
  unfold crs
  rw [map_div₀, Complex.conj_natCast, div_mul_div_comm,
    show (n : ℂ) * (m : ℂ) = ((n * m : ℕ) : ℂ) by push_cast; ring]
  rw [Complex.div_natCast_im]
  push_cast
  ring

lemma crs_ak (k l : Fin 2 → ℤ) : crs (T.ak k) (T.ak l) = det2 k l / T.N := by
  have := T.N_neR
  unfold ak
  rw [crs_div_nat, T.crs_lat]
  field_simp

lemma crs_lat_ak (m k : Fin 2 → ℤ) : crs (T.lat m) (T.ak k) = det2 m k := by
  have := T.N_neR
  have h := crs_div_nat (T.lat m) (T.lat k) 1 T.N
  simp only [Nat.cast_one, div_one, one_mul] at h
  unfold ak
  rw [h, T.crs_lat]
  field_simp

/-- `cr(a_k, s ω₀ + t ω₁) = k₀ t - k₁ s`. -/
lemma crs_ak_point (k : Fin 2 → ℤ) (s t : ℝ) :
    crs (T.ak k) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) = (k 0 : ℝ) * t - (k 1 : ℝ) * s := by
  have h1 : T.ak k = (((k 0 : ℝ) / T.N : ℝ) : ℂ) * T.ω 0 + (((k 1 : ℝ) / T.N : ℝ) : ℂ) * T.ω 1 := by
    unfold ak lat clat
    push_cast
    ring
  have := T.N_neR
  rw [h1, crs_comb, T.area]
  field_simp

/-! ### The space of quasi-periodic functions -/

/-- LLL functions with boundary phases `χ`. -/
def V (χ : (Fin 2 → ℤ) → ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | IsLLL u ∧ ∀ k, magTrans (T.lat k) u = χ k • u}
  zero_mem' := ⟨isLLL_zero, fun k => by
    funext z; simp [magTrans_apply]⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨isLLL_add hu.1 hv.1, fun k => ?_⟩
    rw [magTrans_add, hu.2, hv.2, smul_add]
  smul_mem' := by
    intro c u hu
    refine ⟨isLLL_smul c hu.1, fun k => ?_⟩
    rw [magTrans_smul, hu.2, smul_comm]

variable {T}
variable {χ : (Fin 2 → ℤ) → ℂ}

lemma V_continuous (u : T.V χ) : Continuous (u : ℂ → ℂ) := IsLLL.cont u.2.1

lemma V_norm_periodic (hχ : ∀ k, ‖χ k‖ = 1) (u : T.V χ) (k : Fin 2 → ℤ) (z : ℂ) :
    ‖(u : ℂ → ℂ) (z - T.lat k)‖ = ‖(u : ℂ → ℂ) z‖ := by
  have h := congrFun (u.2.2 k) z
  have h1 := congrArg (fun w => ‖w‖) h
  simp only [norm_magTrans, Pi.smul_apply, smul_eq_mul, norm_mul, hχ, one_mul] at h1
  exact h1

lemma V_shift (u : T.V χ) (k : Fin 2 → ℤ) (z : ℂ) :
    (u : ℂ → ℂ) (z - T.lat k) =
      χ k * Complex.exp (-(π * Complex.I * (crs (T.lat k) z : ℂ))) * (u : ℂ → ℂ) z := by
  have h := congrFun (u.2.2 k) z
  rw [magTrans_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [mul_assoc, mul_comm (Complex.exp _) ((u : ℂ → ℂ) z), ← mul_assoc, ← h, Complex.exp_neg]
  have h0 : Complex.exp (π * Complex.I * (crs (T.lat k) z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Products `ū v` of elements of `V χ` are periodic. -/
lemma V_periodic (hχ : ∀ k, ‖χ k‖ = 1) (u v : T.V χ) (k : Fin 2 → ℤ) (z : ℂ) :
    conj ((u : ℂ → ℂ) (z - T.lat k)) * (v : ℂ → ℂ) (z - T.lat k) =
      conj ((u : ℂ → ℂ) z) * (v : ℂ → ℂ) z := by
  rw [V_shift u, V_shift v]
  set e := Complex.exp (-(π * Complex.I * (crs (T.lat k) z : ℂ))) with he
  have h1 : conj e * e = 1 := by
    have h : ‖e‖ = 1 := by
      rw [he, show -(π * Complex.I * (crs (T.lat k) z : ℂ)) =
        ((-(π * crs (T.lat k) z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [mul_comm, Complex.mul_conj', h]; simp
  have h2 : conj (χ k) * χ k = 1 := by
    rw [mul_comm, Complex.mul_conj', hχ]; simp
  simp only [map_mul]
  linear_combination (conj ((u : ℂ → ℂ) z) * (v : ℂ → ℂ) z * (conj e * e)) * h2
    + (conj ((u : ℂ → ℂ) z) * (v : ℂ → ℂ) z) * h1

/-! ### Cell averages -/

variable (T) in
/-- Average over the fundamental cell. -/
noncomputable def avg (F : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)

lemma avg_ofReal (F : ℂ → ℝ) : T.avg (fun z => (F z : ℂ)) = (cellAvg T.ω F : ℂ) := by
  unfold avg cellAvg
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only
  rw [intervalIntegral.integral_ofReal]

lemma continuous_inner_int {F : ℂ → ℂ} (hF : Continuous F) :
    Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..1, F ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact hF.comp (by fun_prop)

lemma avg_add {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    T.avg (fun z => F z + G z) = T.avg F + T.avg G := by
  unfold avg
  rw [← intervalIntegral.integral_add ((continuous_inner_int hF).intervalIntegrable _ _)
    ((continuous_inner_int hG).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  exact intervalIntegral.integral_add ((hF.comp (by fun_prop)).intervalIntegrable _ _)
    ((hG.comp (by fun_prop)).intervalIntegrable _ _)

lemma avg_const_mul (c : ℂ) (F : ℂ → ℂ) : T.avg (fun z => c * F z) = c * T.avg F := by
  unfold avg
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  exact intervalIntegral.integral_const_mul _ _

lemma avg_conj (F : ℂ → ℂ) : T.avg (fun z => conj (F z)) = conj (T.avg F) := by
  unfold avg
  have h : ∀ f : ℝ → ℂ, ∫ t in (0 : ℝ)..1, conj (f t) = conj (∫ t in (0 : ℝ)..1, f t) := by
    intro f
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact integral_conj
  rw [← h]
  exact intervalIntegral.integral_congr (fun s _ => h _)

/-- The point `z` in lattice coordinates. -/
lemma coords (c : ℂ) : ∃ α β : ℝ, c = (α : ℂ) * T.ω 0 + (β : ℂ) * T.ω 1 := by
  refine ⟨T.ω.repr c 0, T.ω.repr c 1, ?_⟩
  have h := T.ω.sum_repr c
  rw [Fin.sum_univ_two, Complex.real_smul, Complex.real_smul] at h
  exact h.symm

/-- Translation invariance of the average of a periodic function. -/
lemma avg_translate {F : ℂ → ℂ} (hper : ∀ k z, F (z - T.lat k) = F z) (c : ℂ) :
    T.avg (fun z => F (z + c)) = T.avg F := by
  obtain ⟨α, β, rfl⟩ := T.coords c
  have hp0 : ∀ z, F (z + T.ω 0) = F z := by
    intro z
    have h := hper (-![1, 0]) z
    have e : T.lat (-![1, 0]) = -T.ω 0 := by rw [lat_neg]; simp [lat, clat]
    rwa [e, sub_neg_eq_add] at h
  have hp1 : ∀ z, F (z + T.ω 1) = F z := by
    intro z
    have h := hper (-![0, 1]) z
    have e : T.lat (-![0, 1]) = -T.ω 1 := by rw [lat_neg]; simp [lat, clat]
    rwa [e, sub_neg_eq_add] at h
  set G : ℝ → ℝ → ℂ := fun s t => F ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) with hG
  have hGs : ∀ t, Function.Periodic (fun s => G s t) 1 := by
    intro t s
    simp only [hG]
    rw [← hp0 ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)]
    congr 1; push_cast; ring
  have hGt : ∀ s, Function.Periodic (G s) 1 := by
    intro s t
    simp only [hG]
    rw [← hp1 ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)]
    congr 1; push_cast; ring
  have shift : ∀ (f : ℝ → ℂ), Function.Periodic f 1 → ∀ a : ℝ,
      ∫ x in (0 : ℝ)..1, f (x + a) = ∫ x in (0 : ℝ)..1, f x := by
    intro f hf a
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 a]
    have h := hf.intervalIntegral_add_eq a 0
    rwa [zero_add] at h
  have e : ∀ s t : ℝ, F ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1 +
      ((α : ℂ) * T.ω 0 + (β : ℂ) * T.ω 1)) = G (s + α) (t + β) := by
    intro s t
    simp only [hG]
    congr 1; push_cast; ring
  unfold avg
  simp only [e]
  have h1 : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, G (s + α) (t + β) =
      ∫ t in (0 : ℝ)..1, G (s + α) t := fun s => shift _ (hGt _) β
  simp only [h1]
  refine shift (fun s => ∫ t in (0 : ℝ)..1, G s t) (fun s => ?_) α
  exact intervalIntegral.integral_congr (fun t _ => hGs t s)

/-! ### Inner product -/

lemma continuous_prod (u v : T.V χ) :
    Continuous (fun z => conj ((u : ℂ → ℂ) z) * (v : ℂ → ℂ) z) :=
  (Complex.continuous_conj.comp (V_continuous u)).mul (V_continuous v)

lemma avg_normSq_eq_zero (hχ : ∀ k, ‖χ k‖ = 1) (u : T.V χ)
    (h : cellAvg T.ω (fun z => ‖(u : ℂ → ℂ) z‖ ^ 2) = 0) : u = 0 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ,
      G = fun (s t : ℝ) => ‖(u : ℂ → ℂ) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)‖ ^ 2 := ⟨_, rfl⟩
  have hc : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * T.ω 0 + (p.2 : ℂ) * T.ω 1) := by fun_prop
    have e : Function.uncurry G = fun p : ℝ × ℝ =>
        ‖(u : ℂ → ℂ) ((p.1 : ℂ) * T.ω 0 + (p.2 : ℂ) * T.ω 1)‖ ^ 2 := by
      rw [hG]; rfl
    rw [e]
    exact ((V_continuous u).comp h1).norm.pow 2
  have h' : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G s t = 0 := by
    rw [hG]; exact h
  have G0 : ∀ s t, 0 ≤ G s t := fun s t => by rw [hG]; exact sq_nonneg _
  have hI : Continuous (fun s => ∫ t in (0 : ℝ)..1, G s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have zero_of : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → ∫ x in (0 : ℝ)..1, f x = 0 →
      ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
    intro f hf h0 hint x hx
    by_contra hne
    have hpos : 0 < ∫ x in (0 : ℝ)..1, f x :=
      intervalIntegral.integral_pos zero_lt_one hf.continuousOn (fun y _ => h0 y)
        ⟨x, hx, lt_of_le_of_ne (h0 x) (Ne.symm hne)⟩
    rw [hint] at hpos
    exact lt_irrefl _ hpos
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, G s t = 0 :=
    zero_of _ hI (fun s => intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => G0 s t)) h'
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G s t = 0 := fun s hs =>
    zero_of (G s) (hc.comp (Continuous.prodMk_right s)) (G0 s) (h1 s hs)
  refine Subtype.ext (funext fun z => ?_)
  obtain ⟨α, β, hz⟩ := T.coords z
  have hred : ‖(u : ℂ → ℂ) z‖ = ‖(u : ℂ → ℂ) (((Int.fract α : ℝ) : ℂ) * T.ω 0 +
      ((Int.fract β : ℝ) : ℂ) * T.ω 1)‖ := by
    have h := V_norm_periodic hχ u ![⌊α⌋, ⌊β⌋] z
    have e : z - T.lat ![⌊α⌋, ⌊β⌋] = ((Int.fract α : ℝ) : ℂ) * T.ω 0 + ((Int.fract β : ℝ) : ℂ) * T.ω 1 := by
      rw [hz]
      simp only [lat, clat, Matrix.cons_val_zero, Matrix.cons_val_one, Int.fract]
      push_cast; ring
    rw [e] at h
    exact h.symm
  have h3 := h2 (Int.fract α) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (Int.fract β) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [hG] at h3
  have h4 := pow_eq_zero_iff two_ne_zero |>.mp h3
  rw [← hred] at h4
  exact norm_eq_zero.mp h4

/-- The inner product `⨍ ū v`. -/
noncomputable def core (hχ : ∀ k, ‖χ k‖ = 1) : InnerProductSpace.Core ℂ (T.V χ) where
  inner u v := T.avg (fun z => conj ((u : ℂ → ℂ) z) * (v : ℂ → ℂ) z)
  conj_inner_symm u v := by
    rw [← avg_conj]
    congr 1; funext z
    rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg u := by
    have e : (fun z => conj ((u : ℂ → ℂ) z) * (u : ℂ → ℂ) z) =
        fun z => ((‖(u : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [mul_comm, Complex.mul_conj']; push_cast; rfl
    rw [e, avg_ofReal]
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun s _ => intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _))
  add_left u v w := by
    rw [← avg_add (continuous_prod u w) (continuous_prod v w)]
    congr 1; funext z
    simp [add_mul]
  smul_left u v r := by
    rw [← avg_const_mul]
    congr 1; funext z
    simp [mul_assoc]
  definite u h := by
    refine avg_normSq_eq_zero hχ u ?_
    have e : (fun z => conj ((u : ℂ → ℂ) z) * (u : ℂ → ℂ) z) =
        fun z => ((‖(u : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [mul_comm, Complex.mul_conj']; push_cast; rfl
    rw [e, avg_ofReal] at h
    exact_mod_cast h

/-! ### Finite dimension -/

/-- Coefficients of a 1-periodic entire function do not depend on the height of the line. -/
lemma integral_line_eq {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hper : Function.Periodic G 1)
    (y : ℝ) : ∫ x in (0 : ℝ)..1, G ((x : ℂ) + y * Complex.I) = ∫ x in (0 : ℝ)..1, G x := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G 0 (1 + y * Complex.I)
    hG.differentiableOn
  have e1 : (0 : ℂ).re = 0 := rfl
  have e2 : (0 : ℂ).im = 0 := rfl
  have e3 : (1 + (y : ℂ) * Complex.I).re = 1 := by simp
  have e4 : (1 + (y : ℂ) * Complex.I).im = y := by simp
  rw [e1, e2, e3, e4] at h
  have e5 : (∫ t : ℝ in (0 : ℝ)..y, G ((1 : ℝ) + t * Complex.I)) =
      ∫ t : ℝ in (0 : ℝ)..y, G ((0 : ℝ) + t * Complex.I) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add]
    rw [add_comm]; exact hper _
  rw [e5, add_sub_cancel_right, sub_eq_zero] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  exact h.symm

/-- **`dim V χ ≤ N`.** -/
theorem finrank_V_le (hχ : ∀ k, ‖χ k‖ = 1) :
    FiniteDimensional ℂ (T.V χ) ∧ Module.finrank ℂ (T.V χ) ≤ T.N := by
  set w0 := T.ω 0 with hw0
  set w1 := T.ω 1 with hw1
  have hw00 : w0 ≠ 0 := by
    intro h
    have := T.area
    rw [← hw0, h] at this
    simp [crs] at this
    exact T.N_neR this.symm
  set τ : ℂ := w1 / w0 with hτ
  set θ0 : ℝ := Complex.arg (χ ![1, 0]) with hθ0
  have hχ0 : Complex.exp (θ0 * Complex.I) = χ ![1, 0] := by
    have h := Complex.norm_mul_exp_arg_mul_I (χ ![1, 0])
    rwa [hχ, Complex.ofReal_one, one_mul] at h
  -- the periodic entire function attached to `u`
  set Fu : (ℂ → ℂ) → ℂ → ℂ := fun u w => hf u (w * w0) *
    Complex.exp (-(π * (‖w0‖ : ℂ) ^ 2 * w ^ 2 / 2) + θ0 * Complex.I * w) with hFu
  have hF : ∀ u : T.V χ, Differentiable ℂ (Fu u) := by
    intro u
    have h1 : Differentiable ℂ (hf u) := u.2.1
    exact (h1.comp (differentiable_id.mul_const w0)).mul (Differentiable.cexp (by fun_prop))
  have shift_hf : ∀ (u : T.V χ) (k : Fin 2 → ℤ) (z : ℂ), hf u (z - T.lat k) =
      χ k * hf u z * Complex.exp (-(π * conj (T.lat k) * z) + π * (‖T.lat k‖ : ℂ) ^ 2 / 2) := by
    intro u k z
    have h := hf_magTrans (T.lat k) u z
    rw [u.2.2 k] at h
    have e : hf (χ k • (u : ℂ → ℂ)) z = χ k * hf u z := by simp [hf, mul_assoc]
    rw [e] at h
    rw [h, mul_assoc, ← Complex.exp_add]
    have : π * conj (T.lat k) * z - π * (‖T.lat k‖ : ℂ) ^ 2 / 2 +
        (-(π * conj (T.lat k) * z) + π * (‖T.lat k‖ : ℂ) ^ 2 / 2) = 0 := by ring
    rw [this, Complex.exp_zero, mul_one]
  have hlat0 : T.lat ![1, 0] = w0 := by simp [lat, clat, hw0]
  have hlat1 : T.lat ![0, 1] = w1 := by simp [lat, clat, hw1]
  have hconj : ∀ w : ℂ, conj w * w = (‖w‖ : ℂ) ^ 2 := by
    intro w; rw [mul_comm, Complex.mul_conj']
  have per1 : ∀ u : T.V χ, Function.Periodic (Fu u) 1 := by
    intro u w
    have h := shift_hf u ![1, 0] ((w + 1) * w0)
    rw [hlat0, show (w + 1) * w0 - w0 = w * w0 by ring] at h
    have key : Fu u w = Fu u (w + 1) * (χ ![1, 0] * Complex.exp (-(θ0 * Complex.I))) := by
      simp only [hFu]
      rw [h]
      have e : Complex.exp (-(π * conj w0 * ((w + 1) * w0)) + π * (‖w0‖ : ℂ) ^ 2 / 2) *
          Complex.exp (-(π * (‖w0‖ : ℂ) ^ 2 * w ^ 2 / 2) + θ0 * Complex.I * w) =
          Complex.exp (-(π * (‖w0‖ : ℂ) ^ 2 * (w + 1) ^ 2 / 2) + θ0 * Complex.I * (w + 1)) *
            Complex.exp (-(θ0 * Complex.I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [← hconj w0]; ring
      linear_combination (χ ![1, 0] * hf u ((w + 1) * w0)) * e
    have h1 : χ ![1, 0] * Complex.exp (-(θ0 * Complex.I)) = 1 := by
      rw [← hχ0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, mul_one] at key
    exact key.symm
  set C : ℂ := χ ![0, 1] * Complex.exp (π * (‖w1‖ : ℂ) ^ 2 / 2
    - π * (‖w0‖ : ℂ) ^ 2 * τ ^ 2 / 2 - θ0 * Complex.I * τ) with hC
  have hC0 : C ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (Complex.exp_ne_zero _)
    have := hχ ![0, 1]
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hcross : conj w0 * w1 - w0 * conj w1 = 2 * Complex.I * (T.N : ℂ) := by
    have h := Complex.sub_conj (conj w0 * w1)
    rw [map_mul, Complex.conj_conj] at h
    have e : (conj w0 * w1).im = (T.N : ℝ) := T.area
    rw [h, e]
    push_cast; ring
  have per2 : ∀ (u : T.V χ) w, Fu u (w - τ) = C * Complex.exp (2 * π * Complex.I * T.N * w) *
      Fu u w := by
    intro u w
    have h := shift_hf u ![0, 1] (w * w0)
    have hτw : τ * w0 = w1 := by rw [hτ, div_mul_cancel₀ _ hw00]
    rw [hlat1, show w * w0 - w1 = (w - τ) * w0 by rw [sub_mul, hτw]] at h
    simp only [hFu, hC]
    rw [h]
    have e : Complex.exp (-(π * conj w1 * (w * w0)) + π * (‖w1‖ : ℂ) ^ 2 / 2) *
        Complex.exp (-(π * (‖w0‖ : ℂ) ^ 2 * (w - τ) ^ 2 / 2) + θ0 * Complex.I * (w - τ)) =
        Complex.exp (π * (‖w1‖ : ℂ) ^ 2 / 2 - π * (‖w0‖ : ℂ) ^ 2 * τ ^ 2 / 2 - θ0 * Complex.I * τ)
          * Complex.exp (2 * π * Complex.I * T.N * w)
          * Complex.exp (-(π * (‖w0‖ : ℂ) ^ 2 * w ^ 2 / 2) + θ0 * Complex.I * w) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hn : (‖w0‖ : ℂ) ^ 2 * τ = conj w0 * w1 := by
        rw [← hconj w0, mul_assoc, mul_comm w0, hτw]
      linear_combination (π * w) * hn + (π * w) * hcross
    linear_combination (χ ![0, 1] * hf u (w * w0)) * e
  -- Fourier coefficients
  set G : (ℂ → ℂ) → ℤ → ℂ → ℂ := fun u n w => Fu u w * Complex.exp (-(2 * π * Complex.I * n * w))
    with hG
  set a : (ℂ → ℂ) → ℤ → ℂ := fun u n => ∫ x in (0 : ℝ)..1, G u n x with ha
  have hGd : ∀ (u : T.V χ) n, Differentiable ℂ (G u n) := fun u n =>
    (hF u).mul (Differentiable.cexp (by fun_prop))
  have hGp : ∀ (u : T.V χ) n, Function.Periodic (G u n) 1 := by
    intro u n w
    simp only [hG]
    rw [per1 u w]
    congr 1
    rw [show -(2 * π * Complex.I * n * (w + 1)) =
      -(2 * π * Complex.I * n * w) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have rec_a : ∀ (u : T.V χ) (n : ℤ), a u n =
      C * Complex.exp (2 * π * Complex.I * n * τ) * a u (n - T.N) := by
    intro u n
    have h1 : a u n = ∫ x in (0 : ℝ)..1, G u n ((x : ℂ) - τ) := by
      have h2 := integral_line_eq (hGd u n) (hGp u n) (-τ.im)
      have h3 : ∫ x in (0 : ℝ)..1, G u n ((x : ℂ) - τ) =
          ∫ x in (0 : ℝ)..1, G u n ((x : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I) := by
        have hp : Function.Periodic
            (fun x : ℝ => G u n ((x : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I)) 1 := by
          intro x
          simp only
          rw [show ((x + 1 : ℝ) : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I =
            ((x : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I) + 1 by push_cast; ring]
          exact hGp u n _
        have e : ∀ x : ℝ, G u n ((x : ℂ) - τ) =
            (fun x : ℝ => G u n ((x : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I)) (x + (-τ.re)) := by
          intro x
          simp only
          congr 1
          have h := Complex.re_add_im τ
          push_cast
          linear_combination h
        simp only [e]
        rw [intervalIntegral.integral_comp_add_right
          (fun x : ℝ => G u n ((x : ℂ) + ((-τ.im : ℝ) : ℂ) * Complex.I)), zero_add, add_comm 1]
        have h := hp.intervalIntegral_add_eq (-τ.re) 0
        rwa [zero_add] at h
      rw [h3, h2]
    rw [h1, ha]
    simp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [hG]
    rw [per2 u x]
    have e : Complex.exp (2 * π * Complex.I * T.N * x) *
        Complex.exp (-(2 * π * Complex.I * n * ((x : ℂ) - τ))) =
        Complex.exp (2 * π * Complex.I * n * τ) *
          Complex.exp (-(2 * π * Complex.I * ((n - T.N : ℤ) : ℂ) * x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination (C * Fu u x) * e
  -- the linear map to the first `N` coefficients
  have hcont : ∀ (u : T.V χ) n, Continuous (fun x : ℝ => G u n x) := fun u n =>
    (hGd u n).continuous.comp Complex.continuous_ofReal
  have Gadd : ∀ (u v : ℂ → ℂ) n w, G (u + v) n w = G u n w + G v n w := by
    intro u v n w
    simp only [hG, hFu, hf, Pi.add_apply]; ring
  have Gsmul : ∀ (c : ℂ) (u : ℂ → ℂ) n w, G (c • u) n w = c * G u n w := by
    intro c u n w
    simp only [hG, hFu, hf, Pi.smul_apply, smul_eq_mul]; ring
  let Φ : T.V χ →ₗ[ℂ] (Fin T.N → ℂ) :=
    { toFun := fun u i => a u (i : ℕ)
      map_add' := by
        intro u v
        funext i
        simp only [ha, Pi.add_apply, Submodule.coe_add, Gadd]
        exact intervalIntegral.integral_add ((hcont u _).intervalIntegrable _ _)
          ((hcont v _).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        funext i
        simp only [ha, Pi.smul_apply, Submodule.coe_smul, Gsmul, RingHom.id_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul _ _ }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : ∀ i : ℕ, i < T.N → a u i = 0 := fun i hi => congrFun hu ⟨i, hi⟩
    have hall : ∀ n : ℤ, a u n = 0 := by
      have hN : (0 : ℤ) < T.N := by exact_mod_cast T.N_pos
      have step : ∀ n : ℤ, a u n = 0 ↔ a u (n - T.N) = 0 := by
        intro n
        rw [rec_a u n, mul_eq_zero, or_iff_right (mul_ne_zero hC0 (Complex.exp_ne_zero _))]
      have per : ∀ (q r : ℤ), a u (r + q * T.N) = 0 ↔ a u r = 0 := by
        intro q r
        induction q using Int.induction_on with
        | zero => rw [zero_mul, add_zero]
        | succ k ih =>
          rw [step, show r + ((k : ℤ) + 1) * T.N - T.N = r + k * T.N by ring, ih]
        | pred k ih =>
          rw [← ih, step (r + -(k : ℤ) * T.N),
            show r + -(k : ℤ) * T.N - T.N = r + (-(k : ℤ) - 1) * T.N by ring]
      intro n
      have h1 := Int.emod_nonneg n hN.ne'
      have h2 := Int.emod_lt_of_pos n hN
      have h3 : n = n % T.N + (n / T.N) * T.N := (Int.emod_add_ediv_mul n T.N).symm
      rw [h3, per]
      have h4 := h0 (n % (T.N : ℤ)).toNat (by omega)
      rwa [Int.toNat_of_nonneg h1] at h4
    -- a periodic function with vanishing Fourier coefficients vanishes
    have hp : Function.Periodic (fun x : ℝ => Fu u x) 1 := by
      intro x
      simp only
      rw [Complex.ofReal_add, Complex.ofReal_one]
      exact per1 u x
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    set f : AddCircle (1 : ℝ) → ℂ := hp.lift with hfdef
    have hfc : Continuous f := by
      refine continuous_coinduced_dom.mpr ?_
      exact (hF u).continuous.comp Complex.continuous_ofReal
    set g : C(AddCircle (1 : ℝ), ℂ) := ⟨f, hfc⟩ with hg
    have hcoef : ∀ n : ℤ, fourierCoeff g n = 0 := by
      intro n
      rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add, ← hall n]
      simp only [one_div, inv_one, one_smul, ha]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [hG]
      have h1 : g (x : AddCircle (1 : ℝ)) = Fu u x := by
        simp [hg, hfdef]
      rw [h1, fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 2
      push_cast; ring
    have hs : Summable (fourierCoeff g) := by
      rw [funext hcoef]; exact summable_zero
    have hg0 : ∀ x, g x = 0 := by
      intro x
      have h := has_pointwise_sum_fourier_series_of_summable hs x
      have h2 : (fun i => fourierCoeff g i • fourier i x) = fun _ => 0 := by
        funext i; rw [hcoef, zero_smul]
      rw [h2] at h
      exact h.unique hasSum_zero
    have hFR : ∀ x : ℝ, Fu u x = 0 := by
      intro x
      have := hg0 (x : AddCircle (1 : ℝ))
      simpa [hg, hfdef] using this
    have hF0 : Fu u = 0 := by
      have han : AnalyticOnNhd ℂ (Fu u) univ := fun z _ => (hF u).analyticAt z
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Fu u z = 0 := by
        have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact tendsto_nhdsWithin_of_tendsto_nhds
              (by simpa using Complex.continuous_ofReal.tendsto (0 : ℝ))
          · filter_upwards [self_mem_nhdsWithin] with x hx
            simpa using hx
        exact h1.frequently (Frequently.of_forall hFR)
      have h := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ 0) hfreq
      funext z; exact h (mem_univ z)
    refine Subtype.ext (funext fun z => ?_)
    have h := congrFun hF0 (z / w0)
    simp only [hFu, Pi.zero_apply] at h
    rw [div_mul_cancel₀ _ hw00, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)] at h
    rw [eq_hf (u : ℂ → ℂ) z, h, zero_mul]
    rfl
  have hfin : FiniteDimensional ℂ (T.V χ) := FiniteDimensional.of_injective Φ hinj
  refine ⟨hfin, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-! ### The Heisenberg representation -/

lemma mem_V_shift (hχ : ∀ k, ‖χ k‖ = 1) {u : ℂ → ℂ} (hu : u ∈ T.V χ) (k : Fin 2 → ℤ) :
    magTrans (T.ak k) u ∈ T.V χ := by
  refine ⟨isLLL_magTrans _ hu.1, fun m => ?_⟩
  funext z
  rw [magTrans_magTrans, Pi.smul_apply, smul_eq_mul]
  have h1 := magTrans_magTrans (T.ak k) (T.lat m) u z
  have h2 : magTrans (T.lat m) u = χ m • u := hu.2 m
  rw [h2, magTrans_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [add_comm (T.lat m), crs_antisymm (T.ak k) (T.lat m)] at *
  have h3 : Complex.exp (π * Complex.I * (crs (T.ak k) (T.lat m) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h4 : magTrans (T.ak k + T.lat m) u z =
      (Complex.exp (π * Complex.I * (crs (T.ak k) (T.lat m) : ℂ)))⁻¹ *
        (χ m * magTrans (T.ak k) u z) := by
    rw [h1, inv_mul_cancel_left₀ h3]
  rw [h4, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]
  have h5 : Complex.exp (π * Complex.I * ((-crs (T.ak k) (T.lat m) : ℝ) : ℂ)
      + -(π * Complex.I * (crs (T.ak k) (T.lat m) : ℂ))) = 1 := by
    have h6 : crs (T.ak k) (T.lat m) = -(det2 m k : ℝ) := by
      rw [crs_antisymm, T.crs_lat_ak]
    rw [h6, show π * Complex.I * ((-(-(det2 m k : ℝ)) : ℝ) : ℂ) +
      -(π * Complex.I * ((-(det2 m k : ℝ) : ℝ) : ℂ)) =
      (det2 m k : ℂ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h5, one_mul]

/-- `T_{a_k}` on `V χ`. -/
noncomputable def shiftV (hχ : ∀ k, ‖χ k‖ = 1) (k : Fin 2 → ℤ) : T.V χ →ₗ[ℂ] T.V χ where
  toFun u := ⟨magTrans (T.ak k) u, mem_V_shift hχ u.2 k⟩
  map_add' u v := Subtype.ext (magTrans_add _ _ _)
  map_smul' c u := Subtype.ext (magTrans_smul _ _ _)

/-- The cocycle identity for the boundary phases. -/
def Cocycle (T : Torus) (χ : (Fin 2 → ℤ) → ℂ) : Prop :=
  ∀ m m', χ m * χ m' = ph 1 (T.N * det2 m m') * χ (m + m')

end Torus

end SQ
