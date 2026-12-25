import SQ.Num.IInt
import SQ.B.Certificate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The targets of theorem B as jets

`VS y = I₀(y, 0)`, `Lh 0 c y = I₀(y, c)`, and a smooth cut-off which turns jets on `(0, ∞)` into
global ones.
-/

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

namespace SQC

open SQ

/-! ### The integrals of the certificate -/

lemma VS_eq {s : ℝ} (hs : 0 < s) : VS s = Iint 0 s 0 := by
  unfold VS Iint
  have h := integral_comp_mul_left_Ioi (fun τ => wgt τ * Real.exp (-τ * s)) 1 Real.pi_pos
  rw [mul_one] at h
  have h' : ∫ τ in Ioi π, wgt τ * Real.exp (-τ * s) =
      π * ∫ x in Ioi (1 : ℝ), wgt (π * x) * Real.exp (-(π * x) * s) := by
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
  rw [h', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hπ := Real.pi_pos
  unfold wgt Ig
  have e1 : Real.sqrt (π * (π * u)) = π * Real.sqrt u := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hπ.le]
  have e2 : u ^ (((0 : ℤ) : ℝ) - 1 / 2) = (Real.sqrt u)⁻¹ := by
    rw [Int.cast_zero, zero_sub, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
  have e3 : -(π * u) * s = -π * s * u - π * 0 / u := by rw [mul_zero, zero_div]; ring
  rw [e1, e2, e3, mul_inv]
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  field_simp

lemma Lh_eq {c y : ℝ} : Lh 0 c y = Iint 0 y c := by
  unfold Lh Iint
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun u => π / u with hf
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt f (-(π / u ^ 2)) (Ioi 1) u := by
    intro u hu
    have hu0 : u ≠ 0 := by have : (1 : ℝ) < u := hu; positivity
    have h := (hasDerivAt_inv hu0).const_mul π
    refine HasDerivAt.hasDerivWithinAt ?_
    have e : f = fun u => π * u⁻¹ := by funext v; rw [hf]; exact div_eq_mul_inv _ _
    rw [e]
    refine h.congr_deriv ?_
    rw [mul_neg, div_eq_mul_inv]
  have hinj : InjOn f (Ioi 1) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := by have : (1 : ℝ) < a := ha; positivity
    have hb0 : b ≠ 0 := by have : (1 : ℝ) < b := hb; positivity
    have h : π * b = π * a := by
      rw [hf] at hab
      dsimp only at hab
      rwa [div_eq_div_iff ha0 hb0] at hab
    exact (mul_left_cancel₀ hπ.ne' h).symm
  have himg : f '' Ioi 1 = Ioo 0 π := by
    ext τ
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      refine ⟨div_pos hπ hu0, ?_⟩
      rw [hf]; dsimp only
      rw [div_lt_iff₀ hu0]
      nlinarith
    · rintro ⟨h0, h1⟩
      refine ⟨π / τ, ?_, ?_⟩
      · show (1 : ℝ) < π / τ
        rw [lt_div_iff₀ h0, one_mul]; exact h1
      · rw [hf]; dsimp only
        rw [div_div_cancel₀ hπ.ne']
  rw [integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hu' : u ≠ 0 := hu0.ne'
  simp only [hf, add_zero, smul_eq_mul]
  unfold wgt Ig
  have e1 : Real.sqrt (π * (π / u)) = π / Real.sqrt u := by
    rw [mul_div_assoc', Real.sqrt_div (by positivity), Real.sqrt_mul_self hπ.le]
  have e2 : u ^ (((0 : ℤ) : ℝ) - 1 / 2) = (Real.sqrt u)⁻¹ := by
    rw [Int.cast_zero, zero_sub, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
  have e3 : Real.exp (-π * y * u - π * c / u) =
      Real.exp (-(π / u) * c) * Real.exp (-(π ^ 2 * y) / (π / u)) := by
    rw [← Real.exp_add]; congr 1
    field_simp
    ring
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  rw [e1, e2, e3, abs_neg, abs_of_pos (by positivity)]
  field_simp
  rw [Real.sq_sqrt hu0.le]

/-! ### Jets of products -/

lemma sum_reindex (E H : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((i + 1) * E (i + 1) * H (k - i) +
        E i * (((k - i : ℕ) + 1) * H (k - i + 1))) =
      (k + 1) * ∑ i ∈ Finset.range (k + 2), E i * H (k + 1 - i) := by
  have h1 : ∑ i ∈ Finset.range (k + 1), (i + 1) * E (i + 1) * H (k - i) =
      ∑ i ∈ Finset.range (k + 2), (i : ℝ) * E i * H (k + 1 - i) := by
    rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_add, Nat.cast_one, show k + 1 - (i + 1) = k - i by omega]
  have h2 : ∑ i ∈ Finset.range (k + 1), E i * (((k - i : ℕ) + 1) * H (k - i + 1)) =
      ∑ i ∈ Finset.range (k + 2), ((k + 1 : ℝ) - i) * E i * H (k + 1 - i) := by
    rw [Finset.sum_range_succ _ (k + 1)]
    have z : ((k + 1 : ℝ) - (k + 1 : ℕ)) * E (k + 1) * H (k + 1 - (k + 1)) = 0 := by
      push_cast; ring
    rw [z, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [show k - i + 1 = k + 1 - i by omega, Nat.cast_sub hik]
    ring
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- the Cauchy product of two jets -/
noncomputable def jmul (E H : ℕ → ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), E i s * H (k - i) s

lemma hasDerivAt_jmul {E H : ℕ → ℝ → ℝ} {s : ℝ}
    (hE : ∀ k, HasDerivAt (E k) ((k + 1) * E (k + 1) s) s)
    (hH : ∀ k, HasDerivAt (H k) ((k + 1) * H (k + 1) s) s) (k : ℕ) :
    HasDerivAt (jmul E H k) ((k + 1) * jmul E H (k + 1) s) s := by
  have h := HasDerivAt.fun_sum (u := Finset.range (k + 1))
    (fun i _ => (hE i).mul (hH (k - i)))
  refine h.congr_deriv ?_
  exact sum_reindex (fun i => E i s) (fun i => H i s) k

/-! ### Smooth cut-off -/

/-- jets on the positive half line -/
def PosJet (F : ℕ → ℝ → ℝ) : Prop := ∀ k x, 0 < x → HasDerivAt (F k) ((k + 1) * F (k + 1) x) x

lemma PosJet.contDiffAt {F : ℕ → ℝ → ℝ} (h : PosJet F) (n : ℕ) :
    ∀ k, ∀ x, 0 < x → ContDiffAt ℝ n (F k) x := by
  have key : ∀ n : ℕ, ∀ k, ContDiffOn ℝ n (F k) (Ioi 0) := by
    intro n
    induction n with
    | zero =>
      intro k
      exact contDiffOn_zero.mpr fun x hx => (h k x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (h k x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine ContDiffOn.congr ((contDiffOn_const (c := ((k : ℝ) + 1))).mul (ih (k + 1)))
        (fun x hx => ?_)
      exact (h k x hx).deriv
  intro k x hx
  exact (key n k).contDiffAt (Ioi_mem_nhds hx)

noncomputable def cut (s : ℝ) : ℝ := Real.smoothTransition (512 * s - 1)

noncomputable def cutF (F : ℕ → ℝ → ℝ) (s : ℝ) : ℝ := cut s * F 0 s

noncomputable def cutJet (F : ℕ → ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv k (cutF F) s / k.factorial

lemma contDiff_cutF {F : ℕ → ℝ → ℝ} (h : PosJet F) (n : ℕ) : ContDiff ℝ n (cutF F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (1 / 512) with hx | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    have hy' : y < 1 / 512 := hy
    unfold cutF cut
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
    refine ContDiffAt.mul ?_ (h.contDiffAt n 0 x hx0)
    exact (Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const))

lemma isJet_cutJet {F : ℕ → ℝ → ℝ} (h : PosJet F) : IsJet (cutJet F) := by
  intro k x
  have hc : ContDiff ℝ (k + 1 : ℕ) (cutF F) := contDiff_cutF h (k + 1)
  have hd : DifferentiableAt ℝ (iteratedDeriv k (cutF F)) x :=
    (hc.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) x
  have h1 := hd.hasDerivAt.div_const (k.factorial : ℝ)
  refine h1.congr_deriv ?_
  unfold cutJet
  rw [iteratedDeriv_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma cutF_eq {F : ℕ → ℝ → ℝ} {s : ℝ} (hs : 1 / 256 < s) : cutF F =ᶠ[𝓝 s] F 0 := by
  filter_upwards [Ioi_mem_nhds hs] with y hy
  have hy' : 1 / 256 < y := hy
  unfold cutF cut
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma iteratedDeriv_posJet {F : ℕ → ℝ → ℝ} (h : PosJet F) (k : ℕ) :
    ∀ x, 0 < x → iteratedDeriv k (F 0) x = k.factorial * F k x := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have he : iteratedDeriv k (F 0) =ᶠ[𝓝 x] fun y => (k.factorial : ℝ) * F k y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ, he.deriv_eq, ((h k x hx).const_mul (k.factorial : ℝ)).deriv,
      Nat.factorial_succ]
    push_cast; ring

lemma cutJet_eq {F : ℕ → ℝ → ℝ} (h : PosJet F) (k : ℕ) {s : ℝ} (hs : 1 / 256 < s) :
    cutJet F k s = F k s := by
  have hs0 : (0 : ℝ) < s := lt_trans (by norm_num) hs
  unfold cutJet
  rw [(cutF_eq (F := F) hs).iteratedDeriv_eq k, iteratedDeriv_posJet h k s hs0]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

/-! ### The jets of the four targets -/

/-- jets of `e^{πθ(x - x₀)}` -/
noncomputable def exJ (θ x0 : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (π * θ) ^ i / i.factorial * Real.exp (π * θ * (x - x0))

lemma hasDerivAt_exJ (θ x0 : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (exJ θ x0 k) ((k + 1) * exJ θ x0 (k + 1) x) x := by
  have h : HasDerivAt (fun x => Real.exp (π * θ * (x - x0)))
      (Real.exp (π * θ * (x - x0)) * (π * θ)) x := by
    refine HasDerivAt.exp ?_
    exact (((hasDerivAt_id x).sub_const x0).const_mul (π * θ)).congr_deriv (mul_one _)
  refine (h.const_mul ((π * θ) ^ k / (k.factorial : ℝ))).congr_deriv ?_
  unfold exJ
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp

/-- the jets of the function inside the exponential factor: `VS`, `VS`, `VS + W`, `VS - W` -/
noncomputable def inJ (δ : ℝ) (a : Fin 4) (m : ℕ) (x : ℝ) : ℝ :=
  ![Ic 0 0 m x, Ic 0 0 m x, Ic 0 0 m x + Ic 0 δ m x, Ic 0 0 m x - Ic 0 δ m x] a

lemma posJet_inJ {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) : PosJet (inJ δ a) := by
  intro k x hx
  have h0 := hasDerivAt_Ic 0 (le_refl (0 : ℝ)) k hx
  have hd := hasDerivAt_Ic 0 hδ k hx
  fin_cases a
  · exact h0
  · exact h0
  · exact (h0.add hd).congr_deriv (by
      show _ = ((k : ℝ) + 1) * (Ic 0 0 (k + 1) x + Ic 0 δ (k + 1) x); ring)
  · exact (h0.sub hd).congr_deriv (by
      show _ = ((k : ℝ) + 1) * (Ic 0 0 (k + 1) x - Ic 0 δ (k + 1) x); ring)

/-- sign of the target -/
def sgT : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- shift of the argument -/
def shT (δ : ℝ) : Fin 4 → ℝ := ![0, δ, 0, 0]

/-- the jets of the target of block `a` in the variable `x = s + shift` -/
noncomputable def rawJ (θ : Fin 4 → ℝ) (δ : ℝ) (a : Fin 4) (k : ℕ) (x : ℝ) : ℝ :=
  sgT a * jmul (exJ (θ a) (shT δ a)) (inJ δ a) k x

lemma posJet_rawJ (θ : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) : PosJet (rawJ θ δ a) := by
  intro k x hx
  have h := hasDerivAt_jmul (E := exJ (θ a) (shT δ a)) (H := inJ δ a) (s := x)
    (fun k => hasDerivAt_exJ _ _ k x) (fun k => posJet_inJ hδ a k x hx) k
  refine (h.const_mul (sgT a)).congr_deriv ?_
  unfold rawJ; ring

/-- the jets of the target of block `a` -/
noncomputable def tjB (θ : Fin 4 → ℝ) (δ : ℝ) (a : Fin 4) (k : ℕ) (s : ℝ) : ℝ :=
  cutJet (rawJ θ δ a) k (s + shT δ a)

lemma isJet_tjB (θ : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) : IsJet (tjB θ δ a) := by
  intro k x
  have h := isJet_cutJet (posJet_rawJ θ hδ a) k (x + shT δ a)
  exact h.comp_add_const x (shT δ a)

lemma tjB_eq (θ : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) (k : ℕ) {s : ℝ}
    (hs : 1 / 256 < s + shT δ a) : tjB θ δ a k s = rawJ θ δ a k (s + shT δ a) :=
  cutJet_eq (posJet_rawJ θ hδ a) k hs

/-- the value is the target of the certificate -/
lemma rawJ_zero (p : ParamsB) (d : ℝ) (a : Fin 4) {s : ℝ} (hs : 0 < s)
    (θ : Fin 4 → ℝ) (hθ : θ = ![p.θx, p.θx, p.θy, p.θy]) :
    rawJ θ (d ^ 2) a 0 (s + shT (d ^ 2) a) = tB p d a s := by
  have hsum : ∀ (E H : ℕ → ℝ → ℝ) (x : ℝ), jmul E H 0 x = E 0 x * H 0 x := by
    intro E H x
    unfold jmul
    rw [zero_add, Finset.sum_range_one]
  have hIc : ∀ (δ y : ℝ), Ic 0 δ 0 y = Iint 0 y δ := by
    intro δ y
    unfold Ic
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero, add_zero]
  have hex : ∀ (t x0 x : ℝ), exJ t x0 0 x = Real.exp (π * t * (x - x0)) := by
    intro t x0 x
    unfold exJ
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  unfold rawJ
  rw [hsum, hex, add_sub_cancel_right, hθ]
  have hsd : 0 < s + d ^ 2 := by positivity
  fin_cases a
  · show 1 * (Real.exp (π * p.θx * s) * Ic 0 0 0 (s + 0)) = Real.exp (π * p.θx * s) * VS s
    rw [one_mul, hIc, add_zero, VS_eq hs]
  · show 1 * (Real.exp (π * p.θx * s) * Ic 0 0 0 (s + d ^ 2)) =
      Real.exp (π * p.θx * s) * VS (s + d ^ 2)
    rw [one_mul, hIc, VS_eq hsd]
  · show -1 * (Real.exp (π * p.θy * s) * (Ic 0 0 0 (s + 0) + Ic 0 (d ^ 2) 0 (s + 0))) =
      -(Real.exp (π * p.θy * s) * (Lh 0 0 s + Lh 0 (d ^ 2) s))
    rw [hIc, hIc, add_zero, Lh_eq, Lh_eq, neg_one_mul]
  · show -1 * (Real.exp (π * p.θy * s) * (Ic 0 0 0 (s + 0) - Ic 0 (d ^ 2) 0 (s + 0))) =
      -(Real.exp (π * p.θy * s) * Zh d s)
    rw [hIc, hIc, add_zero, Zh_eq_sub d hs, Lh_eq, Lh_eq, neg_one_mul]

end SQC
