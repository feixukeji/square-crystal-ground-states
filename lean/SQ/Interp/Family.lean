import SQ.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Band-limited interpolation functions on residue classes

`Π(s) = ∏_j (2 sin(π(s - r_j)/P))²` has double zeros on `⋃ (r_j + Pℤ)`.  The functions
`Π(s)/(s - m)` and `Π(s)/(s - m)²` (`m` a zero) are superpositions of `e^{πits}` with
`|t| ≤ τ = 2k/P`.  Each such function is a linear functional `Φ ↦ ∫ h(u) Φ(τ_ε u) dμ(u)` on
functions of the frequency; evaluating at `Φ(t) = e^{πits}` gives its value, at
`Φ(t) = λ(t)e^{πiz(t)s}` the Fourier kernel `K`, at `Φ(t) = damped θ t x` the plane function.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

namespace SQ

/-- A period `P` and `k` distinct residues in `[0, P)`. -/
structure Family where
  P : ℝ
  hP : 0 < P
  k : ℕ
  r : Fin k → ℝ
  r_nonneg : ∀ j, 0 ≤ r j
  r_lt : ∀ j, r j < P
  r_inj : Function.Injective r

namespace Family

variable (F : Family)

noncomputable def Pi (s : ℝ) : ℝ := ∏ j, (2 * Real.sin (π * (s - F.r j) / F.P)) ^ 2

/-- Fourier modes of `Π`: a choice of one of the three exponentials in every factor. -/
abbrev Mode := Fin F.k → Fin 3

def dlt : Fin 3 → ℝ := ![0, 1, -1]

noncomputable def freq (ε : F.Mode) : ℝ := 2 * (∑ j, dlt (ε j)) / F.P

noncomputable def fac (j : Fin F.k) : Fin 3 → ℂ :=
  ![2, -Complex.exp (-(2 * π * Complex.I * F.r j / F.P)),
    -Complex.exp (2 * π * Complex.I * F.r j / F.P)]

noncomputable def coef (ε : F.Mode) : ℂ := ∏ j, F.fac j (ε j)

/-- The band width `τ = 2k/P`. -/
noncomputable def band : ℝ := 2 * F.k / F.P

lemma band_nonneg : 0 ≤ F.band := by unfold band; have := F.hP; positivity

lemma abs_freq_le (ε : F.Mode) : |F.freq ε| ≤ F.band := by
  unfold freq band
  have h1 : |∑ j, dlt (ε j)| ≤ F.k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ e : Fin 3, |dlt e| ≤ 1 := by
      intro e; fin_cases e <;> simp [dlt]
    refine (Finset.sum_le_sum (fun j _ => h2 (ε j))).trans ?_
    simp
  rw [abs_div, abs_mul, abs_two, abs_of_pos F.hP]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) F.hP.le

lemma factor_expand (j : Fin F.k) (s : ℝ) :
    (((2 * Real.sin (π * (s - F.r j) / F.P)) ^ 2 : ℝ) : ℂ) =
      ∑ e : Fin 3, F.fac j e * Complex.exp (2 * π * Complex.I * (dlt e : ℝ) * s / F.P) := by
  set x : ℂ := ((π * (s - F.r j) / F.P : ℝ) : ℂ) with hx
  have hP : (F.P : ℂ) ≠ 0 := by exact_mod_cast F.hP.ne'
  have h1 : (((2 * Real.sin (π * (s - F.r j) / F.P)) ^ 2 : ℝ) : ℂ) =
      2 - Complex.exp (2 * x * Complex.I) - Complex.exp (-(2 * x) * Complex.I) := by
    have h2 : (2 * Real.sin (π * (s - F.r j) / F.P)) ^ 2 =
        2 - 2 * Real.cos (2 * (π * (s - F.r j) / F.P)) := by
      rw [Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (π * (s - F.r j) / F.P)
      linear_combination 4 * this
    rw [h2]
    push_cast
    rw [Complex.cos, hx]
    push_cast
    ring
  have e1 : Complex.exp (2 * x * Complex.I) =
      Complex.exp (-(2 * π * Complex.I * F.r j / F.P)) *
        Complex.exp (2 * π * Complex.I * s / F.P) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hx]; push_cast; field_simp; ring
  have e2 : Complex.exp (-(2 * x) * Complex.I) =
      Complex.exp (2 * π * Complex.I * F.r j / F.P) *
        Complex.exp (-(2 * π * Complex.I * s / F.P)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hx]; push_cast; field_simp; ring
  rw [h1, e1, e2, Fin.sum_univ_three]
  have d0 : Complex.exp (2 * π * Complex.I * (dlt 0 : ℝ) * s / F.P) = 1 := by
    simp [dlt]
  have d1 : Complex.exp (2 * π * Complex.I * (dlt 1 : ℝ) * s / F.P) =
      Complex.exp (2 * π * Complex.I * s / F.P) := by
    simp [dlt]
  have d2 : Complex.exp (2 * π * Complex.I * (dlt 2 : ℝ) * s / F.P) =
      Complex.exp (-(2 * π * Complex.I * s / F.P)) := by
    congr 1
    simp [dlt]
    ring
  rw [d0, d1, d2]
  have f0 : F.fac j 0 = 2 := rfl
  have f1 : F.fac j 1 = -Complex.exp (-(2 * π * Complex.I * F.r j / F.P)) := rfl
  have f2 : F.fac j 2 = -Complex.exp (2 * π * Complex.I * F.r j / F.P) := rfl
  rw [f0, f1, f2]
  ring

lemma Pi_expand (s : ℝ) :
    (F.Pi s : ℂ) = ∑ ε : F.Mode, F.coef ε * Complex.exp (π * Complex.I * F.freq ε * s) := by
  unfold Pi
  rw [Complex.ofReal_prod]
  rw [Finset.prod_congr rfl (fun j _ => F.factor_expand j s), Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  unfold coef
  congr 2
  unfold freq
  have hP : (F.P : ℂ) ≠ 0 := by exact_mod_cast F.hP.ne'
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  field_simp

/-- `m` is a zero of `Π`. -/
def IsZero (m : ℝ) : Prop := ∃ j, ∃ z : ℤ, m = F.r j + z * F.P

lemma continuous_Pi : Continuous F.Pi := by
  unfold Pi; fun_prop

lemma Pi_periodic (z : ℤ) (s : ℝ) : F.Pi (s - z * F.P) = F.Pi s := by
  unfold Pi
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have hP := F.hP.ne'
  have e : π * (s - z * F.P - F.r j) / F.P = π * (s - F.r j) / F.P - z * π := by
    field_simp
    ring
  rw [e, Real.sin_sub_int_mul_pi, mul_pow, mul_pow, mul_pow,
    show ((-1 : ℝ) ^ z) ^ 2 = 1 by
      rcases Int.even_or_odd z with h | h
      · rw [h.neg_one_zpow, one_pow]
      · rw [h.neg_one_zpow]; norm_num]
  ring

lemma Pi_zero_deriv {m : ℝ} (hm : F.IsZero m) : F.Pi m = 0 ∧ HasDerivAt F.Pi 0 m := by
  obtain ⟨j, z, rfl⟩ := hm
  set f : ℝ → ℝ := fun s => 2 * Real.sin (π * (s - F.r j) / F.P) with hf
  set g : ℝ → ℝ := fun s =>
    ∏ i ∈ Finset.univ.erase j, (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2 with hg
  have hPi : F.Pi = fun s => f s ^ 2 * g s := by
    funext s
    unfold Pi
    exact (Finset.mul_prod_erase Finset.univ
      (fun i => (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2) (Finset.mem_univ j)).symm
  have h0 : f (F.r j + z * F.P) = 0 := by
    have hP := F.hP.ne'
    have e : π * (F.r j + z * F.P - F.r j) / F.P = z * π := by field_simp; ring
    simp only [hf]
    rw [e, Real.sin_int_mul_pi, mul_zero]
  have hdf : DifferentiableAt ℝ f (F.r j + z * F.P) := by
    simp only [hf]; fun_prop
  have hdg : DifferentiableAt ℝ g (F.r j + z * F.P) := by
    have : DifferentiableAt ℝ (fun s => ∏ i ∈ Finset.univ.erase j,
        (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2) (F.r j + z * F.P) := by
      exact DifferentiableAt.fun_finset_prod (fun i _ => by fun_prop)
    exact this
  refine ⟨by rw [hPi]; simp [h0], ?_⟩
  rw [hPi]
  have h := (hdf.hasDerivAt.pow 2).mul hdg.hasDerivAt
  refine h.congr_deriv ?_
  simp [h0]

lemma sum_coef_zero {m : ℝ} (hm : F.IsZero m) :
    ∑ ε : F.Mode, F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) = 0 := by
  rw [← F.Pi_expand, (F.Pi_zero_deriv hm).1, Complex.ofReal_zero]

lemma sum_coef_deriv_zero {m : ℝ} (hm : F.IsZero m) :
    ∑ ε : F.Mode, F.coef ε * (π * Complex.I * F.freq ε) *
      Complex.exp (π * Complex.I * F.freq ε * m) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (F.Pi s : ℂ)) 0 m := by
    simpa using (F.Pi_zero_deriv hm).2.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ∑ ε : F.Mode,
      F.coef ε * Complex.exp (π * Complex.I * F.freq ε * s))
      (∑ ε : F.Mode, F.coef ε * (π * Complex.I * F.freq ε) *
        Complex.exp (π * Complex.I * F.freq ε * m)) m := by
    refine HasDerivAt.fun_sum (fun ε _ => ?_)
    have h3 : HasDerivAt (fun s : ℝ => π * Complex.I * F.freq ε * (s : ℂ))
        (π * Complex.I * F.freq ε) m := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := m)).const_mul (π * Complex.I * F.freq ε)
    refine (h3.cexp.const_mul (F.coef ε)).congr_deriv ?_
    ring
  have e : (fun s : ℝ => (F.Pi s : ℂ)) = fun s : ℝ => ∑ ε : F.Mode,
      F.coef ε * Complex.exp (π * Complex.I * F.freq ε * s) := funext F.Pi_expand
  rw [e] at h1
  exact h2.unique h1

/-! ### Atoms: finite superpositions of frequencies -/

/-- A functional `Φ ↦ ∑_ε ∫ h_ε(u) Φ(τ_ε u) dμ(u)` with `μ` supported on `[0,1]`. -/
structure Atom where
  μ : Measure ℝ
  fin : IsFiniteMeasure μ
  supp : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1
  h : F.Mode → ℝ → ℂ
  cont : ∀ ε, Continuous (h ε)

attribute [instance] Atom.fin

variable {F}

namespace Atom

variable (A : F.Atom)

noncomputable def app (Φ : ℝ → ℂ) : ℂ := ∑ ε, ∫ u, A.h ε u * Φ (F.freq ε * u) ∂A.μ

noncomputable def mass : ℝ := ∑ ε, ∫ u, ‖A.h ε u‖ ∂A.μ

lemma mass_nonneg : 0 ≤ A.mass :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

lemma integrable_of_cont {g : ℝ → ℂ} (hg : Continuous g) : Integrable g A.μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ?_
  filter_upwards [A.supp] with u hu
  exact hC u hu

lemma abs_freq_mul_le (ε : F.Mode) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |F.freq ε * u| ≤ F.band := by
  rw [abs_mul, abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans (F.abs_freq_le ε)

lemma norm_app_le {Φ : ℝ → ℂ} {S : ℝ} (hS : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ S) :
    ‖A.app Φ‖ ≤ A.mass * S := by
  unfold app mass
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε _ => ?_))
  rw [← MeasureTheory.integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((A.integrable_of_cont (A.cont ε)).norm.mul_const S) ?_
  filter_upwards [A.supp] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hS _ (abs_freq_mul_le ε hu)) (norm_nonneg _)

lemma app_add {Φ Ψ : ℝ → ℂ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    A.app (fun t => Φ t + Ψ t) = A.app Φ + A.app Ψ := by
  unfold app
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  have h1 : Continuous fun u => A.h ε u * Φ (F.freq ε * u) :=
    (A.cont ε).mul (hΦ.comp (continuous_const.mul continuous_id))
  have h2 : Continuous fun u => A.h ε u * Ψ (F.freq ε * u) :=
    (A.cont ε).mul (hΨ.comp (continuous_const.mul continuous_id))
  rw [← integral_add (A.integrable_of_cont h1) (A.integrable_of_cont h2)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only; ring

lemma hasDerivAt_app (w dw : ℝ → ℝ → ℂ) (hw : ∀ s, Continuous (w s))
    (hdw : ∀ s, Continuous (dw s)) (hd : ∀ s t, HasDerivAt (fun s => w s t) (dw s t) s)
    (s0 B : ℝ) (hB : ∀ s ∈ Metric.ball s0 1, ∀ t, |t| ≤ F.band → ‖dw s t‖ ≤ B) :
    HasDerivAt (fun s => A.app (w s)) (A.app (dw s0)) s0 := by
  unfold app
  refine HasDerivAt.fun_sum (fun ε _ => ?_)
  have hc : ∀ (g : ℝ → ℂ), Continuous g →
      Continuous fun u => A.h ε u * g (F.freq ε * u) := fun g hg =>
    (A.cont ε).mul (hg.comp (continuous_const.mul continuous_id))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := A.μ)
    (F := fun s u => A.h ε u * w s (F.freq ε * u))
    (F' := fun s u => A.h ε u * dw s (F.freq ε * u))
    (x₀ := s0) (s := Metric.ball s0 1) (bound := fun u => ‖A.h ε u‖ * B)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => (hc _ (hw s)).aestronglyMeasurable)
    (A.integrable_of_cont (hc _ (hw s0)))
    (hc _ (hdw s0)).aestronglyMeasurable ?_
    ((A.integrable_of_cont (A.cont ε)).norm.mul_const B) ?_).2
  · filter_upwards [A.supp] with u hu s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB s hs _ (abs_freq_mul_le ε hu)) (norm_nonneg _)
  · exact Eventually.of_forall fun u s _ => (hd s _).const_mul _

lemma fourier_app {θ : ℝ} (hθ : 0 < θ) (ξ : Plane) :
    Integrable (fun x : Plane => A.app (fun t => damped θ t x)) ∧
    𝓕 (fun x : Plane => A.app (fun t => damped θ t x)) ξ =
      A.app (fun t => 𝓕 (damped θ t) ξ) := by
  set e : Plane → ℂ := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) with he
  have hcont : ∀ ε, Continuous (fun p : Plane × ℝ => A.h ε p.2 * damped θ (F.freq ε * p.2) p.1) := by
    intro ε
    have h1 : Continuous (fun p : Plane × ℝ => A.h ε p.2) := (A.cont ε).comp continuous_snd
    refine h1.mul ?_
    unfold damped
    fun_prop
  have hint : ∀ ε, Integrable (fun p : Plane × ℝ => A.h ε p.2 * damped θ (F.freq ε * p.2) p.1)
      (volume.prod A.μ) := by
    intro ε
    have hb := (integrable_gaussian_plane (mul_pos Real.pi_pos hθ)).mul_prod
      (A.integrable_of_cont (A.cont ε)).norm
    refine hb.mono' (hcont ε).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_damped, mul_comm]
  have hsum : (fun x : Plane => A.app (fun t => damped θ t x)) =
      fun x => ∑ ε, ∫ u, A.h ε u * damped θ (F.freq ε * u) x ∂A.μ := rfl
  have hI : ∀ ε, Integrable (fun x : Plane => ∫ u, A.h ε u * damped θ (F.freq ε * u) x ∂A.μ) :=
    fun ε => (hint ε).integral_prod_left
  refine ⟨by rw [hsum]; exact integrable_finsetSum _ (fun ε _ => hI ε), ?_⟩
  rw [hsum, Real.fourier_eq']
  have h1 : ∀ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      (∑ ε, ∫ u, A.h ε u * damped θ (F.freq ε * u) x ∂A.μ) =
      ∑ ε, ∫ u, e x * (A.h ε u * damped θ (F.freq ε * u) x) ∂A.μ := by
    intro x
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ε _ => (MeasureTheory.integral_const_mul _ _).symm)
  rw [integral_congr_ae (Eventually.of_forall h1)]
  have hint' : ∀ ε, Integrable (fun p : Plane × ℝ =>
      e p.1 * (A.h ε p.2 * damped θ (F.freq ε * p.2) p.1)) (volume.prod A.μ) := by
    intro ε
    refine (hint ε).bdd_mul (c := 1) ?_ (Eventually.of_forall fun p => ?_)
    · exact (by rw [he]; fun_prop : Continuous fun p : Plane × ℝ => e p.1).aestronglyMeasurable
    · simp only [he]
      rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_finsetSum _ (fun ε _ => (hint' ε).integral_prod_left)]
  unfold app
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [integral_integral_swap (hint' ε)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [Real.fourier_eq', ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [he, smul_eq_mul]
  ring

lemma integral_norm_app_le {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : Plane, ‖A.app (fun t => damped θ t x)‖ ≤ A.mass * (π / (π * θ)) := by
  have h : ∀ x : Plane, ‖A.app (fun t => damped θ t x)‖ ≤
      A.mass * Real.exp (-(π * θ) * ‖x‖ ^ 2) :=
    fun x => A.norm_app_le (fun t _ => le_of_eq (norm_damped θ t x))
  have hI := (A.fourier_app hθ 0).1
  refine (integral_mono hI.norm
    ((integrable_gaussian_plane (mul_pos Real.pi_pos hθ)).const_mul _) h).trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, integral_gaussian_plane (mul_pos Real.pi_pos hθ)]

end Atom

/-! ### Countable combinations of atoms with `ℓ¹` coefficients -/

/-- `Φ ↦ ∑' i, c_i A_i(Φ)`. -/
structure Spec (F : Family) (I : Type*) where
  c : I → ℝ
  A : I → F.Atom
  M : ℝ
  mass_le : ∀ i, (A i).mass ≤ M
  summable : Summable (fun i => |c i|)

namespace Spec

variable {I : Type*} [Countable I] (S : F.Spec I)

noncomputable def app (Φ : ℝ → ℂ) : ℂ := ∑' i, (S.c i : ℂ) * (S.A i).app Φ

lemma norm_term_le {Φ : ℝ → ℂ} {B : ℝ} (hB : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ B) (i : I) :
    ‖(S.c i : ℂ) * (S.A i).app Φ‖ ≤ |S.c i| * (S.M * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by rw [abs_zero]; exact F.band_nonneg))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (((S.A i).norm_app_le hB).trans (mul_le_mul_of_nonneg_right (S.mass_le i) hB0))
    (abs_nonneg _)

lemma exists_bound {Φ : ℝ → ℂ} (hΦ : Continuous Φ) :
    ∃ B, ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -F.band) (b := F.band)).exists_bound_of_continuousOn
    hΦ.continuousOn
  exact ⟨C, fun t ht => hC t (abs_le.mp ht)⟩

lemma summable_app {Φ : ℝ → ℂ} (hΦ : Continuous Φ) :
    Summable (fun i => (S.c i : ℂ) * (S.A i).app Φ) := by
  obtain ⟨B, hB⟩ := exists_bound (F := F) hΦ
  exact Summable.of_norm_bounded (S.summable.mul_right (S.M * B)) (S.norm_term_le hB)

lemma norm_app_le {Φ : ℝ → ℂ} {B : ℝ} (hB : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ B) :
    ‖S.app Φ‖ ≤ (∑' i, |S.c i|) * (S.M * B) := by
  rw [← tsum_mul_right]
  have h1 := S.summable.mul_right (S.M * B)
  have h2 : Summable (fun i => ‖(S.c i : ℂ) * (S.A i).app Φ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (S.norm_term_le hB) h1
  exact (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_tsum (S.norm_term_le hB) h1)

lemma hasDerivAt_app (w dw : ℝ → ℝ → ℂ) (hw : ∀ s, Continuous (w s))
    (hdw : ∀ s, Continuous (dw s)) (hd : ∀ s t, HasDerivAt (fun s => w s t) (dw s t) s)
    (s0 B : ℝ) (hB : ∀ s ∈ Metric.ball s0 2, ∀ t, |t| ≤ F.band → ‖dw s t‖ ≤ B) :
    HasDerivAt (fun s => S.app (w s)) (S.app (dw s0)) s0 := by
  unfold app
  have h0 : s0 ∈ Metric.ball s0 1 := Metric.mem_ball_self one_pos
  have h12 : Metric.ball s0 1 ⊆ Metric.ball s0 2 := Metric.ball_subset_ball one_le_two
  refine hasDerivAt_tsum_of_isPreconnected (g := fun i s => (S.c i : ℂ) * (S.A i).app (w s))
    (g' := fun i s => (S.c i : ℂ) * (S.A i).app (dw s)) (u := fun i => |S.c i| * (S.M * B))
    (t := Metric.ball s0 1) (y₀ := s0) (S.summable.mul_right _) Metric.isOpen_ball
    (convex_ball s0 1).isPreconnected (fun i s hs => ?_)
    (fun i s hs => S.norm_term_le (hB s (h12 hs)) i) h0 (S.summable_app (hw s0)) h0
  refine ((S.A i).hasDerivAt_app w dw hw hdw hd s B (fun s' hs' => hB s' ?_)).const_mul _
  rw [Metric.mem_ball] at hs hs' ⊢
  linarith [dist_triangle s' s s0]

end Spec

end Family

end SQ
