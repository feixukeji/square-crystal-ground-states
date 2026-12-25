import SQ.Vendor.Poisson
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.Inversion

/-!
# Radial Fourier pairs on the plane, lattice sums and Gaussians

`RadialPair`: profiles `f, g` of the squared radius with `𝓕 (f |·|²) = g |·|²` and quadratic
decay, the class of test functions used in all Poisson summations.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

namespace SQ

/-! ### Lattices -/

lemma latVec_eq_lvec (B : Module.Basis (Fin 2) ℝ Plane) (k : Fin 2 → ℤ) :
    latVec B k = lvec B k := by
  simp [latVec, lvec, Fin.sum_univ_two]

lemma cellArea_eq_covol (B : Module.Basis (Fin 2) ℝ Plane) : cellArea B = covol B := by
  show _ = |(bmat B).det|
  rw [Matrix.det_fin_two]
  unfold cellArea bmat
  congr 1
  ring

lemma cellArea_pos (B : Module.Basis (Fin 2) ℝ Plane) : 0 < cellArea B := by
  rw [cellArea_eq_covol]; exact covol_pos B

/-! ### Radial pairs -/

structure RadialPair where
  f : ℝ → ℝ
  g : ℝ → ℝ
  cont_f : Continuous f
  cont_g : Continuous g
  decay_f : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 2
  decay_g : ∃ C, ∀ s, 0 ≤ s → |g s| ≤ C / (1 + s) ^ 2
  fourier : ∀ ξ : Plane,
    𝓕 (fun x : Plane => (f (‖x‖ ^ 2) : ℂ)) ξ = (g (‖ξ‖ ^ 2) : ℂ)

lemma quadDecay_radial {f : ℝ → ℝ} (h : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 2) :
    QuadDecay (fun x : Plane => (f (‖x‖ ^ 2) : ℂ)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC _ (sq_nonneg _)⟩

lemma integrable_of_quadDecay {f : Plane → ℂ} (hf : Continuous f) (hd : QuadDecay f) :
    Integrable f := by
  obtain ⟨C, hC⟩ := hd
  have h : Integrable (fun x : Plane => (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h.const_mul C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  refine (hC x).trans (le_of_eq ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast,
    div_eq_mul_inv]

lemma summable_lattice_decay (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) {f : ℝ → ℝ}
    (hf : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 2) :
    Summable (fun k : Fin 2 → ℤ => f (‖x + lvec B k‖ ^ 2)) := by
  obtain ⟨K, hK⟩ := prod_bound_of_decay B (quadDecay_radial hf) x
  refine Summable.of_norm_bounded (summable_prod_majorant.mul_left K) (fun n => ?_)
  have h := hK (icast n)
  rw [toLp_mulVec_bmat, Complex.norm_real] at h
  exact h

namespace RadialPair

variable (P : RadialPair)

lemma continuous_plane_f : Continuous (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ)) :=
  Complex.continuous_ofReal.comp (P.cont_f.comp (by fun_prop))

lemma continuous_plane_g : Continuous (fun x : Plane => (P.g (‖x‖ ^ 2) : ℂ)) :=
  Complex.continuous_ofReal.comp (P.cont_g.comp (by fun_prop))

lemma fourier_fun : 𝓕 (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ)) =
    fun x : Plane => (P.g (‖x‖ ^ 2) : ℂ) := funext P.fourier

/-- The Fourier transform of a radial pair in the reverse direction. -/
noncomputable def swap : RadialPair where
  f := P.g
  g := P.f
  cont_f := P.cont_g
  cont_g := P.cont_f
  decay_f := P.decay_g
  decay_g := P.decay_f
  fourier ξ := by
    have hf := integrable_of_quadDecay P.continuous_plane_f (quadDecay_radial P.decay_f)
    have hg : Integrable (𝓕 (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ))) := by
      rw [P.fourier_fun]
      exact integrable_of_quadDecay P.continuous_plane_g (quadDecay_radial P.decay_g)
    have h := Continuous.fourierInv_fourier_eq P.continuous_plane_f hf hg
    have h2 := congrFun h (-ξ)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg, P.fourier_fun, norm_neg] at h2
    exact h2

lemma summable_shift (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    Summable (fun k : Fin 2 → ℤ => P.f (‖x + lvec B k‖ ^ 2)) := by
  have h := (poisson_lattice B _ P.continuous_plane_f (quadDecay_radial P.decay_f)
    (by rw [P.fourier_fun]; exact quadDecay_radial P.decay_g) x).1
  exact Complex.summable_ofReal.mp h

lemma summable_dual (B : Module.Basis (Fin 2) ℝ Plane) :
    Summable (fun k : Fin 2 → ℤ => P.g (‖dvec B k‖ ^ 2)) :=
  Complex.summable_ofReal.mp (summable_dvec B (quadDecay_radial P.decay_g))

/-- Poisson summation for a radial pair over a shifted lattice. -/
lemma poisson (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    ((∑' k : Fin 2 → ℤ, P.f (‖x + lvec B k‖ ^ 2) : ℝ) : ℂ) =
      ((covol B)⁻¹ : ℝ) * ∑' k : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)) *
          (P.g (‖dvec B k‖ ^ 2) : ℂ) := by
  have h := (poisson_lattice B _ P.continuous_plane_f (quadDecay_radial P.decay_f)
    (by rw [P.fourier_fun]; exact quadDecay_radial P.decay_g) x).2.2
  rw [Complex.ofReal_tsum]
  rw [h]
  simp_rw [P.fourier]

end RadialPair

/-! ### Gaussians -/

lemma exp_le_quad {c : ℝ} (hc : 0 < c) : ∃ C, ∀ s, 0 ≤ s → Real.exp (-c * s) ≤ C / (1 + s) ^ 2 := by
  refine ⟨(1 + 2 / c) ^ 2, fun s hs => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h1 : 1 + c * s / 2 ≤ Real.exp (c * s / 2) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have h2 : (1 + s) ≤ (1 + 2 / c) * Real.exp (c * s / 2) := by
    have h3 : 1 + s ≤ (1 + 2 / c) * (1 + c * s / 2) := by
      have : (1 + 2 / c) * (1 + c * s / 2) = 1 + s + (c * s / 2 + 2 / c) := by
        field_simp; ring
      have : 0 ≤ c * s / 2 + 2 / c := by positivity
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, ← Real.exp_nat_mul] at h4
  have h5 : Real.exp (-c * s) * Real.exp (((2 : ℕ) : ℝ) * (c * s / 2)) = 1 := by
    rw [← Real.exp_add, show -c * s + ((2 : ℕ) : ℝ) * (c * s / 2) = 0 by push_cast; ring,
      Real.exp_zero]
  calc Real.exp (-c * s) * (1 + s) ^ 2
      ≤ Real.exp (-c * s) * ((1 + 2 / c) ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (c * s / 2))) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = (1 + 2 / c) ^ 2 * (Real.exp (-c * s) * Real.exp (((2 : ℕ) : ℝ) * (c * s / 2))) := by ring
    _ = (1 + 2 / c) ^ 2 := by rw [h5, mul_one]


lemma integral_gaussian_plane {c : ℝ} (hc : 0 < c) :
    ∫ x : Plane, Real.exp (-c * ‖x‖ ^ 2) = π / c := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) hc]
  simp

lemma integrable_gaussian_plane {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_gaussian_plane hc] at h0
  exact (div_pos Real.pi_pos hc).ne' h0

lemma fourier_cgaussian {c : ℂ} (hc : 0 < c.re) (ξ : Plane) :
    𝓕 (fun x : Plane => Complex.exp (-c * (‖x‖ : ℂ) ^ 2)) ξ =
      (π / c) * Complex.exp (-π ^ 2 * (‖ξ‖ : ℂ) ^ 2 / c) := by
  rw [fourier_gaussian_innerProductSpace (V := Plane) hc ξ]
  have hrank : (Module.finrank ℝ Plane : ℂ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hrank, Complex.cpow_one]

lemma fourier_gaussian_real {c : ℝ} (hc : 0 < c) (ξ : Plane) :
    𝓕 (fun x : Plane => (Real.exp (-c * ‖x‖ ^ 2) : ℂ)) ξ =
      ((π / c * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) / c) : ℝ) : ℂ) := by
  have hf : (fun x : Plane => (Real.exp (-c * ‖x‖ ^ 2) : ℂ)) =
      fun x : Plane => Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x; push_cast; ring_nf
  rw [hf, fourier_cgaussian (by simpa using hc) ξ]
  push_cast
  ring_nf

/-! ### The damped complex Gaussians `e^{-πθ|x|²} e^{πit|x|²}` -/

/-- `λ(t) = 1/(θ - it)`. -/
noncomputable def lam (θ t : ℝ) : ℂ := ((θ : ℂ) - t * Complex.I)⁻¹

/-- `z(t) = -1/(t + iθ) - iθ'`. -/
noncomputable def zz (θ θ' t : ℝ) : ℂ := -(((t : ℂ) + θ * Complex.I)⁻¹) - θ' * Complex.I

lemma den_ne {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : (t : ℂ) + θ * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hθ.ne' this

lemma den_ne' {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : (θ : ℂ) - t * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hθ.ne' this

lemma continuous_lam {θ : ℝ} (hθ : 0 < θ) : Continuous (lam θ) := by
  unfold lam
  exact Continuous.inv₀ (by fun_prop) (den_ne' hθ)

lemma continuous_zz {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) : Continuous (zz θ θ') := by
  unfold zz
  exact ((Continuous.inv₀ (by fun_prop) (den_ne hθ)).neg).sub continuous_const

lemma norm_lam_le {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : ‖lam θ t‖ ≤ θ⁻¹ := by
  unfold lam
  rw [norm_inv]
  refine inv_anti₀ hθ ?_
  have h := Complex.abs_re_le_norm ((θ : ℂ) - t * Complex.I)
  have e : ((θ : ℂ) - t * Complex.I).re = θ := by simp
  rw [e, abs_of_pos hθ] at h
  exact h

lemma norm_zz_le {θ : ℝ} (hθ : 0 < θ) (θ' t : ℝ) : ‖zz θ θ' t‖ ≤ θ⁻¹ + |θ'| := by
  unfold zz
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_inv]
    refine inv_anti₀ hθ ?_
    have h := Complex.abs_im_le_norm ((t : ℂ) + θ * Complex.I)
    have e : ((t : ℂ) + θ * Complex.I).im = θ := by simp
    rw [e, abs_of_pos hθ] at h
    exact h
  · simp

lemma zz_im (θ θ' t : ℝ) : (zz θ θ' t).im = θ / (t ^ 2 + θ ^ 2) - θ' := by
  unfold zz
  rw [Complex.sub_im, Complex.neg_im, Complex.inv_im]
  have h : Complex.normSq ((t : ℂ) + θ * Complex.I) = t ^ 2 + θ ^ 2 := by
    rw [Complex.normSq_add_mul_I]
  rw [h]
  simp [neg_div]

/-- The decay rate of `e^{πiz(t)s}` for `|t| ≤ τ`. -/
noncomputable def gap (θ θ' τ : ℝ) : ℝ := θ / (τ ^ 2 + θ ^ 2) - θ'

lemma gap_le_im {θ θ' τ t : ℝ} (hθ : 0 < θ) (ht : |t| ≤ τ) :
    gap θ θ' τ ≤ (zz θ θ' t).im := by
  rw [zz_im]
  unfold gap
  have h2 : t ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have : 0 < t ^ 2 + θ ^ 2 := by positivity
  exact sub_le_sub_right (div_le_div_of_nonneg_left hθ.le this (by linarith)) _

lemma norm_exp_piI_mul (w : ℂ) (s : ℝ) :
    ‖Complex.exp (π * Complex.I * w * s)‖ = Real.exp (-(π * w.im * s)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_wave_le {θ θ' τ t s : ℝ} (hθ : 0 < θ) (ht : |t| ≤ τ) (hs : 0 ≤ s) :
    ‖Complex.exp (π * Complex.I * zz θ θ' t * s)‖ ≤ Real.exp (-(π * gap θ θ' τ * s)) := by
  rw [norm_exp_piI_mul, Real.exp_le_exp]
  refine neg_le_neg ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gap_le_im hθ ht) Real.pi_pos.le) hs

lemma norm_wave_le' {θ θ' t s : ℝ} (hθ : 0 < θ) :
    ‖Complex.exp (π * Complex.I * zz θ θ' t * s)‖ ≤ Real.exp (π * (θ⁻¹ + |θ'|) * |s|) := by
  rw [norm_exp_piI_mul, Real.exp_le_exp]
  have h1 : |(zz θ θ' t).im| ≤ θ⁻¹ + |θ'| :=
    (Complex.abs_im_le_norm _).trans (norm_zz_le hθ θ' t)
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) (abs_nonneg _)

/-- The damped complex Gaussian with frequency `t`. -/
noncomputable def damped (θ t : ℝ) (x : Plane) : ℂ :=
  (Real.exp (-(π * θ) * ‖x‖ ^ 2) : ℂ) *
    Complex.exp (π * Complex.I * t * (‖x‖ ^ 2 : ℝ))

lemma damped_eq (θ t : ℝ) (x : Plane) :
    damped θ t x = Complex.exp (-((π : ℂ) * ((θ : ℂ) - t * Complex.I)) * (‖x‖ : ℂ) ^ 2) := by
  unfold damped
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_damped (θ t : ℝ) (x : Plane) : ‖damped θ t x‖ = Real.exp (-(π * θ) * ‖x‖ ^ 2) := by
  unfold damped
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_exp_piI_mul]
  simp

lemma continuous_damped (θ : ℝ) : Continuous (fun q : ℝ × Plane => damped θ q.1 q.2) := by
  unfold damped
  fun_prop

lemma integrable_damped {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : Integrable (damped θ t) := by
  refine (integrable_gaussian_plane (mul_pos Real.pi_pos hθ)).mono' ?_
    (Eventually.of_forall fun x => le_of_eq (norm_damped θ t x))
  unfold damped
  exact (by fun_prop : Continuous fun x : Plane => (Real.exp (-(π * θ) * ‖x‖ ^ 2) : ℂ) *
    Complex.exp (π * Complex.I * t * (‖x‖ ^ 2 : ℝ))).aestronglyMeasurable

/-- The Fourier transform of a damped Gaussian (the Fourier pair of Lemma 4.1). -/
lemma fourier_damped {θ : ℝ} (θ' : ℝ) (hθ : 0 < θ) (t : ℝ) (ξ : Plane) :
    𝓕 (damped θ t) ξ = lam θ t *
      ((Real.exp (-(π * θ') * ‖ξ‖ ^ 2) : ℂ) *
        Complex.exp (π * Complex.I * zz θ θ' t * (‖ξ‖ ^ 2 : ℝ))) := by
  have hf : damped θ t =
      fun x : Plane => Complex.exp (-((π : ℂ) * ((θ : ℂ) - t * Complex.I)) * (‖x‖ : ℂ) ^ 2) :=
    funext (damped_eq θ t)
  have hre : 0 < ((π : ℂ) * ((θ : ℂ) - t * Complex.I)).re := by
    simpa [Complex.mul_re] using mul_pos Real.pi_pos hθ
  rw [hf, fourier_cgaussian hre]
  have hd := den_ne' hθ t
  have hd2 := den_ne hθ t
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  · unfold lam
    rw [div_mul_cancel_left₀ hπ]
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have key : Complex.I * zz θ θ' t = θ' - ((θ : ℂ) - t * Complex.I)⁻¹ := by
      have h1 : ((θ : ℂ) - t * Complex.I)⁻¹ = Complex.I * ((t : ℂ) + θ * Complex.I)⁻¹ := by
        have h2 : (θ : ℂ) - t * Complex.I = -Complex.I * ((t : ℂ) + θ * Complex.I) := by
          linear_combination (θ : ℂ) * Complex.I_mul_I
        rw [h2, mul_inv, inv_neg, Complex.inv_I, neg_neg]
      unfold zz
      rw [h1]
      linear_combination (-(θ' : ℂ)) * Complex.I_mul_I
    have e : (π : ℂ) * Complex.I * zz θ θ' t * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        (π : ℂ) * (θ' - ((θ : ℂ) - t * Complex.I)⁻¹) * (‖ξ‖ : ℂ) ^ 2 := by
      rw [mul_assoc (π : ℂ) Complex.I, key]; push_cast; ring
    rw [e]
    push_cast
    field_simp
    ring

end SQ
