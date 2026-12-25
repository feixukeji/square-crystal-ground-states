import SQ.Interp.Family

/-!
# The interpolation system

Unknowns are `ℓ¹` sequences of node coefficients, one for each block.  A block is a residue
family, a pair of dampings `(θ, θ')` and finitely many free data; blocks are coupled by the
Fourier kernels `K` through a matrix of constants.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

namespace SQ

namespace Family

variable (F : Family)

/-! ### Waves -/

noncomputable def wave (s t : ℝ) : ℂ := Complex.exp (π * Complex.I * t * s)
noncomputable def dwave (s t : ℝ) : ℂ := π * Complex.I * t * Complex.exp (π * Complex.I * t * s)

lemma continuous_wave (s : ℝ) : Continuous (wave s) := by unfold wave; fun_prop
lemma continuous_dwave (s : ℝ) : Continuous (dwave s) := by unfold dwave; fun_prop

lemma hasDerivAt_cexp_mul (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * s)) s := by
  have h : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
  exact h.cexp.congr_deriv (mul_comm _ _)

lemma hasDerivAt_wave (s t : ℝ) : HasDerivAt (fun s => wave s t) (dwave s t) s :=
  hasDerivAt_cexp_mul _ s

lemma norm_wave (s t : ℝ) : ‖wave s t‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_dwave_le {s t B : ℝ} (ht : |t| ≤ B) : ‖dwave s t‖ ≤ π * B := by
  have h : ‖dwave s t‖ = π * |t| * ‖wave s t‖ := by
    unfold dwave wave
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one]
  rw [h, norm_wave, mul_one]
  exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le

noncomputable def kwave (θ θ' s t : ℝ) : ℂ :=
  lam θ t * Complex.exp (π * Complex.I * zz θ θ' t * s)
noncomputable def dkwave (θ θ' s t : ℝ) : ℂ :=
  lam θ t * (π * Complex.I * zz θ θ' t * Complex.exp (π * Complex.I * zz θ θ' t * s))

lemma continuous_kwave {θ : ℝ} (hθ : 0 < θ) (θ' s : ℝ) : Continuous (kwave θ θ' s) := by
  unfold kwave
  exact (continuous_lam hθ).mul
    (Complex.continuous_exp.comp ((continuous_const.mul (continuous_zz hθ θ')).mul continuous_const))

lemma continuous_dkwave {θ : ℝ} (hθ : 0 < θ) (θ' s : ℝ) : Continuous (dkwave θ θ' s) := by
  unfold dkwave
  have h1 := continuous_zz hθ θ'
  exact (continuous_lam hθ).mul ((continuous_const.mul h1).mul
    (Complex.continuous_exp.comp ((continuous_const.mul h1).mul continuous_const)))

lemma hasDerivAt_kwave (θ θ' s t : ℝ) :
    HasDerivAt (fun s => kwave θ θ' s t) (dkwave θ θ' s t) s :=
  (hasDerivAt_cexp_mul _ s).const_mul _

lemma norm_kwave_le {θ θ' τ s t : ℝ} (hθ : 0 < θ) (ht : |t| ≤ τ) (hs : 0 ≤ s) :
    ‖kwave θ θ' s t‖ ≤ θ⁻¹ * Real.exp (-(π * gap θ θ' τ * s)) := by
  unfold kwave
  rw [norm_mul]
  exact mul_le_mul (norm_lam_le hθ t) (norm_wave_le hθ ht hs) (norm_nonneg _)
    (inv_nonneg.mpr hθ.le)

lemma norm_dkwave_le {θ θ' τ s t : ℝ} (hθ : 0 < θ) (ht : |t| ≤ τ) (hs : 0 ≤ s) :
    ‖dkwave θ θ' s t‖ ≤ θ⁻¹ * (π * (θ⁻¹ + |θ'|) * Real.exp (-(π * gap θ θ' τ * s))) := by
  unfold dkwave
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  refine mul_le_mul (norm_lam_le hθ t) ?_ (by positivity) (inv_nonneg.mpr hθ.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_zz_le hθ θ' t) Real.pi_pos.le)
    (norm_wave_le hθ ht hs) (norm_nonneg _) (by positivity)

/-! ### The three kinds of basis atoms -/

noncomputable def A0 : F.Atom where
  μ := Measure.dirac 1
  fin := inferInstance
  supp := by
    rw [ae_dirac_eq]
    exact (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  h ε _ := F.coef ε
  cont _ := continuous_const

/-- `Π(s)/(s - m)`. -/
noncomputable def A1 (m : ℝ) : F.Atom where
  μ := volume.restrict (Ioc 0 1)
  fin := inferInstance
  supp := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    exact ⟨hu.1.le, hu.2⟩
  h ε u := F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε)
    * Complex.exp (-(π * Complex.I * F.freq ε * m) * u)
  cont _ := by fun_prop

/-- `Π(s)/(s - m)²`. -/
noncomputable def A2 (m : ℝ) : F.Atom where
  μ := volume.restrict (Ioc 0 1)
  fin := inferInstance
  supp := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    exact ⟨hu.1.le, hu.2⟩
  h ε u := F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε) ^ 2
    * ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * Complex.I * F.freq ε * m) * u)
  cont _ := by fun_prop

/-- A uniform bound for the total variation of the basis. -/
noncomputable def Mb : ℝ := (∑ ε : F.Mode, ‖F.coef ε‖) * (1 + π * F.band + (π * F.band) ^ 2)

lemma Mb_nonneg : 0 ≤ F.Mb := by
  have := F.band_nonneg
  unfold Mb
  have h : 0 ≤ ∑ ε : F.Mode, ‖F.coef ε‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  positivity

lemma norm_piI_freq (ε : F.Mode) : ‖(π : ℂ) * Complex.I * F.freq ε‖ ≤ π * F.band := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one]
  exact mul_le_mul_of_nonneg_left (F.abs_freq_le ε) Real.pi_pos.le

lemma norm_cexp_phase (ε : F.Mode) (m : ℝ) :
    ‖Complex.exp (π * Complex.I * F.freq ε * m)‖ = 1 := norm_wave m (F.freq ε)

lemma norm_cexp_phase' (ε : F.Mode) (m u : ℝ) :
    ‖Complex.exp (-(π * Complex.I * F.freq ε * m) * u)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma mass_of_bound (A : F.Atom) (hμ : A.μ.real univ ≤ 1) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 + π * F.band + (π * F.band) ^ 2)
    (h : ∀ ε, ∀ᵐ u ∂A.μ, ‖A.h ε u‖ ≤ ‖F.coef ε‖ * c) : A.mass ≤ F.Mb := by
  unfold Atom.mass Mb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun ε _ => ?_)
  refine (integral_mono_ae (A.integrable_of_cont (A.cont ε)).norm
    (integrable_const (‖F.coef ε‖ * c)) (h ε)).trans ?_
  rw [MeasureTheory.integral_const, smul_eq_mul]
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hc0) hμ).trans ?_
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

lemma mass_A0 : F.A0.mass ≤ F.Mb := by
  have := F.band_nonneg
  have h1 : 0 ≤ π * F.band := by positivity
  refine F.mass_of_bound F.A0 (by simp [A0, measureReal_def]) 1 zero_le_one
    (by nlinarith) (fun ε => Eventually.of_forall fun u => ?_)
  rw [mul_one]; exact le_rfl

lemma vol_Ioc_le : (volume.restrict (Ioc (0 : ℝ) 1)).real univ ≤ 1 := by
  simp [measureReal_def]

lemma mass_A1 (m : ℝ) : (F.A1 m).mass ≤ F.Mb := by
  have := F.band_nonneg
  have h1 : 0 ≤ π * F.band := by positivity
  refine F.mass_of_bound (F.A1 m) vol_Ioc_le (π * F.band) h1 (by nlinarith)
    (fun ε => Eventually.of_forall fun u => ?_)
  show ‖F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε)
    * Complex.exp (-(π * Complex.I * F.freq ε * m) * u)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, F.norm_cexp_phase, F.norm_cexp_phase', mul_one, mul_one]
  exact mul_le_mul_of_nonneg_left (F.norm_piI_freq ε) (norm_nonneg _)

lemma mass_A2 (m : ℝ) : (F.A2 m).mass ≤ F.Mb := by
  have := F.band_nonneg
  have h1 : 0 ≤ π * F.band := by positivity
  refine F.mass_of_bound (F.A2 m) vol_Ioc_le ((π * F.band) ^ 2) (sq_nonneg _) (by nlinarith) ?_
  intro ε
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
  show ‖F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε) ^ 2
    * ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * Complex.I * F.freq ε * m) * u)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_mul, F.norm_cexp_phase, F.norm_cexp_phase', mul_one,
    mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (F.coef ε))
  refine (mul_le_of_le_one_right (sq_nonneg _) (by linarith [hu.1])).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg ((π : ℂ) * Complex.I * F.freq ε)) (F.norm_piI_freq ε) 2

/-! ### The basis identities -/

lemma integral_one_sub_mul_exp (a : ℂ) :
    a ^ 2 * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (a * u) = Complex.exp a - 1 - a := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (((1 - u : ℝ) : ℂ) * a + 1) * Complex.exp (a * u))
      (a ^ 2 * (((1 - u : ℝ) : ℂ) * Complex.exp (a * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ)) (-1) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).ofReal_comp
    refine (((h1.mul_const a).add_const 1).mul (hasDerivAt_cexp_mul a u)).congr_deriv ?_
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous fun u : ℝ =>
        a ^ 2 * (((1 - u : ℝ) : ℂ) * Complex.exp (a * u))).intervalIntegrable _ _)]
  simp
  ring

lemma integral_exp_mul_unit (a : ℂ) :
    a * ∫ u in (0 : ℝ)..1, Complex.exp (a * u) = Complex.exp a - 1 := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_cexp_mul a u)
      ((by fun_prop : Continuous fun u : ℝ => a * Complex.exp (a * u)).intervalIntegrable _ _)]
  simp

lemma app_A0 (s : ℝ) : F.A0.app (wave s) = F.Pi s := by
  rw [F.Pi_expand]
  unfold Atom.app A0
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp [wave]

lemma app_A0_dwave (s : ℝ) : F.A0.app (dwave s) =
    ∑ ε : F.Mode, F.coef ε * (π * Complex.I * F.freq ε) *
      Complex.exp (π * Complex.I * F.freq ε * s) := by
  unfold Atom.app A0
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp [dwave, mul_assoc]

lemma app_A2_identity {m : ℝ} (hm : F.IsZero m) (s : ℝ) :
    ((s - m : ℝ) : ℂ) ^ 2 * (F.A2 m).app (wave s) = F.Pi s := by
  have term : ∀ ε : F.Mode, ((s - m : ℝ) : ℂ) ^ 2 *
      (∫ u, (F.A2 m).h ε u * wave s (F.freq ε * u) ∂(F.A2 m).μ) =
      F.coef ε * Complex.exp (π * Complex.I * F.freq ε * s)
      - F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m)
      - ((s - m : ℝ) : ℂ) * (F.coef ε * (π * Complex.I * F.freq ε) *
          Complex.exp (π * Complex.I * F.freq ε * m)) := by
    intro ε
    set a : ℂ := π * Complex.I * F.freq ε * ((s - m : ℝ) : ℂ) with ha
    have e : (∫ u, (F.A2 m).h ε u * wave s (F.freq ε * u) ∂(F.A2 m).μ) =
        F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε) ^ 2 *
          ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (a * u) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε) ^ 2
          * ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * Complex.I * F.freq ε * m) * u)
          * wave s (F.freq ε * u) = _
      unfold wave
      have e2 : Complex.exp (a * u) = Complex.exp (-(π * Complex.I * F.freq ε * m) * u)
          * Complex.exp (π * Complex.I * ((F.freq ε * u : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; rw [ha]; push_cast; ring
      simp only [e2]
      ring
    have h := integral_one_sub_mul_exp a
    have h2 : Complex.exp (π * Complex.I * F.freq ε * m) * Complex.exp a =
        Complex.exp (π * Complex.I * F.freq ε * s) := by
      rw [← Complex.exp_add]; congr 1; rw [ha]; push_cast; ring
    rw [e]
    calc ((s - m : ℝ) : ℂ) ^ 2 * (F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) *
            (π * Complex.I * F.freq ε) ^ 2 *
            ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (a * u))
        = F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) *
            (a ^ 2 * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (a * u)) := by
          rw [ha]; ring
      _ = _ := by
          rw [h, ← h2, ha]; ring
  unfold Atom.app
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun ε _ => term ε), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, F.sum_coef_zero hm, F.sum_coef_deriv_zero hm,
    ← F.Pi_expand, mul_zero, sub_zero, sub_zero]

lemma app_A1_identity {m : ℝ} (hm : F.IsZero m) (s : ℝ) :
    ((s - m : ℝ) : ℂ) * (F.A1 m).app (wave s) = F.Pi s := by
  have term : ∀ ε : F.Mode, ((s - m : ℝ) : ℂ) *
      (∫ u, (F.A1 m).h ε u * wave s (F.freq ε * u) ∂(F.A1 m).μ) =
      F.coef ε * Complex.exp (π * Complex.I * F.freq ε * s)
      - F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) := by
    intro ε
    set a : ℂ := π * Complex.I * F.freq ε * ((s - m : ℝ) : ℂ) with ha
    have e : (∫ u, (F.A1 m).h ε u * wave s (F.freq ε * u) ∂(F.A1 m).μ) =
        F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε) *
          ∫ u in (0 : ℝ)..1, Complex.exp (a * u) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) * (π * Complex.I * F.freq ε)
          * Complex.exp (-(π * Complex.I * F.freq ε * m) * u) * wave s (F.freq ε * u) = _
      unfold wave
      have e2 : Complex.exp (a * u) = Complex.exp (-(π * Complex.I * F.freq ε * m) * u)
          * Complex.exp (π * Complex.I * ((F.freq ε * u : ℝ) : ℂ) * s) := by
        rw [← Complex.exp_add]; congr 1; rw [ha]; push_cast; ring
      simp only [e2]
      ring
    have h := integral_exp_mul_unit a
    have h2 : Complex.exp (π * Complex.I * F.freq ε * m) * Complex.exp a =
        Complex.exp (π * Complex.I * F.freq ε * s) := by
      rw [← Complex.exp_add]; congr 1; rw [ha]; push_cast; ring
    rw [e]
    calc ((s - m : ℝ) : ℂ) * (F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) *
            (π * Complex.I * F.freq ε) * ∫ u in (0 : ℝ)..1, Complex.exp (a * u))
        = F.coef ε * Complex.exp (π * Complex.I * F.freq ε * m) *
            (a * ∫ u in (0 : ℝ)..1, Complex.exp (a * u)) := by rw [ha]; ring
      _ = _ := by rw [h, ← h2]; ring
  unfold Atom.app
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun ε _ => term ε), Finset.sum_sub_distrib,
    F.sum_coef_zero hm, ← F.Pi_expand, sub_zero]

lemma hasDerivAt_atom_wave (A : F.Atom) (s : ℝ) :
    HasDerivAt (fun s => A.app (wave s)) (A.app (dwave s)) s :=
  A.hasDerivAt_app wave dwave continuous_wave continuous_dwave hasDerivAt_wave s (π * F.band)
    (fun _ _ _ ht => norm_dwave_le ht)

lemma continuous_atom_wave (A : F.Atom) : Continuous (fun s => A.app (wave s)) :=
  continuous_iff_continuousAt.mpr fun s => (F.hasDerivAt_atom_wave A s).continuousAt

lemma eq_of_eq_off {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (m : ℝ)
    (h : ∀ s, s ≠ m → f s = g s) : f = g :=
  Continuous.ext_on (dense_compl_singleton m) hf hg (fun s hs => h s hs)

/-- `Π(s)/(s - r_j)²` as a real function. -/
noncomputable def Es (j : Fin F.k) (s : ℝ) : ℝ := ((F.A2 (F.r j)).app (wave s)).re

lemma isZero_r (j : Fin F.k) : F.IsZero (F.r j) := ⟨j, 0, by simp⟩

lemma app_A2_r_eq (j : Fin F.k) (s : ℝ) : (F.A2 (F.r j)).app (wave s) =
    (((2 * π / F.P * Real.sinc (π * (s - F.r j) / F.P)) ^ 2 *
      ∏ i ∈ Finset.univ.erase j, (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2 : ℝ) : ℂ) := by
  have h : (fun s => (F.A2 (F.r j)).app (wave s)) =
      fun s => (((2 * π / F.P * Real.sinc (π * (s - F.r j) / F.P)) ^ 2 *
        ∏ i ∈ Finset.univ.erase j, (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2 : ℝ) : ℂ) := by
    refine eq_of_eq_off (F.continuous_atom_wave _) ?_ (F.r j) (fun s hs => ?_)
    · refine Complex.continuous_ofReal.comp (Continuous.mul ?_ (by fun_prop))
      exact (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).pow 2
    have hs' : s - F.r j ≠ 0 := sub_ne_zero.mpr hs
    have hP := F.hP.ne'
    have h1 := F.app_A2_identity (F.isZero_r j) s
    have h2 : (((s - F.r j : ℝ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs')
    have h3 : F.Pi s = (s - F.r j) ^ 2 * ((2 * π / F.P * Real.sinc (π * (s - F.r j) / F.P)) ^ 2 *
        ∏ i ∈ Finset.univ.erase j, (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2) := by
      have e : 2 * Real.sin (π * (s - F.r j) / F.P) =
          (s - F.r j) * (2 * π / F.P * Real.sinc (π * (s - F.r j) / F.P)) := by
        have hx : π * (s - F.r j) / F.P ≠ 0 :=
          div_ne_zero (mul_ne_zero Real.pi_ne_zero hs') hP
        rw [Real.sinc_of_ne_zero hx]
        have := Real.pi_ne_zero
        field_simp
      unfold Pi
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => (2 * Real.sin (π * (s - F.r i) / F.P)) ^ 2) (Finset.mem_univ j), e]
      ring
    refine mul_left_cancel₀ h2 ?_
    rw [h1, h3]
    push_cast
    ring
  exact congrFun h s

lemma app_A2_r_re (j : Fin F.k) (s : ℝ) : (F.A2 (F.r j)).app (wave s) = (F.Es j s : ℂ) := by
  unfold Es
  rw [F.app_A2_r_eq, Complex.ofReal_re]

/-- `ω_j = Π''(r_j)/2`. -/
noncomputable def om (j : Fin F.k) : ℝ := F.Es j (F.r j)

lemma om_pos (j : Fin F.k) : 0 < F.om j := by
  unfold om Es
  rw [F.app_A2_r_eq, Complex.ofReal_re, sub_self, mul_zero, zero_div, Real.sinc_zero, mul_one]
  have hP := F.hP
  have hπ := Real.pi_pos
  refine mul_pos (by positivity) (Finset.prod_pos (fun i hi => ?_))
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  have hne : F.r j - F.r i ≠ 0 := sub_ne_zero.mpr (fun h => hij (F.r_inj h).symm)
  have h1 : -F.P < F.r j - F.r i := by linarith [F.r_lt i, F.r_nonneg j]
  have h2 : F.r j - F.r i < F.P := by linarith [F.r_lt j, F.r_nonneg i]
  have hsin : Real.sin (π * (F.r j - F.r i) / F.P) ≠ 0 := by
    intro h0
    have hx1 : -π < π * (F.r j - F.r i) / F.P := by
      rw [lt_div_iff₀ hP]; nlinarith
    have hx2 : π * (F.r j - F.r i) / F.P < π := by
      rw [div_lt_iff₀ hP]; nlinarith
    have := (Real.sin_eq_zero_iff_of_lt_of_lt hx1 hx2).mp h0
    rcases div_eq_zero_iff.mp this with h | h
    · exact hne ((mul_eq_zero.mp h).resolve_left hπ.ne')
    · exact hP.ne' h
  exact pow_two_pos_of_ne_zero (mul_ne_zero two_ne_zero hsin)

noncomputable def dEs (j : Fin F.k) (s : ℝ) : ℝ := ((F.A2 (F.r j)).app (dwave s)).re

lemma hasDerivAt_Es (j : Fin F.k) (s : ℝ) : HasDerivAt (F.Es j) (F.dEs j s) s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (F.hasDerivAt_atom_wave _ s)

lemma app_A2_r_dwave (j : Fin F.k) (s : ℝ) : (F.A2 (F.r j)).app (dwave s) = (F.dEs j s : ℂ) := by
  have h1 := F.hasDerivAt_atom_wave (F.A2 (F.r j)) s
  have e : (fun s => (F.A2 (F.r j)).app (wave s)) = fun s => (F.Es j s : ℂ) :=
    funext (F.app_A2_r_re j)
  rw [e] at h1
  exact h1.unique (F.hasDerivAt_Es j s).ofReal_comp

noncomputable def gam (j : Fin F.k) : ℝ := F.dEs j (F.r j) / F.om j

/-- Periodicity of the basis. -/
lemma app_A2_shift (j : Fin F.k) (z : ℤ) (s : ℝ) :
    (F.A2 (F.r j + z * F.P)).app (wave s) = (F.A2 (F.r j)).app (wave (s - z * F.P)) := by
  have hm : F.IsZero (F.r j + z * F.P) := ⟨j, z, rfl⟩
  have h : (fun s => (F.A2 (F.r j + z * F.P)).app (wave s)) =
      fun s => (F.A2 (F.r j)).app (wave (s - z * F.P)) := by
    refine eq_of_eq_off (F.continuous_atom_wave _)
      ((F.continuous_atom_wave _).comp (continuous_id.sub continuous_const))
      (F.r j + z * F.P) (fun s hs => ?_)
    have h2 : (((s - (F.r j + z * F.P) : ℝ) : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast sub_ne_zero.mpr hs)
    refine mul_left_cancel₀ h2 ?_
    rw [F.app_A2_identity hm]
    have h3 := F.app_A2_identity (F.isZero_r j) (s - z * F.P)
    rw [F.Pi_periodic] at h3
    rw [show s - (F.r j + z * F.P) = s - z * F.P - F.r j by ring, h3]
  exact congrFun h s

lemma app_A1_eq {m : ℝ} (hm : F.IsZero m) (s : ℝ) :
    (F.A1 m).app (wave s) = ((s - m : ℝ) : ℂ) * (F.A2 m).app (wave s) := by
  have h : (fun s => (F.A1 m).app (wave s)) =
      fun s => ((s - m : ℝ) : ℂ) * (F.A2 m).app (wave s) := by
    refine eq_of_eq_off (F.continuous_atom_wave _)
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
        (F.continuous_atom_wave _)) m (fun s hs => ?_)
    have h2 : (((s - m : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
    refine mul_left_cancel₀ h2 ?_
    rw [F.app_A1_identity hm, ← mul_assoc, ← sq, F.app_A2_identity hm]
  exact congrFun h s

lemma hasDerivAt_sub_ofReal (m s : ℝ) : HasDerivAt (fun s : ℝ => ((s - m : ℝ) : ℂ)) 1 s := by
  simpa using ((hasDerivAt_id s).sub_const m).ofReal_comp

/-- Jets of the basis at a zero `n` of `Π`. -/
lemma jets_A2 {m n : ℝ} (hm : F.IsZero m) (hn : F.IsZero n) (hmn : n ≠ m) :
    (F.A2 m).app (wave n) = 0 ∧ (F.A2 m).app (dwave n) = 0 := by
  have hne : (((n - m : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
  have h0 : (F.A2 m).app (wave n) = 0 := by
    have h := F.app_A2_identity hm n
    rw [(F.Pi_zero_deriv hn).1, Complex.ofReal_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hne)
  refine ⟨h0, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => ((s - m : ℝ) : ℂ) ^ 2 * (F.A2 m).app (wave s))
      (((n - m : ℝ) : ℂ) ^ 2 * (F.A2 m).app (dwave n)) n := by
    refine (((hasDerivAt_sub_ofReal m n).pow 2).mul (F.hasDerivAt_atom_wave _ n)).congr_deriv ?_
    simp [h0]
  have h2 : HasDerivAt (fun s : ℝ => ((s - m : ℝ) : ℂ) ^ 2 * (F.A2 m).app (wave s)) 0 n := by
    have e : (fun s : ℝ => ((s - m : ℝ) : ℂ) ^ 2 * (F.A2 m).app (wave s)) =
        fun s => (F.Pi s : ℂ) := funext (F.app_A2_identity hm)
    rw [e]
    simpa using (F.Pi_zero_deriv hn).2.ofReal_comp
  exact (mul_eq_zero.mp (h1.unique h2)).resolve_left (pow_ne_zero _ hne)

lemma jets_A1 {m : ℝ} (hm : F.IsZero m) (n : ℝ) :
    (F.A1 m).app (wave n) = ((n - m : ℝ) : ℂ) * (F.A2 m).app (wave n) ∧
    (F.A1 m).app (dwave n) =
      (F.A2 m).app (wave n) + ((n - m : ℝ) : ℂ) * (F.A2 m).app (dwave n) := by
  refine ⟨F.app_A1_eq hm n, ?_⟩
  have h1 := F.hasDerivAt_atom_wave (F.A1 m) n
  have e : (fun s => (F.A1 m).app (wave s)) =
      fun s => ((s - m : ℝ) : ℂ) * (F.A2 m).app (wave s) := funext (F.app_A1_eq hm)
  rw [e] at h1
  have h2 := (hasDerivAt_sub_ofReal m n).mul (F.hasDerivAt_atom_wave (F.A2 m) n)
  rw [one_mul] at h2
  exact h1.unique h2

lemma jets_A2_self (j : Fin F.k) (z : ℤ) :
    (F.A2 (F.r j + z * F.P)).app (wave (F.r j + z * F.P)) = F.om j ∧
    (F.A2 (F.r j + z * F.P)).app (dwave (F.r j + z * F.P)) = F.gam j * F.om j := by
  have e0 : F.r j + z * F.P - z * F.P = F.r j := by ring
  constructor
  · rw [F.app_A2_shift, e0, F.app_A2_r_re]; rfl
  · have h1 := F.hasDerivAt_atom_wave (F.A2 (F.r j + z * F.P)) (F.r j + z * F.P)
    have e : (fun s => (F.A2 (F.r j + z * F.P)).app (wave s)) =
        fun s => (F.A2 (F.r j)).app (wave (s - z * F.P)) := funext (F.app_A2_shift j z)
    rw [e] at h1
    have h2 := F.hasDerivAt_atom_wave (F.A2 (F.r j)) (F.r j + z * F.P - z * F.P)
    have h3 := h2.comp_sub_const (F.r j + z * F.P) (z * F.P)
    rw [h1.unique h3, e0, F.app_A2_r_dwave]
    unfold gam
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (F.om_pos j).ne']

/-! ### Nodes and free data -/

/-- The positive zeros of `Π`, listed as `r_j + n P`. -/
def Node := {p : Fin F.k × ℕ // 0 < F.r p.1 + p.2 * F.P}

instance : Countable F.Node := by unfold Node; infer_instance
noncomputable instance : DecidableEq F.Node := by unfold Node; infer_instance

variable {F}

noncomputable def nval (n : F.Node) : ℝ := F.r n.1.1 + (n.1.2 : ℤ) * F.P
def nres (n : F.Node) : Fin F.k := n.1.1

lemma nval_pos (n : F.Node) : 0 < nval n := by
  unfold nval; push_cast; exact n.2

lemma isZero_nval (n : F.Node) : F.IsZero (nval n) := ⟨n.1.1, n.1.2, rfl⟩

lemma nval_injective : Function.Injective (nval (F := F)) := by
  rintro ⟨⟨j, a⟩, ha⟩ ⟨⟨j', b⟩, hb⟩ h
  unfold nval at h
  simp only [Int.cast_natCast] at h
  have hP := F.hP
  have hab : a = b := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      nlinarith [F.r_lt j, F.r_nonneg j']
    · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      nlinarith [F.r_lt j', F.r_nonneg j]
  subst hab
  have hj : j = j' := F.r_inj (by linarith)
  subst hj
  rfl

lemma summable_exp_nval {c : ℝ} (hc : 0 < c) :
    Summable (fun p : F.Node × Bool => Real.exp (-c * nval p.1)) := by
  have hP := F.hP
  have hg : Summable (fun n : ℕ => Real.exp (-(c * F.P) * n)) := by
    have he : Real.exp (-(c * F.P)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (mul_pos hc hP)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le he).congr (fun n => ?_)
    rw [← Real.exp_nat_mul, mul_comm]
  have hpair : Summable (fun q : Fin F.k × ℕ => Real.exp (-(c * F.P) * q.2)) := by
    refine (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
      ⟨fun _ => hg, Summable.of_finite⟩
  have h1 : Summable (fun n : F.Node => Real.exp (-c * nval n)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (hpair.comp_injective (i := fun n : F.Node => n.1) Subtype.val_injective)
    rw [Function.comp_apply, Real.exp_le_exp]
    unfold nval
    push_cast
    nlinarith [F.r_nonneg n.1.1, mul_nonneg hc.le (F.r_nonneg n.1.1)]
  refine (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
    ⟨fun _ => Summable.of_finite, ?_⟩
  simpa only [tsum_bool, Pi.add_apply] using h1.add h1

variable (F)

/-- Free data of a block: the constant `C` and `(c, d)` at finitely many zeros `≤ 0`. -/
structure FreeData where
  C : ℝ
  K : ℕ
  node : Fin K → ℝ
  zero : ∀ i, F.IsZero (node i)
  nonpos : ∀ i, node i ≤ 0
  c : Fin K → ℝ
  d : Fin K → ℝ

/-- The space of node coefficients. -/
abbrev Xsp := lp (fun _ : F.Node × Bool => ℝ) 1

variable {F}

lemma Xsp_summable (x : F.Xsp) : Summable (fun p => |x p|) := by
  have h := (lp.memℓp x).summable (p := 1) (by norm_num)
  simpa using h

lemma Xsp_norm (x : F.Xsp) : ‖x‖ = ∑' p, |x p| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs]

noncomputable def fixSpec (D : F.FreeData) : F.Spec (Unit ⊕ Fin D.K × Bool) where
  c := Sum.elim (fun _ => D.C) (fun p => if p.2 then D.d p.1 else D.c p.1)
  A := Sum.elim (fun _ => F.A0) (fun p => if p.2 then F.A1 (D.node p.1) else F.A2 (D.node p.1))
  M := F.Mb
  mass_le := by
    rintro (u | ⟨i, b⟩)
    · exact F.mass_A0
    · cases b
      exacts [F.mass_A2 _, F.mass_A1 _]
  summable := Summable.of_finite

noncomputable def serSpec (x : F.Xsp) : F.Spec (F.Node × Bool) where
  c p := x p
  A p := if p.2 then F.A1 (nval p.1) else F.A2 (nval p.1)
  M := F.Mb
  mass_le := by
    rintro ⟨n, b⟩
    cases b
    exacts [F.mass_A2 _, F.mass_A1 _]
  summable := Xsp_summable x

/-- Value of the combination at a family of test functions. -/
noncomputable def val (D : F.FreeData) (x : F.Xsp) (Φ : ℝ → ℂ) : ℝ :=
  ((fixSpec D).app Φ).re + ((serSpec x).app Φ).re

/-- `p(s)`. -/
noncomputable def pv (D : F.FreeData) (x : F.Xsp) (s : ℝ) : ℝ := val D x (wave s)
noncomputable def dpv (D : F.FreeData) (x : F.Xsp) (s : ℝ) : ℝ := val D x (dwave s)
/-- `(K p)(s)`. -/
noncomputable def kpv (θ θ' : ℝ) (D : F.FreeData) (x : F.Xsp) (s : ℝ) : ℝ := val D x (kwave θ θ' s)
noncomputable def dkpv (θ θ' : ℝ) (D : F.FreeData) (x : F.Xsp) (s : ℝ) : ℝ :=
  val D x (dkwave θ θ' s)

lemma hasDerivAt_pv (D : F.FreeData) (x : F.Xsp) (s : ℝ) :
    HasDerivAt (pv D x) (dpv D x s) s := by
  have h : ∀ {I : Type} [Countable I] (S : F.Spec I),
      HasDerivAt (fun s => (S.app (wave s)).re) (S.app (dwave s)).re s := by
    intro I _ S
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (S.hasDerivAt_app wave dwave continuous_wave continuous_dwave hasDerivAt_wave s
        (π * F.band) (fun _ _ _ ht => norm_dwave_le ht))
  exact (h _).add (h _)

lemma hasDerivAt_kpv {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (D : F.FreeData) (x : F.Xsp) (s : ℝ) :
    HasDerivAt (kpv θ θ' D x) (dkpv θ θ' D x s) s := by
  set Z := θ⁻¹ + |θ'| with hZ
  have hB : ∀ s' ∈ Metric.ball s 2, ∀ t : ℝ, |t| ≤ F.band →
      ‖dkwave θ θ' s' t‖ ≤ θ⁻¹ * (π * Z * Real.exp (π * Z * (|s| + 2))) := by
    intro s' hs' t _
    have hZ0 : 0 ≤ Z := by rw [hZ]; have := inv_nonneg.mpr hθ.le; positivity
    have h1 : |s'| ≤ |s| + 2 := by
      have h2 : |s' - s| < 2 := by rwa [Metric.mem_ball, Real.dist_eq] at hs'
      have := abs_sub_abs_le_abs_sub s' s
      linarith
    unfold dkwave
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    refine mul_le_mul (norm_lam_le hθ t) ?_ (by positivity) (inv_nonneg.mpr hθ.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_zz_le hθ θ' t) Real.pi_pos.le)
      ((norm_wave_le' hθ).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
      (mul_nonneg Real.pi_pos.le hZ0)
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg Real.pi_pos.le hZ0)
  have h : ∀ {I : Type} [Countable I] (S : F.Spec I),
      HasDerivAt (fun s => (S.app (kwave θ θ' s)).re) (S.app (dkwave θ θ' s)).re s := by
    intro I _ S
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (S.hasDerivAt_app (kwave θ θ') (dkwave θ θ') (continuous_kwave hθ θ')
        (continuous_dkwave hθ θ') (hasDerivAt_kwave θ θ') s _ hB)
  exact (h _).add (h _)

lemma continuous_pv (D : F.FreeData) (x : F.Xsp) : Continuous (pv D x) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pv D x s).continuousAt

lemma continuous_kpv {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (D : F.FreeData) (x : F.Xsp) :
    Continuous (kpv θ θ' D x) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_kpv hθ θ' D x s).continuousAt

/-- Total size of the coefficients. -/
noncomputable def csize (D : F.FreeData) (x : F.Xsp) : ℝ :=
  (∑' i, |(fixSpec D).c i|) + ‖x‖

lemma csize_nonneg (D : F.FreeData) (x : F.Xsp) : 0 ≤ csize D x :=
  add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (norm_nonneg _)

lemma abs_val_le (D : F.FreeData) (x : F.Xsp) {Φ : ℝ → ℂ} {B : ℝ}
    (hB : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ B) : |val D x Φ| ≤ F.Mb * B * csize D x := by
  have h1 := (Complex.abs_re_le_norm _).trans ((fixSpec D).norm_app_le hB)
  have h2 := (Complex.abs_re_le_norm _).trans ((serSpec x).norm_app_le hB)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold csize
  rw [Xsp_norm]
  show (∑' i, |(fixSpec D).c i|) * (F.Mb * B) + (∑' p, |x p|) * (F.Mb * B) = _
  ring

lemma abs_pv_le (D : F.FreeData) (x : F.Xsp) (s : ℝ) : |pv D x s| ≤ F.Mb * csize D x := by
  have := abs_val_le D x (B := 1) (Φ := wave s) (fun t _ => le_of_eq (norm_wave s t))
  rwa [mul_one] at this

lemma abs_kpv_le {θ θ' : ℝ} (hθ : 0 < θ) (D : F.FreeData) (x : F.Xsp) {s : ℝ} (hs : 0 ≤ s) :
    |kpv θ θ' D x s| ≤
      F.Mb * (θ⁻¹ * Real.exp (-(π * gap θ θ' F.band * s))) * csize D x :=
  abs_val_le D x (fun _ ht => norm_kwave_le hθ ht hs)

lemma abs_dkpv_le {θ θ' : ℝ} (hθ : 0 < θ) (D : F.FreeData) (x : F.Xsp) {s : ℝ} (hs : 0 ≤ s) :
    |dkpv θ θ' D x s| ≤
      F.Mb * (θ⁻¹ * (π * (θ⁻¹ + |θ'|) * Real.exp (-(π * gap θ θ' F.band * s)))) * csize D x :=
  abs_val_le D x (fun _ ht => norm_dkwave_le hθ ht hs)

/-! ### Values at the nodes -/

lemma fixSpec_node (D : F.FreeData) (n : F.Node) :
    (fixSpec D).app (wave (nval n)) = 0 ∧ (fixSpec D).app (dwave (nval n)) = 0 := by
  have hn := isZero_nval n
  have hne : ∀ i, nval n ≠ D.node i := fun i h => by
    have := D.nonpos i
    rw [← h] at this
    exact (nval_pos n).not_ge this
  have h0 : ∀ i, ((fixSpec D).A i).app (wave (nval n)) = 0 ∧
      ((fixSpec D).A i).app (dwave (nval n)) = 0 := by
    rintro (u | ⟨i, b⟩)
    · show F.A0.app (wave (nval n)) = 0 ∧ F.A0.app (dwave (nval n)) = 0
      refine ⟨by rw [F.app_A0, (F.Pi_zero_deriv hn).1, Complex.ofReal_zero], ?_⟩
      rw [F.app_A0_dwave]
      exact F.sum_coef_deriv_zero hn
    · have h2 := F.jets_A2 (D.zero i) hn (hne i)
      cases b
      · exact h2
      · have h1 := F.jets_A1 (D.zero i) (nval n)
        refine ⟨?_, ?_⟩
        · show (F.A1 (D.node i)).app (wave (nval n)) = 0
          rw [h1.1, h2.1, mul_zero]
        · show (F.A1 (D.node i)).app (dwave (nval n)) = 0
          rw [h1.2, h2.1, h2.2, mul_zero, add_zero]
  constructor
  · unfold Spec.app
    rw [tsum_congr (fun i => by rw [(h0 i).1, mul_zero]), tsum_zero]
  · unfold Spec.app
    rw [tsum_congr (fun i => by rw [(h0 i).2, mul_zero]), tsum_zero]

lemma serSpec_node (x : F.Xsp) (n : F.Node) :
    (serSpec x).app (wave (nval n)) = ((F.om (nres n) * x (n, false) : ℝ) : ℂ) ∧
    (serSpec x).app (dwave (nval n)) =
      ((F.om (nres n) * (F.gam (nres n) * x (n, false) + x (n, true)) : ℝ) : ℂ) := by
  have hn := isZero_nval n
  have hself := F.jets_A2_self n.1.1 n.1.2
  have e : F.r n.1.1 + ((n.1.2 : ℤ) : ℝ) * F.P = nval n := rfl
  rw [e] at hself
  have hoff : ∀ (m : F.Node), m ≠ n → ∀ b : Bool,
      ((serSpec x).A (m, b)).app (wave (nval n)) = 0 ∧
      ((serSpec x).A (m, b)).app (dwave (nval n)) = 0 := by
    intro m hm b
    have hne : nval n ≠ nval m := fun h => hm (nval_injective h).symm
    have h2 := F.jets_A2 (isZero_nval m) hn hne
    cases b
    · exact h2
    · have h1 := F.jets_A1 (isZero_nval m) (nval n)
      refine ⟨?_, ?_⟩
      · show (F.A1 (nval m)).app (wave (nval n)) = 0
        rw [h1.1, h2.1, mul_zero]
      · show (F.A1 (nval m)).app (dwave (nval n)) = 0
        rw [h1.2, h2.1, h2.2, mul_zero, add_zero]
  have hsum : ∀ Φ : ℝ → ℂ, (∀ (m : F.Node), m ≠ n → ∀ b, ((serSpec x).A (m, b)).app Φ = 0) →
      (serSpec x).app Φ = (x (n, false) : ℂ) * (F.A2 (nval n)).app Φ
        + (x (n, true) : ℂ) * (F.A1 (nval n)).app Φ := by
    intro Φ hΦ
    unfold Spec.app
    rw [tsum_eq_sum (s := {(n, false), (n, true)})]
    · rw [Finset.sum_pair (by simp)]
      rfl
    · rintro ⟨m, b⟩ hmb
      have hm : m ≠ n := by
        rintro rfl
        cases b <;> simp at hmb
      rw [hΦ m hm b, mul_zero]
  have h1 := F.jets_A1 hn (nval n)
  rw [sub_self, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at h1
  constructor
  · rw [hsum _ (fun m hm b => (hoff m hm b).1), h1.1, hself.1, mul_zero, add_zero]
    show (x (n, false) : ℂ) * (F.om n.1.1 : ℂ) = ((F.om n.1.1 * x (n, false) : ℝ) : ℂ)
    push_cast; ring
  · rw [hsum _ (fun m hm b => (hoff m hm b).2), h1.2, hself.1, hself.2]
    show (x (n, false) : ℂ) * ((F.gam n.1.1 : ℂ) * (F.om n.1.1 : ℂ))
        + (x (n, true) : ℂ) * (F.om n.1.1 : ℂ)
        = ((F.om n.1.1 * (F.gam n.1.1 * x (n, false) + x (n, true)) : ℝ) : ℂ)
    push_cast; ring

lemma pv_node (D : F.FreeData) (x : F.Xsp) (n : F.Node) :
    pv D x (nval n) = F.om (nres n) * x (n, false) ∧
    dpv D x (nval n) = F.om (nres n) * (F.gam (nres n) * x (n, false) + x (n, true)) := by
  unfold pv dpv val
  rw [(fixSpec_node D n).1, (fixSpec_node D n).2, (serSpec_node x n).1, (serSpec_node x n).2]
  simp

/-! ### The Fourier pair of a block -/

lemma spec_fourier {I : Type*} [Countable I] (S : F.Spec I) {θ : ℝ} (hθ : 0 < θ) (ξ : Plane) :
    Integrable (fun x : Plane => S.app (fun t => damped θ t x)) ∧
    𝓕 (fun x : Plane => S.app (fun t => damped θ t x)) ξ =
      S.app (fun t => 𝓕 (damped θ t) ξ) := by
  set G : I → Plane → ℂ := fun i x => (S.c i : ℂ) * (S.A i).app (fun t => damped θ t x) with hG
  have hGi : ∀ i, Integrable (G i) := fun i => (((S.A i).fourier_app hθ 0).1).const_mul _
  have hbound : ∀ i, ∫ x, ‖G i x‖ ≤ |S.c i| * (S.M * (π / (π * θ))) := by
    intro i
    have e : ∀ x, ‖G i x‖ = |S.c i| * ‖(S.A i).app (fun t => damped θ t x)‖ := by
      intro x
      simp only [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (((S.A i).integral_norm_app_le hθ).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (S.mass_le i) (by have := Real.pi_pos; positivity)
  have hsum : Summable (fun i => ∫ x, ‖G i x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      (S.summable.mul_right _)
  have hcont : ∀ x : Plane, Continuous fun t => damped θ t x := by
    intro x; unfold damped; fun_prop
  have hmain : (fun x : Plane => S.app (fun t => damped θ t x)) = fun x => ∑' i, G i x := rfl
  have hI : Integrable (fun x : Plane => ∑' i, G i x) := by
    have hM : ∀ x : Plane, ‖∑' i, G i x‖ ≤
        (∑' i, |S.c i|) * (S.M * Real.exp (-(π * θ) * ‖x‖ ^ 2)) :=
      fun x => S.norm_app_le (Φ := fun t => damped θ t x)
        (fun t _ => le_of_eq (norm_damped θ t x))
    have hcontG : ∀ i, Continuous (G i) := by
      intro i
      refine continuous_const.mul ?_
      unfold Atom.app
      refine continuous_finsetSum _ (fun ε _ => ?_)
      have hc2 : Continuous (fun p : Plane × ℝ =>
          (S.A i).h ε p.2 * damped θ (F.freq ε * p.2) p.1) := by
        have h1 : Continuous (fun p : Plane × ℝ => (S.A i).h ε p.2) :=
          ((S.A i).cont ε).comp continuous_snd
        refine h1.mul ?_
        unfold damped
        fun_prop
      refine continuous_of_dominated
        (bound := fun u => ‖(S.A i).h ε u‖) (fun x => ?_) (fun x => ?_)
        ((S.A i).integrable_of_cont ((S.A i).cont ε)).norm
        (Eventually.of_forall fun u => ?_)
      · exact (hc2.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, norm_damped]
        refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
        have := Real.pi_pos
        nlinarith [mul_nonneg (mul_nonneg this.le hθ.le) (sq_nonneg ‖x‖)]
      · exact hc2.comp (Continuous.prodMk_left u)
    have hm : AEStronglyMeasurable (fun x => ∑' i, G i x) volume := by
      have hc : Continuous (fun x => ∑' i, G i x) := by
        refine continuous_tsum (u := fun i => |S.c i| * S.M) hcontG (S.summable.mul_right _)
          (fun i x => ?_)
        refine (S.norm_term_le (Φ := fun t => damped θ t x) (B := 1) (fun t _ => ?_) i).trans_eq
          (by rw [mul_one])
        rw [norm_damped]
        refine Real.exp_le_one_iff.mpr ?_
        have := Real.pi_pos
        nlinarith [mul_nonneg (mul_nonneg this.le hθ.le) (sq_nonneg ‖x‖)]
      exact hc.aestronglyMeasurable
    refine Integrable.mono' (g := fun x : Plane =>
      (∑' i, |S.c i|) * (S.M * Real.exp (-(π * θ) * ‖x‖ ^ 2))) ?_ hm (Eventually.of_forall hM)
    exact ((integrable_gaussian_plane (mul_pos Real.pi_pos hθ)).const_mul _).const_mul _
  refine ⟨by rw [hmain]; exact hI, ?_⟩
  rw [hmain, Real.fourier_eq']
  set e : Plane → ℂ := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) with he
  have hne : ∀ x, ‖e x‖ = 1 := fun x => by
    simp only [he]; rw [Complex.norm_exp_ofReal_mul_I]
  have h1 : ∀ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      (∑' i, G i x) = ∑' i, e x * G i x := by
    intro x
    rw [smul_eq_mul, ← tsum_mul_left]
  rw [integral_congr_ae (Eventually.of_forall h1)]
  have hei : ∀ i, Integrable (fun x => e x * G i x) := fun i =>
    (hGi i).bdd_mul (c := 1) (by rw [he]; exact (by fun_prop : Continuous fun x : Plane =>
      Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I)).aestronglyMeasurable)
      (Eventually.of_forall fun x => le_of_eq (hne x))
  have hes : Summable (fun i => ∫ x, ‖e x * G i x‖) := by
    refine hsum.congr (fun i => integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [norm_mul, hne, one_mul]
  rw [← integral_tsum_of_summable_integral_norm hei hes]
  unfold Spec.app
  refine tsum_congr (fun i => ?_)
  have h2 := ((S.A i).fourier_app hθ ξ).2
  rw [← h2, Real.fourier_eq', ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hG, he, smul_eq_mul]
  ring

lemma spec_damped {I : Type*} [Countable I] (S : F.Spec I) (θ : ℝ) (x : Plane) :
    S.app (fun t => damped θ t x) =
      (Real.exp (-(π * θ) * ‖x‖ ^ 2) : ℂ) * S.app (wave (‖x‖ ^ 2)) := by
  unfold Spec.app
  rw [← tsum_mul_left]
  refine tsum_congr (fun i => ?_)
  have h : (S.A i).app (fun t => damped θ t x) =
      (Real.exp (-(π * θ) * ‖x‖ ^ 2) : ℂ) * (S.A i).app (wave (‖x‖ ^ 2)) := by
    unfold Atom.app
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [damped, wave]
    ring
  rw [h]; ring

lemma spec_fourier_damped {I : Type*} [Countable I] (S : F.Spec I) {θ : ℝ} (θ' : ℝ) (hθ : 0 < θ)
    (ξ : Plane) : S.app (fun t => 𝓕 (damped θ t) ξ) =
      (Real.exp (-(π * θ') * ‖ξ‖ ^ 2) : ℂ) * S.app (kwave θ θ' (‖ξ‖ ^ 2)) := by
  unfold Spec.app
  rw [← tsum_mul_left]
  refine tsum_congr (fun i => ?_)
  have h : (S.A i).app (fun t => 𝓕 (damped θ t) ξ) =
      (Real.exp (-(π * θ') * ‖ξ‖ ^ 2) : ℂ) * (S.A i).app (kwave θ θ' (‖ξ‖ ^ 2)) := by
    unfold Atom.app
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [fourier_damped θ' hθ, kwave]
    ring
  rw [h]; ring

/-- The Fourier pair `(e^{-πθs} p(s), e^{-πθ's} K p(s))` of a block. -/
noncomputable def blockPair (θ θ' : ℝ) (hθ : 0 < θ) (hθ' : 0 < θ') (hgap : 0 < gap θ θ' F.band)
    (D : F.FreeData) (x : F.Xsp) : RadialPair where
  f s := Real.exp (-(π * θ) * s) * pv D x s
  g s := Real.exp (-(π * θ') * s) * kpv θ θ' D x s
  cont_f := (by fun_prop : Continuous fun s : ℝ => Real.exp (-(π * θ) * s)).mul (continuous_pv D x)
  cont_g := (by fun_prop : Continuous fun s : ℝ => Real.exp (-(π * θ') * s)).mul
    (continuous_kpv hθ θ' D x)
  decay_f := by
    obtain ⟨C, hC⟩ := exp_le_quad (mul_pos Real.pi_pos hθ)
    refine ⟨C * (F.Mb * csize D x), fun s hs => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C, mul_div_assoc,
      mul_comm (Real.exp _)]
    exact mul_le_mul (abs_pv_le D x s) (hC s hs) (Real.exp_pos _).le
      (mul_nonneg F.Mb_nonneg (csize_nonneg D x))
  decay_g := by
    obtain ⟨C, hC⟩ := exp_le_quad (mul_pos Real.pi_pos hθ')
    refine ⟨C * (F.Mb * θ⁻¹ * csize D x), fun s hs => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C, mul_div_assoc,
      mul_comm (Real.exp _)]
    have h1 : |kpv θ θ' D x s| ≤ F.Mb * θ⁻¹ * csize D x := by
      refine (abs_kpv_le hθ D x hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ F.Mb_nonneg) (csize_nonneg D x))
      refine mul_le_of_le_one_right (inv_nonneg.mpr hθ.le) (Real.exp_le_one_iff.mpr ?_)
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le hgap.le) hs)
    exact mul_le_mul h1 (hC s hs) (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg F.Mb_nonneg (inv_nonneg.mpr hθ.le)) (csize_nonneg D x))
  fourier ξ := by
    set G : Plane → ℂ := fun y => (fixSpec D).app (fun t => damped θ t y)
      + (serSpec x).app (fun t => damped θ t y) with hG
    have hGre : (fun y : Plane => ((Real.exp (-(π * θ) * ‖y‖ ^ 2) * pv D x (‖y‖ ^ 2) : ℝ) : ℂ)) =
        fun y => (G y + conj (G y)) / 2 := by
      funext y
      rw [Complex.add_conj]
      simp only [hG, spec_damped, pv, val, Complex.add_re, Complex.re_ofReal_mul]
      push_cast
      ring
    have h1 := spec_fourier (fixSpec D) hθ
    have h2 := spec_fourier (serSpec x) hθ
    have hGi : Integrable G := (h1 0).1.add (h2 0).1
    set H : ℝ → ℂ := fun y => (Real.exp (-(π * θ') * y) : ℂ) *
      ((fixSpec D).app (kwave θ θ' y) + (serSpec x).app (kwave θ θ' y)) with hH
    have hFG : ∀ η : Plane, 𝓕 G η = H (‖η‖ ^ 2) := by
      intro η
      have e : 𝓕 G η = 𝓕 (fun y : Plane => (fixSpec D).app (fun t => damped θ t y)) η
          + 𝓕 (fun y : Plane => (serSpec x).app (fun t => damped θ t y)) η := by
        rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
        have hb : ∀ g : Plane → ℂ, Integrable g → Integrable (fun v : Plane =>
            Complex.exp ((↑(-2 * π * inner ℝ v η) : ℂ) * Complex.I) • g v) := by
          intro g hg
          refine hg.bdd_mul (c := 1) ((by fun_prop : Continuous fun v : Plane =>
            Complex.exp ((↑(-2 * π * inner ℝ v η) : ℂ) * Complex.I)).aestronglyMeasurable)
            (Eventually.of_forall fun v => le_of_eq ?_)
          rw [Complex.norm_exp_ofReal_mul_I]
        rw [← integral_add (hb _ (h1 0).1) (hb _ (h2 0).1)]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [hG, smul_add]
      rw [e, (h1 η).2, (h2 η).2, spec_fourier_damped _ θ' hθ, spec_fourier_damped _ θ' hθ, hH]
      simp only [mul_add]
    have hconj : ∀ η : Plane, 𝓕 (fun y => conj (G y)) η = conj (𝓕 G (-η)) := by
      intro η
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
        inner_neg_right]
      congr 2
      push_cast
      ring
    have hGc : Integrable (fun y => conj (G y)) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hGi)
    have hb : ∀ g : Plane → ℂ, Integrable g → Integrable (fun v : Plane =>
        Complex.exp ((↑(-2 * π * inner ℝ v ξ) : ℂ) * Complex.I) • g v) := by
      intro g hg
      refine hg.bdd_mul (c := 1) ((by fun_prop : Continuous fun v : Plane =>
        Complex.exp ((↑(-2 * π * inner ℝ v ξ) : ℂ) * Complex.I)).aestronglyMeasurable)
        (Eventually.of_forall fun v => le_of_eq ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have hsum : 𝓕 (fun y => (G y + conj (G y)) / 2) ξ =
        (𝓕 G ξ + 𝓕 (fun y => conj (G y)) ξ) / 2 := by
      rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
        ← integral_add (hb _ hGi) (hb _ hGc), ← MeasureTheory.integral_div]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul]
      ring
    rw [hGre, hsum, hconj, hFG, hFG, norm_neg, Complex.add_conj]
    simp only [hH, kpv, val, Complex.re_ofReal_mul, Complex.add_re]
    push_cast
    ring

end Family

/-! ### The coupled system -/

open Family

/-- `m` blocks: residue families, dampings, coupling constants and free data. -/
structure Blocks (m : ℕ) where
  fam : Fin m → Family
  θ : Fin m → ℝ
  θ' : Fin m → ℝ
  θ_pos : ∀ a, 0 < θ a
  θ'_pos : ∀ a, 0 < θ' a
  gap_pos : ∀ a, 0 < gap (θ a) (θ' a) (fam a).band
  coup : Fin m → Fin m → ℝ
  free : ∀ a, (fam a).FreeData

namespace Blocks

variable {m : ℕ} (S : Blocks m)

abbrev Unknown := ∀ a, (S.fam a).Xsp

/-- `K p_b` at the given coefficients. -/
noncomputable def K (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) : ℝ :=
  kpv (S.θ b) (S.θ' b) (S.free b) x s
noncomputable def dK (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) : ℝ :=
  dkpv (S.θ b) (S.θ' b) (S.free b) x s

/-- `H_a = p_a + ∑_b c_ab K p_b`. -/
noncomputable def H (x : S.Unknown) (a : Fin m) (s : ℝ) : ℝ :=
  pv (S.free a) (x a) s + ∑ b, S.coup a b * S.K b (x b) s
noncomputable def dH (x : S.Unknown) (a : Fin m) (s : ℝ) : ℝ :=
  dpv (S.free a) (x a) s + ∑ b, S.coup a b * S.dK b (x b) s

lemma hasDerivAt_H (x : S.Unknown) (a : Fin m) (s : ℝ) :
    HasDerivAt (S.H x a) (S.dH x a s) s :=
  (hasDerivAt_pv _ _ s).add (HasDerivAt.fun_sum (fun b _ =>
    (hasDerivAt_kpv (S.θ_pos b) _ _ _ s).const_mul _))

/-- The part of `K p_b` coming from the node coefficients. -/
noncomputable def Kser (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) : ℝ :=
  ((serSpec x).app (kwave (S.θ b) (S.θ' b) s)).re
noncomputable def dKser (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) : ℝ :=
  ((serSpec x).app (dkwave (S.θ b) (S.θ' b) s)).re
/-- The part of `K p_b` coming from the free data. -/
noncomputable def Kfix (b : Fin m) (s : ℝ) : ℝ :=
  ((fixSpec (S.free b)).app (kwave (S.θ b) (S.θ' b) s)).re
noncomputable def dKfix (b : Fin m) (s : ℝ) : ℝ :=
  ((fixSpec (S.free b)).app (dkwave (S.θ b) (S.θ' b) s)).re

lemma K_split (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) : S.K b x s = S.Kfix b s + S.Kser b x s := rfl
lemma dK_split (b : Fin m) (x : (S.fam b).Xsp) (s : ℝ) :
    S.dK b x s = S.dKfix b s + S.dKser b x s := rfl

lemma Kser_add (b : Fin m) (x y : (S.fam b).Xsp) (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
    (serSpec (x + y)).app Φ = (serSpec x).app Φ + (serSpec y).app Φ := by
  unfold Spec.app
  rw [← ((serSpec x).summable_app hΦ).tsum_add ((serSpec y).summable_app hΦ)]
  refine tsum_congr (fun p => ?_)
  show (((x + y) p : ℝ) : ℂ) * ((serSpec x).A p).app Φ =
    (x p : ℂ) * ((serSpec x).A p).app Φ + (y p : ℂ) * ((serSpec x).A p).app Φ
  rw [lp.coeFn_add, Pi.add_apply]
  push_cast; ring

lemma Kser_smul (b : Fin m) (c : ℝ) (x : (S.fam b).Xsp) (Φ : ℝ → ℂ) :
    (serSpec (c • x)).app Φ = (c : ℂ) * (serSpec x).app Φ := by
  unfold Spec.app
  rw [← tsum_mul_left]
  refine tsum_congr (fun p => ?_)
  show (((c • x) p : ℝ) : ℂ) * ((serSpec x).A p).app Φ = (c : ℂ) * ((x p : ℂ) * ((serSpec x).A p).app Φ)
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

lemma abs_ser_le (b : Fin m) (x : (S.fam b).Xsp) {Φ : ℝ → ℂ} {B : ℝ}
    (hB : ∀ t, |t| ≤ (S.fam b).band → ‖Φ t‖ ≤ B) :
    |((serSpec x).app Φ).re| ≤ (S.fam b).Mb * B * ‖x‖ := by
  refine (Complex.abs_re_le_norm _).trans (((serSpec x).norm_app_le hB).trans (le_of_eq ?_))
  rw [Xsp_norm]
  show (∑' p, |x p|) * ((S.fam b).Mb * B) = _
  ring

/-- Jet of a function at the nodes of block `a`, normalised by `ω` and `γ`. -/
noncomputable def jet (a : Fin m) (u0 u1 : ℝ → ℝ) (p : (S.fam a).Node × Bool) : ℝ :=
  if p.2 then (u1 (nval p.1) - (S.fam a).gam (nres p.1) * u0 (nval p.1)) / (S.fam a).om (nres p.1)
  else u0 (nval p.1) / (S.fam a).om (nres p.1)

lemma jet_bound (a : Fin m) : ∃ W, 0 ≤ W ∧ ∀ (u0 u1 : ℝ → ℝ) (p : (S.fam a).Node × Bool),
    |S.jet a u0 u1 p| ≤ W * (|u0 (nval p.1)| + |u1 (nval p.1)|) := by
  refine ⟨∑ j, (1 + |(S.fam a).gam j|) / (S.fam a).om j,
    Finset.sum_nonneg (fun j _ => div_nonneg (by positivity) ((S.fam a).om_pos j).le),
    fun u0 u1 p => ?_⟩
  set j := nres p.1 with hj
  have ho := (S.fam a).om_pos j
  have hle : (1 + |(S.fam a).gam j|) / (S.fam a).om j ≤
      ∑ j, (1 + |(S.fam a).gam j|) / (S.fam a).om j :=
    Finset.single_le_sum (f := fun j => (1 + |(S.fam a).gam j|) / (S.fam a).om j)
      (fun i _ => div_nonneg (by positivity) ((S.fam a).om_pos i).le) (Finset.mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (by positivity))
  rw [div_mul_eq_mul_div]
  have hg := abs_nonneg ((S.fam a).gam j)
  have a0 := abs_nonneg (u0 (nval p.1))
  have a1 := abs_nonneg (u1 (nval p.1))
  unfold jet
  split
  · rw [← hj, abs_div, abs_of_pos ho]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) ho.le
    rw [abs_mul]
    nlinarith [mul_nonneg hg a1]
  · rw [← hj, abs_div, abs_of_pos ho]
    refine div_le_div_of_nonneg_right ?_ ho.le
    nlinarith [mul_nonneg hg a0, mul_nonneg hg a1]

lemma memℓp_jet (a : Fin m) (u0 u1 : ℝ → ℝ) {A c : ℝ} (hc : 0 < c)
    (h : ∀ n : (S.fam a).Node, |u0 (nval n)| + |u1 (nval n)| ≤ A * Real.exp (-c * nval n)) :
    Memℓp (S.jet a u0 u1) 1 := by
  obtain ⟨W, hW0, hW⟩ := S.jet_bound a
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
    ((summable_exp_nval (F := S.fam a) hc).mul_left (W * A))
  refine (hW u0 u1 p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h p.1) hW0

/-- Decay of the kernel part at the nodes. -/
lemma ser_node_bound (a b : Fin m) : ∃ C, 0 ≤ C ∧ ∀ (x : (S.fam b).Xsp) (n : (S.fam a).Node),
    |S.Kser b x (nval n)| + |S.dKser b x (nval n)| ≤
      C * ‖x‖ * Real.exp (-(π * gap (S.θ b) (S.θ' b) (S.fam b).band) * nval n) := by
  set θ := S.θ b with hθdef
  have hθ := S.θ_pos b
  rw [← hθdef] at hθ
  set Z := θ⁻¹ + |S.θ' b| with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; have := inv_nonneg.mpr hθ.le; positivity
  have hM := (S.fam b).Mb_nonneg
  have hi := inv_nonneg.mpr hθ.le
  have hπ := Real.pi_pos
  refine ⟨(S.fam b).Mb * θ⁻¹ * (1 + π * Z), by positivity, fun x n => ?_⟩
  have hs := (nval_pos n).le
  have h1 : |S.Kser b x (nval n)| ≤ (S.fam b).Mb *
      (θ⁻¹ * Real.exp (-(π * gap θ (S.θ' b) (S.fam b).band * nval n))) * ‖x‖ :=
    S.abs_ser_le b x (fun t ht => norm_kwave_le hθ ht hs)
  have h2 : |S.dKser b x (nval n)| ≤ (S.fam b).Mb *
      (θ⁻¹ * (π * Z * Real.exp (-(π * gap θ (S.θ' b) (S.fam b).band * nval n)))) * ‖x‖ :=
    S.abs_ser_le b x (fun t ht => norm_dkwave_le hθ ht hs)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [show -(π * gap θ (S.θ' b) (S.fam b).band) * nval n =
    -(π * gap θ (S.θ' b) (S.fam b).band * nval n) by ring]
  ring

lemma memℓp_ser (a b : Fin m) (x : (S.fam b).Xsp) :
    Memℓp (S.jet a (S.Kser b x) (S.dKser b x)) 1 := by
  obtain ⟨C, hC0, hC⟩ := S.ser_node_bound a b
  refine S.memℓp_jet a (S.Kser b x) (S.dKser b x) (A := C * ‖x‖)
    (c := π * gap (S.θ b) (S.θ' b) (S.fam b).band) (mul_pos Real.pi_pos (S.gap_pos b))
    (fun n => ?_)
  exact hC x n

lemma jet_sub_sum (a : Fin m) (u0 u1 : ℝ → ℝ) (v0 v1 : Fin m → ℝ → ℝ) (c : Fin m → ℝ)
    (p : (S.fam a).Node × Bool) :
    S.jet a (fun s => u0 s - ∑ b, c b * v0 b s) (fun s => u1 s - ∑ b, c b * v1 b s) p =
      S.jet a u0 u1 p - ∑ b, c b * S.jet a (v0 b) (v1 b) p := by
  unfold jet
  split
  · have e : ∀ b, c b * ((v1 b (nval p.1) - (S.fam a).gam (nres p.1) * v0 b (nval p.1))
        / (S.fam a).om (nres p.1)) =
        (c b * v1 b (nval p.1) - (S.fam a).gam (nres p.1) * (c b * v0 b (nval p.1)))
          / (S.fam a).om (nres p.1) := fun b => by ring
    rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  · have e : ∀ b, c b * (v0 b (nval p.1) / (S.fam a).om (nres p.1)) =
        (c b * v0 b (nval p.1)) / (S.fam a).om (nres p.1) := fun b => by ring
    rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.sum_div]
    ring

/-- The operator `x_b ↦` jet of `K p_b[x_b]` at the nodes of block `a`. -/
noncomputable def Slin (a b : Fin m) : (S.fam b).Xsp →ₗ[ℝ] (S.fam a).Xsp where
  toFun x := ⟨_, S.memℓp_ser a b x⟩
  map_add' x y := by
    refine lp.ext (funext fun p => ?_)
    show S.jet a (S.Kser b (x + y)) (S.dKser b (x + y)) p =
      S.jet a (S.Kser b x) (S.dKser b x) p + S.jet a (S.Kser b y) (S.dKser b y) p
    have h1 : ∀ s, S.Kser b (x + y) s = S.Kser b x s + S.Kser b y s := fun s => by
      unfold Kser
      rw [S.Kser_add b x y _ (continuous_kwave (S.θ_pos b) _ _), Complex.add_re]
    have h2 : ∀ s, S.dKser b (x + y) s = S.dKser b x s + S.dKser b y s := fun s => by
      unfold dKser
      rw [S.Kser_add b x y _ (continuous_dkwave (S.θ_pos b) _ _), Complex.add_re]
    unfold jet
    simp only [h1, h2]
    split <;> ring
  map_smul' c x := by
    refine lp.ext (funext fun p => ?_)
    show S.jet a (S.Kser b (c • x)) (S.dKser b (c • x)) p =
      c * S.jet a (S.Kser b x) (S.dKser b x) p
    have h1 : ∀ s, S.Kser b (c • x) s = c * S.Kser b x s := fun s => by
      unfold Kser; rw [S.Kser_smul, Complex.re_ofReal_mul]
    have h2 : ∀ s, S.dKser b (c • x) s = c * S.dKser b x s := fun s => by
      unfold dKser; rw [S.Kser_smul, Complex.re_ofReal_mul]
    unfold jet
    simp only [h1, h2]
    split <;> ring

lemma Slin_bound (a b : Fin m) : ∃ C, ∀ x : (S.fam b).Xsp, ‖S.Slin a b x‖ ≤ C * ‖x‖ := by
  obtain ⟨W, hW0, hW⟩ := S.jet_bound a
  obtain ⟨C, hC0, hC⟩ := S.ser_node_bound a b
  set c := π * gap (S.θ b) (S.θ' b) (S.fam b).band with hc
  have hc0 : 0 < c := mul_pos Real.pi_pos (S.gap_pos b)
  have hsum := summable_exp_nval (F := S.fam a) hc0
  refine ⟨W * C * ∑' p : (S.fam a).Node × Bool, Real.exp (-c * nval p.1), fun x => ?_⟩
  rw [Xsp_norm]
  have h : ∀ p : (S.fam a).Node × Bool, |S.Slin a b x p| ≤
      (W * C * ‖x‖) * Real.exp (-c * nval p.1) := by
    intro p
    show |S.jet a (S.Kser b x) (S.dKser b x) p| ≤ _
    refine (hW _ _ p).trans ?_
    refine (mul_le_mul_of_nonneg_left (hC x p.1) hW0).trans (le_of_eq ?_)
    ring
  refine ((Xsp_summable _).tsum_le_tsum h (hsum.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  ring

/-- The operator `S_ab`, as a bounded operator. -/
noncomputable def Sop (a b : Fin m) : (S.fam b).Xsp →L[ℝ] (S.fam a).Xsp :=
  (S.Slin a b).mkContinuousOfExistsBound (S.Slin_bound a b)

/-- The interpolation operator `L x = x + (c_ab S_ab) x`. -/
noncomputable def L : S.Unknown →L[ℝ] S.Unknown :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj a
    + ∑ b, S.coup a b • (S.Sop a b).comp (ContinuousLinearMap.proj b))

lemma L_apply (x : S.Unknown) (a : Fin m) :
    S.L x a = x a + ∑ b, S.coup a b • S.Sop a b (x b) := by
  unfold L
  simp [ContinuousLinearMap.pi_apply]

/-- Targets of the interpolation problem. -/
structure Target where
  t : Fin m → ℝ → ℝ
  t' : Fin m → ℝ → ℝ
  deriv : ∀ a (n : (S.fam a).Node), HasDerivAt (t a) (t' a (nval n)) (nval n)
  decay : ∀ a, ∃ A c, 0 < c ∧ ∀ n : (S.fam a).Node,
    |t a (nval n)| + |t' a (nval n)| ≤ A * Real.exp (-c * nval n)

variable {S} (T : S.Target)

/-- Target minus the contribution of the free data. -/
noncomputable def Target.res (a : Fin m) (s : ℝ) : ℝ := T.t a s - ∑ b, S.coup a b * S.Kfix b s
noncomputable def Target.dres (a : Fin m) (s : ℝ) : ℝ := T.t' a s - ∑ b, S.coup a b * S.dKfix b s

lemma fix_node_bound (b : Fin m) : ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → |S.Kfix b s| + |S.dKfix b s| ≤
    C * Real.exp (-(π * gap (S.θ b) (S.θ' b) (S.fam b).band) * s) := by
  set θ := S.θ b with hθdef
  have hθ := S.θ_pos b
  rw [← hθdef] at hθ
  set Z := θ⁻¹ + |S.θ' b| with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; have := inv_nonneg.mpr hθ.le; positivity
  set F := S.fam b with hF
  set D := S.free b with hD
  set W := ∑' i, |(fixSpec D).c i| with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun _ => abs_nonneg _
  have hM := F.Mb_nonneg
  have hi := inv_nonneg.mpr hθ.le
  have hπ := Real.pi_pos
  refine ⟨W * (F.Mb * θ⁻¹ * (1 + π * Z)), by positivity, fun s hs => ?_⟩
  have h : ∀ (Φ : ℝ → ℂ) (B : ℝ), (∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ B) →
      |((fixSpec D).app Φ).re| ≤ W * (F.Mb * B) := fun Φ B hB =>
    (Complex.abs_re_le_norm _).trans ((fixSpec D).norm_app_le hB)
  have h1 : |S.Kfix b s| ≤ W * (F.Mb * (θ⁻¹ * Real.exp (-(π * gap θ (S.θ' b) F.band * s)))) :=
    h _ _ (fun t ht => norm_kwave_le hθ ht hs)
  have h2 : |S.dKfix b s| ≤
      W * (F.Mb * (θ⁻¹ * (π * Z * Real.exp (-(π * gap θ (S.θ' b) F.band * s))))) :=
    h _ _ (fun t ht => norm_dkwave_le hθ ht hs)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [show -(π * gap θ (S.θ' b) F.band) * s = -(π * gap θ (S.θ' b) F.band * s) by ring]
  ring

lemma memℓp_res (a : Fin m) : Memℓp (S.jet a (T.res a) (T.dres a)) 1 := by
  have ht : Memℓp (S.jet a (T.t a) (T.t' a)) 1 := by
    obtain ⟨A, c, hc, h⟩ := T.decay a
    exact S.memℓp_jet a (T.t a) (T.t' a) hc h
  have hb : ∀ b, Memℓp (fun p => S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p) 1 := by
    intro b
    obtain ⟨C, hC0, hC⟩ := fix_node_bound (S := S) b
    have hj : Memℓp (S.jet a (S.Kfix b) (S.dKfix b)) 1 :=
      S.memℓp_jet a (S.Kfix b) (S.dKfix b) (A := C)
        (c := π * gap (S.θ b) (S.θ' b) (S.fam b).band)
        (mul_pos Real.pi_pos (S.gap_pos b)) (fun n => hC (nval n) (nval_pos n).le)
    exact hj.const_smul (S.coup a b)
  have hsum : Memℓp (fun p => ∑ b, S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p) 1 :=
    Memℓp.finsetSum (f := fun b p => S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p)
      Finset.univ (fun b _ => hb b)
  have h : S.jet a (T.res a) (T.dres a) = fun p => S.jet a (T.t a) (T.t' a) p
      - ∑ b, S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p :=
    funext (fun p => S.jet_sub_sum a (T.t a) (T.t' a) S.Kfix S.dKfix (S.coup a) p)
  rw [h]
  exact ht.sub hsum

/-- The right hand side of the system. -/
noncomputable def Target.rhs : S.Unknown := fun a => ⟨_, memℓp_res T a⟩

/-- A solution of the system interpolates the targets to first order at all nodes. -/
lemma interpolation {x : S.Unknown} (hx : S.L x = T.rhs) (a : Fin m) (n : (S.fam a).Node) :
    S.H x a (nval n) = T.t a (nval n) ∧ S.dH x a (nval n) = T.t' a (nval n) := by
  have ho := ((S.fam a).om_pos (nres n)).ne'
  have key : ∀ p : (S.fam a).Node × Bool,
      x a p + ∑ b, S.coup a b * S.jet a (S.Kser b (x b)) (S.dKser b (x b)) p =
        S.jet a (T.res a) (T.dres a) p := by
    intro p
    have h := congrArg (fun z : S.Unknown => (z a : (S.fam a).Node × Bool → ℝ) p) hx
    simp only [S.L_apply] at h
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply] at h
    exact h
  have k0 := key (n, false)
  have k1 := key (n, true)
  simp only [jet, Bool.false_eq_true, if_false, if_true] at k0 k1
  set om := (S.fam a).om (nres n) with hom
  set ga := (S.fam a).gam (nres n) with hga
  set s := nval n with hs
  set A := ∑ b, S.coup a b * S.Kser b (x b) s with hA
  set B := ∑ b, S.coup a b * S.dKser b (x b) s with hB
  have e0 : ∑ b, S.coup a b * (S.Kser b (x b) s / om) = A / om := by
    rw [hA, Finset.sum_div]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  have e1 : ∑ b, S.coup a b * ((S.dKser b (x b) s - ga * S.Kser b (x b) s) / om) =
      (B - ga * A) / om := by
    rw [hA, hB, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [e0] at k0
  rw [e1] at k1
  have f0 : om * x a (n, false) + A = T.res a s := by
    have := congrArg (fun z => om * z) k0
    simp only [mul_add] at this
    rwa [mul_div_cancel₀ _ ho, mul_div_cancel₀ _ ho] at this
  have f1 : om * x a (n, true) + (B - ga * A) = T.dres a s - ga * T.res a s := by
    have := congrArg (fun z => om * z) k1
    simp only [mul_add] at this
    rwa [mul_div_cancel₀ _ ho, mul_div_cancel₀ _ ho] at this
  have hp := pv_node (S.free a) (x a) n
  rw [← hs, ← hom, ← hga] at hp
  have hK : ∑ b, S.coup a b * S.K b (x b) s = (∑ b, S.coup a b * S.Kfix b s) + A := by
    rw [hA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by rw [S.K_split]; ring)
  have hdK : ∑ b, S.coup a b * S.dK b (x b) s = (∑ b, S.coup a b * S.dKfix b s) + B := by
    rw [hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by rw [S.dK_split]; ring)
  unfold Target.res at f0 f1
  unfold Target.dres at f1
  constructor
  · unfold H
    rw [hp.1, hK]
    linear_combination f0
  · unfold dH
    rw [hp.2, hdK]
    linear_combination f1 + ga * f0

end Blocks

end SQ
