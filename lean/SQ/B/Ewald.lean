import SQ.Radial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Coulomb energy of a bilayer: the limit of the regularised energy is the Ewald formula

`1/√s = ∫₀^∞ (πτ)^{-1/2} e^{-τs} dτ`, split at `τ = π`.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

namespace SQ

/-- Gaussian weight of the Coulomb potential. -/
noncomputable def wgt (τ : ℝ) : ℝ := (Real.sqrt (π * τ))⁻¹

lemma wgt_nonneg (τ : ℝ) : 0 ≤ wgt τ := inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma wgt_eq {τ : ℝ} (hτ : 0 ≤ τ) : wgt τ = (Real.sqrt π)⁻¹ * τ ^ (-(1 / 2) : ℝ) := by
  unfold wgt
  rw [Real.sqrt_mul Real.pi_pos.le, mul_inv, Real.rpow_neg hτ, ← Real.sqrt_eq_rpow]

lemma measurable_wgt : Measurable wgt :=
  (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).measurable.inv

lemma integrableOn_wgt : IntegrableOn wgt (Ioc 0 π) := by
  have h : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2) : ℝ)) (Ioc 0 π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine IntegrableOn.congr_fun (h.const_mul (Real.sqrt π)⁻¹) (fun τ hτ => ?_) measurableSet_Ioc
  rw [wgt_eq hτ.1.le]

/-- Short range part of `1/√s`. -/
noncomputable def VS (s : ℝ) : ℝ := ∫ τ in Ioi π, wgt τ * Real.exp (-τ * s)

/-- Long range part of `e^{-ts}/√s`. -/
noncomputable def VLt (t s : ℝ) : ℝ := ∫ τ in Ioc 0 π, wgt τ * Real.exp (-(τ + t) * s)

/-- Fourier transform of `x ↦ VLt t (|x|² + c)`, as a function of `y = |ξ|²`. -/
noncomputable def Lh (t c y : ℝ) : ℝ :=
  ∫ τ in Ioc 0 π, wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) *
    Real.exp (-(π ^ 2 * y) / (τ + t))

lemma integral_wgt_exp {s : ℝ} (hs : 0 < s) :
    ∫ τ in Ioi 0, wgt τ * Real.exp (-τ * s) = (Real.sqrt s)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := s) (by norm_num) hs
  have h1 : ∫ τ in Ioi 0, wgt τ * Real.exp (-τ * s) =
      ∫ τ in Ioi 0, (Real.sqrt π)⁻¹ * (τ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * τ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => ?_)
    have hτ0 : (0 : ℝ) ≤ τ := le_of_lt hτ
    rw [wgt_eq hτ0, show ((1 / 2 : ℝ) - 1) = -(1 / 2) by norm_num,
      show -τ * s = -(s * τ) by ring, mul_assoc]
  rw [h1, MeasureTheory.integral_const_mul, h, Real.Gamma_one_half_eq,
    show (1 / s) ^ (1 / 2 : ℝ) = (Real.sqrt s)⁻¹ by
      rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]]
  have : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

lemma integrableOn_wgt_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun τ => wgt τ * Real.exp (-τ * s)) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_wgt_exp hs] at h0
  exact (inv_ne_zero (Real.sqrt_pos.mpr hs).ne') h0

lemma integrableOn_VS {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun τ => wgt τ * Real.exp (-τ * s)) (Ioi π) :=
  (integrableOn_wgt_exp hs).mono_set (Ioi_subset_Ioi Real.pi_pos.le)

lemma coulomb_split (t : ℝ) {s : ℝ} (hs : 0 < s) :
    coulomb t s = VLt t s + Real.exp (-t * s) * VS s := by
  unfold coulomb VLt VS
  have h1 : ∫ τ in Ioc 0 π, wgt τ * Real.exp (-(τ + t) * s) =
      Real.exp (-t * s) * ∫ τ in Ioc 0 π, wgt τ * Real.exp (-τ * s) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only
    rw [show -(τ + t) * s = -t * s + -τ * s by ring, Real.exp_add]
    ring
  have h2 : ∫ τ in Ioi 0, wgt τ * Real.exp (-τ * s) =
      (∫ τ in Ioc 0 π, wgt τ * Real.exp (-τ * s)) +
        ∫ τ in Ioi π, wgt τ * Real.exp (-τ * s) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_wgt_exp hs).mono_set Ioc_subset_Ioi_self) (integrableOn_VS hs),
      Ioc_union_Ioi_eq_Ioi Real.pi_pos.le]
  rw [h1, ← mul_add, ← h2, integral_wgt_exp hs, div_eq_mul_inv]

lemma VS_nonneg (s : ℝ) : 0 ≤ VS s :=
  setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (wgt_nonneg _) (Real.exp_pos _).le

lemma VS_le {s : ℝ} (hs : 0 < s) : VS s ≤ Real.exp (-π * s) / (π * s) := by
  have hi : IntegrableOn (fun τ => π⁻¹ * Real.exp (-s * τ)) (Ioi π) :=
    (exp_neg_integrableOn_Ioi π hs).const_mul _
  have h : VS s ≤ ∫ τ in Ioi π, π⁻¹ * Real.exp (-s * τ) := by
    refine setIntegral_mono_on (integrableOn_VS hs) hi measurableSet_Ioi (fun τ hτ => ?_)
    have hτ' : π < τ := hτ
    rw [show -τ * s = -s * τ by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    unfold wgt
    refine inv_anti₀ Real.pi_pos ?_
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_pos]
  refine h.trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -s < 0)]
  have hπ := Real.pi_pos.ne'
  have hs' := hs.ne'
  rw [show -s * π = -π * s by ring]
  field_simp

/-! ### Lattice sums of decaying radial functions -/

lemma finite_lattice_ball (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    {k : Fin 2 → ℤ | ‖x + lvec B k‖ ^ 2 ≤ 1}.Finite := by
  have h := summable_lattice_decay B x (f := fun s => 1 / (1 + s) ^ 2)
    ⟨1, fun s hs => le_of_eq (abs_of_nonneg (by positivity))⟩
  have h2 := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  rw [eventually_cofinite] at h2
  refine h2.subset (fun k hk => ?_)
  simp only [mem_setOf_eq, not_lt] at hk ⊢
  have h0 : (0 : ℝ) < 1 + ‖x + lvec B k‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖x + lvec B k‖]

lemma summable_lattice_VS (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) {c : ℝ} (hc : 0 ≤ c) :
    Summable (fun k : Fin 2 → ℤ => VS (‖x + lvec B k‖ ^ 2 + c)) := by
  obtain ⟨C, hC⟩ := exp_le_quad Real.pi_pos
  have h := summable_lattice_decay B x (f := fun s => Real.exp (-π * s))
    ⟨C, fun s hs => by rw [abs_of_pos (Real.exp_pos _)]; exact hC s hs⟩
  refine Summable.of_norm_bounded_eventually h ?_
  refine eventually_cofinite.mpr ((finite_lattice_ball B x).subset (fun k hk => ?_))
  simp only [mem_setOf_eq] at hk ⊢
  by_contra h1
  apply hk
  have hs : 1 < ‖x + lvec B k‖ ^ 2 + c := by linarith [not_le.mp h1]
  rw [Real.norm_of_nonneg (VS_nonneg _)]
  refine (VS_le (by linarith)).trans ?_
  have h2 : 1 ≤ π * (‖x + lvec B k‖ ^ 2 + c) := by
    nlinarith [Real.two_le_pi]
  refine (div_le_self (Real.exp_pos _).le h2).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [Real.pi_pos]

/-! ### The long range part as a radial pair -/

lemma integrableOn_VLt (t s : ℝ) :
    IntegrableOn (fun τ => wgt τ * Real.exp (-(τ + t) * s)) (Ioc 0 π) := by
  refine Integrable.mono' (integrableOn_wgt.mul_const (Real.exp ((π + |t|) * |s|)))
    ((measurable_wgt.mul (by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (-(τ + t) * s)).measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (wgt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wgt_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_of_pos hτ.1]; exact hτ.2

lemma continuous_VLt (t : ℝ) : Continuous (VLt t) := by
  refine continuous_iff_continuousAt.mpr (fun s0 => ?_)
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc 0 π))
    (bound := fun τ => wgt τ * Real.exp ((π + |t|) * (|s0| + 1)))
    (Eventually.of_forall fun s => (integrableOn_VLt t s).aestronglyMeasurable) ?_
    (integrableOn_wgt.mul_const _)
    (Eventually.of_forall fun τ => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds s0 one_pos] with s hs
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (wgt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wgt_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_pos hτ.1]; exact hτ.2
  · have h1 : |s - s0| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hs
    have h2 := abs_sub_abs_le_abs_sub s s0
    linarith

/-- Pointwise bound of the dual integrand. -/
lemma inv_mul_exp_le {a σ M : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hM : σ ≤ M) :
    σ⁻¹ * Real.exp (-a / σ) ≤ 2 / a * Real.exp (-a / (2 * M)) := by
  have h1 : Real.exp (-a / σ) = Real.exp (-(a / (2 * σ))) * Real.exp (-(a / (2 * σ))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h2 : Real.exp (-(a / (2 * σ))) ≤ 2 * σ / a := by
    rw [Real.exp_neg]
    have h3 : a / (2 * σ) ≤ Real.exp (a / (2 * σ)) := by
      have := Real.add_one_le_exp (a / (2 * σ)); linarith
    refine (inv_anti₀ (by positivity) h3).trans (le_of_eq ?_)
    rw [inv_div]
  have h4 : Real.exp (-(a / (2 * σ))) ≤ Real.exp (-a / (2 * M)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  calc σ⁻¹ * Real.exp (-a / σ)
      ≤ σ⁻¹ * (2 * σ / a * Real.exp (-a / (2 * M))) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 (Real.exp_pos _).le (by positivity))
          (by positivity)
    _ = 2 / a * Real.exp (-a / (2 * M)) := by field_simp

lemma Lh_integrand_le {t c y τ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) (hy : 0 < y)
    (hτ : τ ∈ Ioc 0 π) :
    ‖wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) * Real.exp (-(π ^ 2 * y) / (τ + t))‖ ≤
      wgt τ * (π * (2 / (π ^ 2 * y) * Real.exp (-(π ^ 2 * y) / (2 * (π + 1))))) := by
  have hσ : 0 < τ + t := by linarith [hτ.1]
  have hσM : τ + t ≤ π + 1 := by linarith [hτ.2]
  have h1 : Real.exp (-(τ + t) * c) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)
  have h2 := inv_mul_exp_le (a := π ^ 2 * y) (by positivity) hσ hσM
  have h0 := wgt_nonneg τ
  have hπ := Real.pi_pos
  rw [Real.norm_of_nonneg (by positivity)]
  have e : wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) * Real.exp (-(π ^ 2 * y) / (τ + t)) =
      (wgt τ * Real.exp (-(τ + t) * c)) *
        (π * ((τ + t)⁻¹ * Real.exp (-(π ^ 2 * y) / (τ + t)))) := by ring
  rw [e]
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left h2 hπ.le) (by positivity) h0
  exact mul_le_of_le_one_right h0 h1

lemma measurable_Lh_integrand (t c y : ℝ) : Measurable fun τ : ℝ =>
    wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) * Real.exp (-(π ^ 2 * y) / (τ + t)) := by
  have h1 : Measurable fun τ : ℝ => Real.exp (-(τ + t) * c) :=
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (-(τ + t) * c)).measurable
  have h2 : Measurable fun τ : ℝ => π / (τ + t) :=
    measurable_const.div (measurable_id.add_const t)
  have h3 : Measurable fun τ : ℝ => Real.exp (-(π ^ 2 * y) / (τ + t)) :=
    Real.measurable_exp.comp (measurable_const.div (measurable_id.add_const t))
  exact ((measurable_wgt.mul h1).mul h2).mul h3

lemma abs_Lh_le {t c y : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) (hy : 0 < y) :
    |Lh t c y| ≤ (∫ τ in Ioc 0 π, wgt τ) *
      (π * (2 / (π ^ 2 * y) * Real.exp (-(π ^ 2 * y) / (2 * (π + 1))))) := by
  rw [← MeasureTheory.integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_wgt.mul_const _) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun τ hτ => Lh_integrand_le ht ht1 hc hy hτ)

lemma Lh_nonneg {t c y : ℝ} (ht : 0 ≤ t) : 0 ≤ Lh t c y := by
  refine setIntegral_nonneg measurableSet_Ioc (fun τ hτ => ?_)
  have h : 0 < τ + t := by linarith [hτ.1]
  have := wgt_nonneg τ
  positivity

lemma tendsto_Lh {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    Tendsto (fun t => Lh t c y) (𝓝[>] 0) (𝓝 (Lh 0 c y)) := by
  unfold Lh
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => wgt τ * (π * (2 / (π ^ 2 * y) * Real.exp (-(π ^ 2 * y) / (2 * (π + 1))))))
    (Eventually.of_forall fun t => (measurable_Lh_integrand t c y).aestronglyMeasurable)
    ?_ (integrableOn_wgt.mul_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun τ hτ => Lh_integrand_le ht.1.le ht.2.le hc hy hτ)
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
    have h0 : τ + 0 ≠ 0 := by rw [add_zero]; exact hτ.1.ne'
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    refine ((continuousAt_const.mul (by fun_prop)).mul
      (continuousAt_const.div (by fun_prop) h0)).mul ?_
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.div (by fun_prop) h0)

lemma integrable_VLt_joint {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    Integrable (fun p : Plane × ℝ => wgt p.2 * Real.exp (-(p.2 + t) * (‖p.1‖ ^ 2 + c)))
      (volume.prod (volume.restrict (Ioc 0 π))) := by
  have hm : AEStronglyMeasurable
      (fun p : Plane × ℝ => wgt p.2 * Real.exp (-(p.2 + t) * (‖p.1‖ ^ 2 + c)))
      (volume.prod (volume.restrict (Ioc 0 π))) :=
    ((measurable_wgt.comp measurable_snd).mul
      (by fun_prop : Continuous fun p : Plane × ℝ =>
        Real.exp (-(p.2 + t) * (‖p.1‖ ^ 2 + c))).measurable).aestronglyMeasurable
  have hx : ∀ τ : ℝ, (fun x : Plane => wgt τ * Real.exp (-(τ + t) * (‖x‖ ^ 2 + c))) =
      fun x : Plane => (wgt τ * Real.exp (-(τ + t) * c)) * Real.exp (-(τ + t) * ‖x‖ ^ 2) := by
    intro τ; funext x
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [integrable_prod_iff' hm]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
    rw [hx τ]
    exact (integrable_gaussian_plane (by linarith [hτ.1])).const_mul _
  · refine Integrable.mono' (integrableOn_wgt.mul_const (π / t))
      (hm.norm.prod_swap).integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hσ : 0 < τ + t := by linarith [hτ.1]
    have e : ∫ x : Plane, ‖wgt τ * Real.exp (-(τ + t) * (‖x‖ ^ 2 + c))‖ =
        (wgt τ * Real.exp (-(τ + t) * c)) * (π / (τ + t)) := by
      have : (fun x : Plane => ‖wgt τ * Real.exp (-(τ + t) * (‖x‖ ^ 2 + c))‖) =
          fun x : Plane => wgt τ * Real.exp (-(τ + t) * (‖x‖ ^ 2 + c)) := by
        funext x
        exact Real.norm_of_nonneg (mul_nonneg (wgt_nonneg _) (Real.exp_pos _).le)
      rw [this, hx τ, MeasureTheory.integral_const_mul, integral_gaussian_plane hσ]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_left Real.pi_pos.le ht (by linarith [hτ.1]))
      (by positivity) (wgt_nonneg _)
    exact mul_le_of_le_one_right (wgt_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc))

lemma fourier_VLt {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (ξ : Plane) :
    𝓕 (fun x : Plane => (VLt t (‖x‖ ^ 2 + c) : ℂ)) ξ = (Lh t c (‖ξ‖ ^ 2) : ℂ) := by
  set e : Plane → ℂ := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) with he
  set F : Plane → ℝ → ℂ := fun x τ =>
    e x * ((wgt τ * Real.exp (-(τ + t) * (‖x‖ ^ 2 + c)) : ℝ) : ℂ) with hF
  have hFint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 π))) := by
    have h1 := (integrable_VLt_joint ht hc).ofReal (𝕜 := ℂ)
    refine h1.bdd_mul (c := 1) ?_ (Eventually.of_forall fun p => ?_)
    · exact (by rw [he]; fun_prop : Continuous fun p : Plane × ℝ => e p.1).aestronglyMeasurable
    · simp only [he]
      rw [Complex.norm_exp_ofReal_mul_I]
  have hV : ∀ x : Plane, e x * (VLt t (‖x‖ ^ 2 + c) : ℂ) = ∫ τ in Ioc 0 π, F x τ := by
    intro x
    unfold VLt
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
  rw [Real.fourier_eq']
  have h0 : (∫ x : Plane, Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) * Complex.I) •
      (VLt t (‖x‖ ^ 2 + c) : ℂ)) = ∫ x : Plane, ∫ τ in Ioc 0 π, F x τ :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simpa only [he, smul_eq_mul] using hV x)
  rw [h0, integral_integral_swap hFint]
  unfold Lh
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
  have hσ : 0 < τ + t := by linarith [hτ.1]
  have h1 : ∫ x : Plane, F x τ =
      ((wgt τ * Real.exp (-(τ + t) * c) : ℝ) : ℂ) *
        𝓕 (fun x : Plane => (Real.exp (-(τ + t) * ‖x‖ ^ 2) : ℂ)) ξ := by
    rw [Real.fourier_eq', ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, he, smul_eq_mul]
    rw [show -(τ + t) * (‖x‖ ^ 2 + c) = -(τ + t) * c + -(τ + t) * ‖x‖ ^ 2 by ring, Real.exp_add]
    push_cast
    ring
  change ∫ x : Plane, F x τ = _
  rw [h1, fourier_gaussian_real hσ, ← Complex.ofReal_mul]
  congr 1
  ring

lemma VLt_le_exp {t s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    VLt t (s + c) ≤ (∫ τ in Ioc 0 π, wgt τ) * Real.exp (-t * s) := by
  rw [← MeasureTheory.integral_mul_const]
  refine setIntegral_mono_on (integrableOn_VLt t (s + c)) (integrableOn_wgt.mul_const _)
    measurableSet_Ioc (fun τ hτ => ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wgt_nonneg _)
  nlinarith [mul_nonneg hτ.1.le (add_nonneg hs hc), mul_nonneg ht hc]

lemma VLt_nonneg (t s : ℝ) : 0 ≤ VLt t s :=
  setIntegral_nonneg measurableSet_Ioc fun τ _ => mul_nonneg (wgt_nonneg _) (Real.exp_pos _).le

/-- The long range part `s ↦ VLt t (s + c)` with its Fourier transform `Lh t c`. -/
noncomputable def longPair {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) : RadialPair where
  f s := VLt t (s + c)
  g y := Lh t c y
  cont_f := (continuous_VLt t).comp (continuous_id.add continuous_const)
  cont_g := by
    refine continuous_iff_continuousAt.mpr (fun y0 => ?_)
    refine continuousAt_of_dominated (μ := volume.restrict (Ioc 0 π))
      (bound := fun τ => wgt τ * (π / t * Real.exp (π ^ 2 * (|y0| + 1) / t)))
      (Eventually.of_forall fun y => (measurable_Lh_integrand t c y).aestronglyMeasurable) ?_
      (integrableOn_wgt.mul_const _)
      (Eventually.of_forall fun τ => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds y0 one_pos] with y hy
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hσ : 0 < τ + t := by linarith [hτ.1]
    have h0 := wgt_nonneg τ
    have hπ := Real.pi_pos
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : Real.exp (-(τ + t) * c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)
    have h2 : π / (τ + t) ≤ π / t :=
      div_le_div_of_nonneg_left hπ.le ht (by linarith [hτ.1])
    have h3 : Real.exp (-(π ^ 2 * y) / (τ + t)) ≤ Real.exp (π ^ 2 * (|y0| + 1) / t) := by
      rw [Real.exp_le_exp]
      have hy1 : |y - y0| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hy
      have hy2 : -y ≤ |y0| + 1 := by
        have := abs_lt.mp hy1
        have := neg_le_abs y0
        linarith
      rw [show -(π ^ 2 * y) / (τ + t) = π ^ 2 * (-y) / (τ + t) by ring]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 (sq_nonneg π)) hσ.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) ht (by linarith [hτ.1])
    calc wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) * Real.exp (-(π ^ 2 * y) / (τ + t))
        ≤ wgt τ * 1 * (π / t) * Real.exp (π ^ 2 * (|y0| + 1) / t) := by
          gcongr
      _ = wgt τ * (π / t * Real.exp (π ^ 2 * (|y0| + 1) / t)) := by ring
  decay_f := by
    obtain ⟨C, hC⟩ := exp_le_quad ht
    refine ⟨(∫ τ in Ioc 0 π, wgt τ) * C, fun s hs => ?_⟩
    rw [abs_of_nonneg (VLt_nonneg _ _), mul_div_assoc]
    exact (VLt_le_exp hs hc ht.le).trans (mul_le_mul_of_nonneg_left (hC s hs)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ => wgt_nonneg _))
  decay_g := by
    have hπ := Real.pi_pos
    have hk : 0 < π ^ 2 / (π + t) := by positivity
    obtain ⟨C, hC⟩ := exp_le_quad hk
    refine ⟨(∫ τ in Ioc 0 π, wgt τ) * (π / t) * C, fun y hy => ?_⟩
    rw [abs_of_nonneg (Lh_nonneg ht.le), mul_div_assoc]
    have h : Lh t c y ≤ (∫ τ in Ioc 0 π, wgt τ) * (π / t) * Real.exp (-(π ^ 2 / (π + t)) * y) := by
      rw [mul_assoc, ← MeasureTheory.integral_mul_const]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (integrableOn_wgt.mul_const _) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
      have hσ : 0 < τ + t := by linarith [hτ.1]
      have h0 := wgt_nonneg τ
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (-(τ + t) * c) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)
      have h2 : π / (τ + t) ≤ π / t :=
        div_le_div_of_nonneg_left hπ.le ht (by linarith [hτ.1])
      have h3 : Real.exp (-(π ^ 2 * y) / (τ + t)) ≤ Real.exp (-(π ^ 2 / (π + t)) * y) := by
        rw [Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hσ (by linarith [hτ.2])
      calc wgt τ * Real.exp (-(τ + t) * c) * (π / (τ + t)) * Real.exp (-(π ^ 2 * y) / (τ + t))
          ≤ wgt τ * 1 * (π / t) * Real.exp (-(π ^ 2 / (π + t)) * y) := by gcongr
        _ = wgt τ * ((π / t) * Real.exp (-(π ^ 2 / (π + t)) * y)) := by ring
    refine h.trans (mul_le_mul_of_nonneg_left (hC y hy) (mul_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun _ _ => wgt_nonneg _) (by positivity)))
  fourier := fourier_VLt ht hc

/-! ### Structure factors and the long range lattice sum -/

/-- `S_x(m) = ∑_i e^{2πi⟨x_i, m*⟩}`. -/
noncomputable def SF (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (m : Fin 2 → ℤ) : ℂ :=
  ∑ i, Complex.exp (2 * π * Complex.I * (inner ℝ (x i) (dvec B m) : ℝ))

/-- `Re (S_x(m) conj S_y(m))`. -/
noncomputable def cr (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) (m : Fin 2 → ℤ) : ℝ :=
  (SF B x m * conj (SF B y m)).re

lemma norm_SF_le (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (m : Fin 2 → ℤ) : ‖SF B x m‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Fin n, ‖Complex.exp (2 * π * Complex.I * (inner ℝ (x i) (dvec B m) : ℝ))‖ = 1 := by
    intro i
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  simp [this]

lemma abs_cr_le (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) (m : Fin 2 → ℤ) : |cr B x y m| ≤ (n : ℝ) * n' := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (norm_SF_le B x m) (norm_SF_le B y m) (norm_nonneg _) (Nat.cast_nonneg _)

lemma dvec_zero (B : Module.Basis (Fin 2) ℝ Plane) : dvec B 0 = 0 := by
  have h : (icast (0 : Fin 2 → ℤ)) = 0 := by funext i; simp [icast]
  simp [dvec, h]

lemma SF_zero (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane) : SF B x 0 = n := by
  simp [SF, dvec_zero]

lemma cr_zero (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) : cr B x y 0 = (n : ℝ) * n' := by
  simp [cr, SF_zero]

lemma cr_self (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane) (m : Fin 2 → ℤ) :
    cr B x x m = Complex.normSq (SF B x m) := by
  rw [cr, Complex.mul_conj, Complex.ofReal_re]

lemma summable_pair_cr (P : RadialPair) (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ}
    (x : Fin n → Plane) (y : Fin n' → Plane) :
    Summable (fun m => P.g (‖dvec B m‖ ^ 2) * cr B x y m) := by
  refine Summable.of_norm_bounded ((P.summable_dual B).norm.mul_right ((n : ℝ) * n'))
    (fun m => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (abs_cr_le B x y m) (norm_nonneg _)

/-- Poisson summation for all pairs of two point sets. -/
lemma lattice_pairs (P : RadialPair) (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ}
    (x : Fin n → Plane) (y : Fin n' → Plane) :
    ∑ i, ∑ j, ∑' k : Fin 2 → ℤ, P.f (‖x i - y j + lvec B k‖ ^ 2) =
      (covol B)⁻¹ * ∑' m : Fin 2 → ℤ, P.g (‖dvec B m‖ ^ 2) * cr B x y m := by
  apply Complex.ofReal_injective
  have hs : ∀ (i : Fin n) (j : Fin n'), Summable (fun m =>
      Complex.exp (2 * π * Complex.I * (inner ℝ (x i - y j) (dvec B m) : ℝ)) *
        (P.g (‖dvec B m‖ ^ 2) : ℂ)) := by
    intro i j
    refine Summable.of_norm ((P.summable_dual B).norm.congr (fun m => ?_))
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    simp [Complex.mul_re, Complex.mul_im]
  have e : ∀ m, ∑ i, ∑ j, Complex.exp (2 * π * Complex.I *
        (inner ℝ (x i - y j) (dvec B m) : ℝ)) * (P.g (‖dvec B m‖ ^ 2) : ℂ) =
      (P.g (‖dvec B m‖ ^ 2) : ℂ) * (SF B x m * conj (SF B y m)) := by
    intro m
    unfold SF
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.exp_conj, ← Complex.exp_add, mul_comm]
    congr 2
    rw [inner_sub_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  have hsum : Summable (fun m => (P.g (‖dvec B m‖ ^ 2) : ℂ) * (SF B x m * conj (SF B y m))) := by
    refine (summable_sum (s := Finset.univ) (fun i _ =>
      summable_sum (s := Finset.univ) (fun j _ => hs i j))).congr e
  have h1 : ((∑ i, ∑ j, ∑' k : Fin 2 → ℤ, P.f (‖x i - y j + lvec B k‖ ^ 2) : ℝ) : ℂ) =
      ((covol B)⁻¹ : ℝ) * ∑' m, (P.g (‖dvec B m‖ ^ 2) : ℂ) * (SF B x m * conj (SF B y m)) := by
    rw [← tsum_congr e, Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hs i j),
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Summable.tsum_finsetSum (fun j _ => hs i j), Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => P.poisson B (x i - y j))
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_tsum hsum] at h2
  rw [h2]
  congr 2
  refine tsum_congr (fun m => ?_)
  rw [Complex.re_ofReal_mul]
  rfl

/-! ### The short range sums -/

/-- Short range interaction within a layer, damping `t`. -/
noncomputable def shortSelf (t : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ}
    (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, ∑' k : Fin 2 → ℤ, if i = j ∧ k = 0 then 0 else
    Real.exp (-t * ‖x i - x j + lvec B k‖ ^ 2) * VS (‖x i - x j + lvec B k‖ ^ 2)

/-- Short range interaction between the layers, damping `t`. -/
noncomputable def shortCross (t d : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ}
    (x : Fin n → Plane) (y : Fin n' → Plane) : ℝ :=
  ∑ i, ∑ j, ∑' k : Fin 2 → ℤ,
    Real.exp (-t * (‖x i - y j + lvec B k‖ ^ 2 + d ^ 2)) * VS (‖x i - y j + lvec B k‖ ^ 2 + d ^ 2)

lemma tendsto_exp_neg_mul (s : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-t * s)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t * s)) (𝓝 0) (𝓝 (Real.exp (-0 * s))) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * s)).tendsto 0
  simpa using tendsto_nhdsWithin_of_tendsto_nhds h

/-- Tannery's theorem for the damping factor. -/
lemma tendsto_tsum_damped {β : Type*} (s F : β → ℝ) (hs : ∀ k, 0 ≤ s k) (hF : ∀ k, 0 ≤ F k)
    (h : Summable F) :
    Tendsto (fun t => ∑' k, Real.exp (-t * s k) * F k) (𝓝[>] 0) (𝓝 (∑' k, F k)) := by
  refine tendsto_tsum_of_dominated_convergence h (fun k => ?_) ?_
  · simpa using (tendsto_exp_neg_mul (s k)).mul_const (F k)
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF k))]
    exact mul_le_of_le_one_left (hF k)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs k)))

lemma summable_shortSelf_term (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (i j : Fin n) : Summable (fun k : Fin 2 → ℤ =>
      if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2)) := by
  have h := summable_lattice_VS B (x i - x j) le_rfl
  simp only [add_zero] at h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h
  · split
    · exact le_rfl
    · exact VS_nonneg _
  · split
    · exact VS_nonneg _
    · exact le_rfl

lemma tendsto_shortSelf (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane) :
    Tendsto (fun t => shortSelf t B x) (𝓝[>] 0) (𝓝 (shortSelf 0 B x)) := by
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  have e : ∀ t : ℝ, (∑' k : Fin 2 → ℤ, if i = j ∧ k = 0 then 0 else
      Real.exp (-t * ‖x i - x j + lvec B k‖ ^ 2) * VS (‖x i - x j + lvec B k‖ ^ 2)) =
      ∑' k : Fin 2 → ℤ, Real.exp (-t * ‖x i - x j + lvec B k‖ ^ 2) *
        (if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2)) := fun t =>
    tsum_congr (fun k => by split <;> simp)
  have e0 : (∑' k : Fin 2 → ℤ, if i = j ∧ k = 0 then 0 else
      Real.exp (-0 * ‖x i - x j + lvec B k‖ ^ 2) * VS (‖x i - x j + lvec B k‖ ^ 2)) =
      ∑' k : Fin 2 → ℤ, (if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2)) :=
    tsum_congr (fun k => by simp)
  simp only [e]
  rw [show (∑' k : Fin 2 → ℤ, Real.exp (-0 * ‖x i - x j + lvec B k‖ ^ 2) *
      (if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2))) =
      ∑' k : Fin 2 → ℤ, (if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2)) from
    tsum_congr (fun k => by simp)]
  refine tendsto_tsum_damped _ _ (fun k => sq_nonneg _) (fun k => ?_)
    (summable_shortSelf_term B x i j)
  split
  · exact le_rfl
  · exact VS_nonneg _

lemma tendsto_shortCross (d : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ}
    (x : Fin n → Plane) (y : Fin n' → Plane) :
    Tendsto (fun t => shortCross t d B x y) (𝓝[>] 0) (𝓝 (shortCross 0 d B x y)) := by
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact tendsto_tsum_damped _ _ (fun k => by positivity) (fun k => VS_nonneg _)
    (summable_lattice_VS B (x i - y j) (sq_nonneg d))

/-! ### The background -/

/-- `∫_{ℝ²} VS(|v|² + c) dv`. -/
noncomputable def SI (c : ℝ) : ℝ := ∫ v : Plane, VS (‖v‖ ^ 2 + c)

lemma integrable_VS_joint {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : Plane × ℝ => wgt p.2 * Real.exp (-p.2 * (‖p.1‖ ^ 2 + c)))
      (volume.prod (volume.restrict (Ioi π))) := by
  have hm : AEStronglyMeasurable
      (fun p : Plane × ℝ => wgt p.2 * Real.exp (-p.2 * (‖p.1‖ ^ 2 + c)))
      (volume.prod (volume.restrict (Ioi π))) :=
    ((measurable_wgt.comp measurable_snd).mul
      (by fun_prop : Continuous fun p : Plane × ℝ =>
        Real.exp (-p.2 * (‖p.1‖ ^ 2 + c))).measurable).aestronglyMeasurable
  have hx : ∀ τ : ℝ, (fun x : Plane => wgt τ * Real.exp (-τ * (‖x‖ ^ 2 + c))) =
      fun x : Plane => (wgt τ * Real.exp (-τ * c)) * Real.exp (-τ * ‖x‖ ^ 2) := by
    intro τ; funext x
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [integrable_prod_iff' hm]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    rw [hx τ]
    exact (integrable_gaussian_plane (Real.pi_pos.trans hτ)).const_mul _
  · have hb : IntegrableOn (fun τ : ℝ => (Real.sqrt π)⁻¹ * π * τ ^ (-(3 / 2) : ℝ)) (Ioi π) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) Real.pi_pos).const_mul _
    refine Integrable.mono' hb (hm.norm.prod_swap).integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hτ0 : 0 < τ := Real.pi_pos.trans hτ
    have e : ∫ x : Plane, ‖wgt τ * Real.exp (-τ * (‖x‖ ^ 2 + c))‖ =
        (wgt τ * Real.exp (-τ * c)) * (π / τ) := by
      have : (fun x : Plane => ‖wgt τ * Real.exp (-τ * (‖x‖ ^ 2 + c))‖) =
          fun x : Plane => wgt τ * Real.exp (-τ * (‖x‖ ^ 2 + c)) := by
        funext x
        exact Real.norm_of_nonneg (mul_nonneg (wgt_nonneg _) (Real.exp_pos _).le)
      rw [this, hx τ, MeasureTheory.integral_const_mul, integral_gaussian_plane hτ0]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e]
    have h1 : Real.exp (-τ * c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)
    have h2 : wgt τ * (π / τ) = (Real.sqrt π)⁻¹ * π * τ ^ (-(3 / 2) : ℝ) := by
      rw [wgt_eq hτ0.le, show (-(3 / 2) : ℝ) = -(1 / 2) + (-1) by norm_num,
        Real.rpow_add hτ0, Real.rpow_neg_one]
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (wgt_nonneg _) h1) (by positivity)

lemma integrable_VS_plane {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun v : Plane => VS (‖v‖ ^ 2 + c)) :=
  (integrable_VS_joint hc).integral_prod_left

lemma tendsto_integral_damped {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t => ∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c))
      (𝓝[>] 0) (𝓝 (SI c)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v : Plane => VS (‖v‖ ^ 2 + c))
    (Eventually.of_forall fun t => ?_) ?_ (integrable_VS_plane hc)
    (Eventually.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : Plane => Real.exp (-t * (‖v‖ ^ 2 + c))
      ).aestronglyMeasurable.mul (integrable_VS_plane hc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun v => ?_
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (VS_nonneg _))]
    exact mul_le_of_le_one_left (VS_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  · simpa using (tendsto_exp_neg_mul (‖v‖ ^ 2 + c)).mul_const (VS (‖v‖ ^ 2 + c))

lemma integral_VLt_plane {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    ∫ v : Plane, VLt t (‖v‖ ^ 2 + c) = Lh t c 0 := by
  have h := fourier_VLt ht hc (0 : Plane)
  rw [Real.fourier_eq', norm_zero, zero_pow two_ne_zero] at h
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

lemma integrable_VLt_plane {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    Integrable (fun v : Plane => VLt t (‖v‖ ^ 2 + c)) :=
  (integrable_VLt_joint ht hc).integral_prod_left

lemma background_split {t d : ℝ} (ht : 0 < t) (hd : d ≠ 0) :
    background t d = Lh t 0 0 + Lh t (d ^ 2) 0 +
      ((∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + 0)) * VS (‖v‖ ^ 2 + 0)) +
        ∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + d ^ 2)) * VS (‖v‖ ^ 2 + d ^ 2)) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hint : ∀ c : ℝ, 0 ≤ c → Integrable (fun v : Plane =>
      Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c)) := by
    intro c hc
    refine (integrable_VS_plane hc).bdd_mul (c := 1)
      (by fun_prop : Continuous fun v : Plane => Real.exp (-t * (‖v‖ ^ 2 + c))
        ).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have h1 : ∀ c : ℝ, 0 ≤ c → Integrable (fun v : Plane =>
      VLt t (‖v‖ ^ 2 + c) + Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c)) :=
    fun c hc => (integrable_VLt_plane ht hc).add (hint c hc)
  have h2 : ∀ c : ℝ, 0 ≤ c → ∫ v : Plane,
      (VLt t (‖v‖ ^ 2 + c) + Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c)) =
      Lh t c 0 + ∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + c)) * VS (‖v‖ ^ 2 + c) := by
    intro c hc
    rw [integral_add (integrable_VLt_plane ht hc) (hint c hc), integral_VLt_plane ht hc]
  have h3 : background t d = ∫ v : Plane,
      ((VLt t (‖v‖ ^ 2 + 0) + Real.exp (-t * (‖v‖ ^ 2 + 0)) * VS (‖v‖ ^ 2 + 0)) +
        (VLt t (‖v‖ ^ 2 + d ^ 2) + Real.exp (-t * (‖v‖ ^ 2 + d ^ 2)) * VS (‖v‖ ^ 2 + d ^ 2))) := by
    unfold background
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : Plane)] with v hv
    have hv' : 0 < ‖v‖ ^ 2 := by
      have := norm_pos_iff.mpr hv; positivity
    rw [add_zero, ← coulomb_split t hv', ← coulomb_split t (by positivity)]
  rw [h3, integral_add (h1 0 le_rfl) (h1 _ hd2.le), h2 0 le_rfl, h2 _ hd2.le]
  ring

/-! ### Assembly -/

/-- `lim (V̂_L - Ŵ_L)` at frequency zero. -/
noncomputable def Zz (d : ℝ) : ℝ :=
  ∫ τ in Ioc 0 π, wgt τ * (π / τ) * (1 - Real.exp (-τ * d ^ 2))

lemma Lh_sub_zero {t d : ℝ} (ht : 0 < t) :
    Lh t 0 0 - Lh t (d ^ 2) 0 =
      ∫ τ in Ioc 0 π, wgt τ * (π / (τ + t)) * (1 - Real.exp (-(τ + t) * d ^ 2)) := by
  have hint : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun τ => wgt τ * Real.exp (-(τ + t) * c) *
      (π / (τ + t)) * Real.exp (-(π ^ 2 * 0) / (τ + t))) (Ioc 0 π) := by
    intro c hc
    refine Integrable.mono' (integrableOn_wgt.mul_const (π / t))
      (measurable_Lh_integrand t c 0).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hσ : 0 < τ + t := by linarith [hτ.1]
    have h0 := wgt_nonneg τ
    have hπ := Real.pi_pos
    rw [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_left hπ.le ht (by linarith [hτ.1])) (by positivity) h0
    exact mul_le_of_le_one_right h0
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc))
  unfold Lh
  rw [← integral_sub (hint 0 le_rfl) (hint _ (sq_nonneg d))]
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
  simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

lemma tendsto_Lh_sub (d : ℝ) :
    Tendsto (fun t => Lh t 0 0 - Lh t (d ^ 2) 0) (𝓝[>] 0) (𝓝 (Zz d)) := by
  have h : Tendsto (fun t => ∫ τ in Ioc 0 π,
      wgt τ * (π / (τ + t)) * (1 - Real.exp (-(τ + t) * d ^ 2))) (𝓝[>] 0) (𝓝 (Zz d)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ => wgt τ * (π * d ^ 2))
      (Eventually.of_forall fun t => ?_) ?_ (integrableOn_wgt.mul_const _) ?_
    · have h2 : Measurable fun τ : ℝ => π / (τ + t) :=
        measurable_const.div (measurable_id.add_const t)
      have h3 : Measurable fun τ : ℝ => 1 - Real.exp (-(τ + t) * d ^ 2) :=
        (by fun_prop : Continuous fun τ : ℝ => 1 - Real.exp (-(τ + t) * d ^ 2)).measurable
      exact ((measurable_wgt.mul h2).mul h3).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
      have hσ : 0 < τ + t := by linarith [hτ.1]
      have h0 := wgt_nonneg τ
      have hπ := Real.pi_pos
      have h1 : 0 ≤ 1 - Real.exp (-(τ + t) * d ^ 2) := by
        have : Real.exp (-(τ + t) * d ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg d))
        linarith
      have h2 : 1 - Real.exp (-(τ + t) * d ^ 2) ≤ (τ + t) * d ^ 2 := by
        have := Real.add_one_le_exp (-(τ + t) * d ^ 2)
        nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc wgt τ * (π / (τ + t)) * (1 - Real.exp (-(τ + t) * d ^ 2))
          ≤ wgt τ * (π / (τ + t)) * ((τ + t) * d ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = wgt τ * (π * d ^ 2) := by field_simp
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
      have h0 : τ + 0 ≠ 0 := by rw [add_zero]; exact hτ.1.ne'
      have hc : ContinuousAt
          (fun t : ℝ => wgt τ * (π / (τ + t)) * (1 - Real.exp (-(τ + t) * d ^ 2))) 0 :=
        (continuousAt_const.mul (continuousAt_const.div (by fun_prop) h0)).mul
          (by fun_prop)
      have := hc.tendsto
      simp only [add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Lh_sub_zero ht).symm

lemma tendsto_VLt_zero : Tendsto (fun t => VLt t 0) (𝓝[>] 0) (𝓝 (VLt 0 0)) := by
  have h : ∀ t, VLt t 0 = VLt 0 0 := by
    intro t; simp [VLt]
  simp only [h]
  exact tendsto_const_nhds

/-- `A = cellArea`, `δ = (n₁ - n₂)/2`. -/
noncomputable def Bilayer.dn (C : Bilayer) : ℝ := ((C.n₁ : ℝ) - C.n₂) / 2

/-- The summand of the reciprocal lattice sum of the Ewald formula. -/
noncomputable def dualTerm (t d : ℝ) (C : Bilayer) (m : Fin 2 → ℤ) : ℝ :=
  if m = 0 then 0 else
    Lh t 0 (‖dvec C.basis m‖ ^ 2) * (cr C.basis C.X C.X m + cr C.basis C.Y C.Y m) +
      2 * Lh t (d ^ 2) (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m

/-- The Ewald formula for the Coulomb energy per cell (layer distance `d`). -/
noncomputable def ewald (C : Bilayer) (d : ℝ) : ℝ :=
  (1 / 2) * shortSelf 0 C.basis C.X + (1 / 2) * shortSelf 0 C.basis C.Y
    + shortCross 0 d C.basis C.X C.Y
    + (2 * cellArea C.basis)⁻¹ * ∑' m, dualTerm 0 d C m
    + C.dn ^ 2 / cellArea C.basis * Zz d
    - cellArea C.basis * (VLt 0 0 + SI 0 + SI (d ^ 2))

lemma dvec_norm_lower (B : Module.Basis (Fin 2) ℝ Plane) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : Fin 2 → ℤ, m ≠ 0 → c ≤ ‖dvec B m‖ ^ 2 := by
  let T : Plane →ₗ[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (bmat B).transpose).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  obtain ⟨c, hc, hb⟩ := (LinearMap.toContinuousLinearMap T).bound
  refine ⟨(c ^ 2)⁻¹, by positivity, fun m hm => ?_⟩
  have hu : T (dvec B m) = icast m := by
    change Matrix.mulVec (bmat B).transpose (Matrix.mulVec (bmat B)⁻¹.transpose (icast m)) = icast m
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, bmat_inv_mul, Matrix.transpose_one,
      Matrix.one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have h1 : (1 : ℝ) ≤ c * ‖dvec B m‖ := by
    have h2 : (1 : ℝ) ≤ ‖icast m i‖ := by
      rw [Real.norm_eq_abs]
      unfold icast
      exact_mod_cast Int.one_le_abs hi
    refine h2.trans ((norm_le_pi_norm (icast m) i).trans ?_)
    rw [← hu]
    exact hb _
  have h3 := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow, mul_pow] at h3
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h3

lemma tendsto_tsum_dualTerm (d : ℝ) (C : Bilayer) :
    Tendsto (fun t => ∑' m, dualTerm t d C m) (𝓝[>] 0) (𝓝 (∑' m, dualTerm 0 d C m)) := by
  obtain ⟨c0, hc0, hlow⟩ := dvec_norm_lower C.basis
  set K : ℝ := (∫ τ in Ioc 0 π, wgt τ) * (π * (2 / (π ^ 2 * c0))) with hK
  have hI : 0 ≤ ∫ τ in Ioc 0 π, wgt τ :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => wgt_nonneg _
  have hK0 : 0 ≤ K := mul_nonneg hI (by positivity)
  set E : (Fin 2 → ℤ) → ℝ := fun m =>
    Real.exp (-(π ^ 2 / (2 * (π + 1))) * ‖dvec C.basis m‖ ^ 2) with hE
  have hEs : Summable E := by
    have hk : 0 < π ^ 2 / (2 * (π + 1)) := by have := Real.pi_pos; positivity
    obtain ⟨D, hD⟩ := exp_le_quad hk
    refine Complex.summable_ofReal.mp (summable_dvec C.basis
      (quadDecay_radial (f := fun s => Real.exp (-(π ^ 2 / (2 * (π + 1))) * s)) ⟨D, fun s hs => ?_⟩))
    rw [abs_of_pos (Real.exp_pos _)]; exact hD s hs
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c : ℝ, 0 ≤ c → ∀ m : Fin 2 → ℤ, m ≠ 0 →
      |Lh t c (‖dvec C.basis m‖ ^ 2)| ≤ K * E m := by
    intro t ht ht1 c hc m hm
    have hy : 0 < ‖dvec C.basis m‖ ^ 2 := hc0.trans_le (hlow m hm)
    refine (abs_Lh_le ht ht1 hc hy).trans ?_
    have h1 : 2 / (π ^ 2 * ‖dvec C.basis m‖ ^ 2) ≤ 2 / (π ^ 2 * c0) := by
      have := Real.pi_pos
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hlow m hm) (sq_nonneg _))
    have h2 : Real.exp (-(π ^ 2 * ‖dvec C.basis m‖ ^ 2) / (2 * (π + 1))) = E m := by
      simp only [hE]; congr 1; ring
    rw [h2, hK]
    have h4 : π * (2 / (π ^ 2 * ‖dvec C.basis m‖ ^ 2) * E m) ≤ π * (2 / (π ^ 2 * c0) * E m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) Real.pi_pos.le
    refine (mul_le_mul_of_nonneg_left h4 hI).trans (le_of_eq ?_)
    ring
  set M : ℝ := (C.n₁ : ℝ) * C.n₁ + C.n₂ * C.n₂ + 2 * (C.n₁ * C.n₂) with hM
  refine tendsto_tsum_of_dominated_convergence ((hEs.mul_left K).mul_right M) (fun m => ?_) ?_
  · unfold dualTerm
    split
    · exact tendsto_const_nhds
    · rename_i hm
      have hy : 0 < ‖dvec C.basis m‖ ^ 2 := hc0.trans_le (hlow m hm)
      exact ((tendsto_Lh le_rfl hy).mul_const _).add
        (((tendsto_Lh (sq_nonneg d) hy).const_mul 2).mul_const _)
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht m
    unfold dualTerm
    split
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (by positivity)
    · rename_i hm
      have h1 := hbound t ht.1.le ht.2.le 0 le_rfl m hm
      have h2 := hbound t ht.1.le ht.2.le _ (sq_nonneg d) m hm
      have hKE : 0 ≤ K * E m := mul_nonneg hK0 (Real.exp_pos _).le
      have a1 := abs_cr_le C.basis C.X C.X m
      have a2 := abs_cr_le C.basis C.Y C.Y m
      have a3 := abs_cr_le C.basis C.X C.Y m
      rw [Real.norm_eq_abs, hM, mul_add, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← mul_add, abs_mul]
        exact mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add a1 a2)) (abs_nonneg _) hKE
      · rw [abs_mul, abs_mul, abs_two, mul_assoc,
          show K * E m * (2 * ((C.n₁ : ℝ) * C.n₂)) = 2 * (K * E m * ((C.n₁ : ℝ) * C.n₂)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2 a3 (abs_nonneg _) hKE) zero_le_two

lemma summable_dualTerm {t d : ℝ} (ht : 0 < t) (C : Bilayer) : Summable (dualTerm t d C) := by
  have h1 := summable_pair_cr (longPair ht le_rfl) C.basis C.X C.X
  have h2 := summable_pair_cr (longPair ht le_rfl) C.basis C.Y C.Y
  have h3 := summable_pair_cr (longPair ht (sq_nonneg d)) C.basis C.X C.Y
  have h := (h1.add h2).add (h3.mul_left 2)
  refine (h.update 0 0).congr (fun m => ?_)
  unfold dualTerm
  by_cases hm : m = 0
  · simp [hm]
  · rw [Function.update_of_ne hm, if_neg hm]
    simp only [longPair]
    ring

lemma selfSum_split {t : ℝ} (ht : 0 < t) (C : Bilayer) {n : ℕ} (x : Fin n → Plane)
    (hx : ∀ i j k, x i - x j = latVec C.basis k → i = j) :
    selfSum t C.basis x = shortSelf t C.basis x
      + ((covol C.basis)⁻¹ * ∑' m, Lh t 0 (‖dvec C.basis m‖ ^ 2) * cr C.basis x x m
        - n * VLt t 0) := by
  have hp := lattice_pairs (longPair ht le_rfl) C.basis x x
  simp only [longPair, add_zero] at hp
  rw [← hp]
  have hn : (n : ℝ) * VLt t 0 = ∑ i : Fin n, ∑ j : Fin n, if i = j then VLt t 0 else 0 := by
    simp
  rw [hn, ← Finset.sum_sub_distrib]
  unfold selfSum shortSelf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hL : Summable (fun k : Fin 2 → ℤ => VLt t (‖x i - x j + lvec C.basis k‖ ^ 2)) := by
    have := (longPair ht le_rfl).summable_shift C.basis (x i - x j)
    simpa only [longPair, add_zero] using this
  have hS : Summable (fun k : Fin 2 → ℤ => if i = j ∧ k = 0 then 0 else
      Real.exp (-t * ‖x i - x j + lvec C.basis k‖ ^ 2) * VS (‖x i - x j + lvec C.basis k‖ ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_shortSelf_term C.basis x i j)
    · split
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (VS_nonneg _)
    · split
      · exact le_rfl
      · exact mul_le_of_le_one_left (VS_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  have hE : Summable (fun k : Fin 2 → ℤ => if i = j ∧ k = 0 then VLt t 0 else 0) := by
    refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
    rw [Finset.mem_singleton] at hk
    exact if_neg (fun h => hk h.2)
  have hE' : (∑' k : Fin 2 → ℤ, if i = j ∧ k = 0 then VLt t 0 else 0) =
      if i = j then VLt t 0 else 0 := by
    rw [tsum_eq_single 0 (fun k hk => if_neg (fun h => hk h.2))]
    simp
  have key : ∀ k : Fin 2 → ℤ,
      (if i = j ∧ k = 0 then 0 else coulomb t (‖x i - x j + latVec C.basis k‖ ^ 2)) =
      (if i = j ∧ k = 0 then 0 else
        Real.exp (-t * ‖x i - x j + lvec C.basis k‖ ^ 2) * VS (‖x i - x j + lvec C.basis k‖ ^ 2))
      + (VLt t (‖x i - x j + lvec C.basis k‖ ^ 2) - if i = j ∧ k = 0 then VLt t 0 else 0) := by
    intro k
    rw [latVec_eq_lvec]
    by_cases h : i = j ∧ k = 0
    · have h0 : lvec C.basis (0 : Fin 2 → ℤ) = 0 := by simp [lvec]
      obtain ⟨rfl, rfl⟩ := h
      simp [h0]
    · rw [if_neg h, if_neg h, if_neg h, sub_zero]
      have hne : x i - x j + lvec C.basis k ≠ 0 := by
        intro h0
        have h1 : x i - x j = latVec C.basis (-k) := by
          have h2 : latVec C.basis (-k) = -lvec C.basis k := by
            rw [latVec_eq_lvec]; simp [lvec]
          rw [h2]; exact eq_neg_of_add_eq_zero_left h0
        have hij := hx i j (-k) h1
        refine h ⟨hij, ?_⟩
        rw [hij, sub_self, zero_add] at h0
        have h3 := Fintype.linearIndependent_iff.mp C.basis.linearIndependent
          (fun l => (k l : ℝ)) h0
        funext l
        exact_mod_cast h3 l
      have hpos : 0 < ‖x i - x j + lvec C.basis k‖ ^ 2 := by
        have := norm_pos_iff.mpr hne; positivity
      rw [coulomb_split t hpos, add_comm]
  rw [tsum_congr key, hS.tsum_add (hL.sub hE), hL.tsum_sub hE, hE']

lemma crossSum_split {t d : ℝ} (ht : 0 < t) (hd : d ≠ 0) (C : Bilayer) :
    crossSum t d C.basis C.X C.Y = shortCross t d C.basis C.X C.Y
      + (covol C.basis)⁻¹ * ∑' m, Lh t (d ^ 2) (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m := by
  have hp := lattice_pairs (longPair ht (sq_nonneg d)) C.basis C.X C.Y
  simp only [longPair] at hp
  rw [← hp]
  unfold crossSum shortCross
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hL : Summable (fun k : Fin 2 → ℤ => VLt t (‖C.X i - C.Y j + lvec C.basis k‖ ^ 2 + d ^ 2)) :=
    (longPair ht (sq_nonneg d)).summable_shift C.basis (C.X i - C.Y j)
  have hS : Summable (fun k : Fin 2 → ℤ =>
      Real.exp (-t * (‖C.X i - C.Y j + lvec C.basis k‖ ^ 2 + d ^ 2)) *
        VS (‖C.X i - C.Y j + lvec C.basis k‖ ^ 2 + d ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (VS_nonneg _))
      (fun k => mul_le_of_le_one_left (VS_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
      (summable_lattice_VS C.basis (C.X i - C.Y j) (sq_nonneg d))
  rw [← hS.tsum_add hL]
  refine tsum_congr (fun k => ?_)
  have hd2 : 0 < d ^ 2 := by positivity
  rw [latVec_eq_lvec, coulomb_split t (by positivity), add_comm]

lemma regEnergy_eq {t d : ℝ} (ht : 0 < t) (hd : d ≠ 0) (C : Bilayer) :
    C.regEnergy d t =
      (1 / 2) * (shortSelf t C.basis C.X - C.n₁ * VLt t 0)
      + (1 / 2) * (shortSelf t C.basis C.Y - C.n₂ * VLt t 0)
      + shortCross t d C.basis C.X C.Y
      + (2 * cellArea C.basis)⁻¹ * ∑' m, dualTerm t d C m
      + C.dn ^ 2 / cellArea C.basis * (Lh t 0 0 - Lh t (d ^ 2) 0)
      - cellArea C.basis *
        ((∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + 0)) * VS (‖v‖ ^ 2 + 0)) +
          ∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + d ^ 2)) * VS (‖v‖ ^ 2 + d ^ 2)) := by
  unfold Bilayer.regEnergy
  rw [selfSum_split ht C C.X C.X_incongruent, selfSum_split ht C C.Y C.Y_incongruent,
    crossSum_split ht hd C, background_split ht hd]
  rw [← cellArea_eq_covol]
  have hA := (cellArea_pos C.basis).ne'
  -- separate the zero frequency
  have s1 := summable_pair_cr (longPair ht le_rfl) C.basis C.X C.X
  have s2 := summable_pair_cr (longPair ht le_rfl) C.basis C.Y C.Y
  have s3 := summable_pair_cr (longPair ht (sq_nonneg d)) C.basis C.X C.Y
  simp only [longPair] at s1 s2 s3
  have hsplit : ∑' m, dualTerm t d C m =
      (∑' m, Lh t 0 (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m)
      + (∑' m, Lh t 0 (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m)
      + 2 * (∑' m, Lh t (d ^ 2) (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)
      - (Lh t 0 0 * ((C.n₁ : ℝ) * C.n₁ + C.n₂ * C.n₂) + 2 * Lh t (d ^ 2) 0 * (C.n₁ * C.n₂)) := by
    have s := (s1.add s2).add (s3.mul_left 2)
    rw [← tsum_mul_left, ← s1.tsum_add s2, ← (s1.add s2).tsum_add (s3.mul_left 2),
      s.tsum_eq_add_tsum_ite 0]
    have e : (∑' m : Fin 2 → ℤ, if m = 0 then 0 else
        Lh t 0 (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m +
          Lh t 0 (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m +
          2 * (Lh t (d ^ 2) (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)) =
        ∑' m, dualTerm t d C m := by
      refine tsum_congr (fun m => ?_)
      unfold dualTerm
      split
      · rfl
      · ring
    rw [e]
    simp only [dvec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      cr_zero]
    ring
  rw [hsplit]
  have hn : (C.n₁ : ℝ) + C.n₂ = 2 * cellArea C.basis := C.filling
  have h1 : (C.n₁ : ℝ) = cellArea C.basis + C.dn := by unfold Bilayer.dn; linarith
  have h2 : (C.n₂ : ℝ) = cellArea C.basis - C.dn := by unfold Bilayer.dn; linarith
  rw [h1, h2]
  field_simp
  ring

/-- The regularised energies converge, and the limit is given by the Ewald formula. -/
theorem hasEnergy_ewald (C : Bilayer) {d : ℝ} (hd : d ≠ 0) : HasEnergy C d (ewald C d) := by
  have h0 : ewald C d =
      (1 / 2) * (shortSelf 0 C.basis C.X - C.n₁ * VLt 0 0)
      + (1 / 2) * (shortSelf 0 C.basis C.Y - C.n₂ * VLt 0 0)
      + shortCross 0 d C.basis C.X C.Y
      + (2 * cellArea C.basis)⁻¹ * ∑' m, dualTerm 0 d C m
      + C.dn ^ 2 / cellArea C.basis * Zz d
      - cellArea C.basis * (SI 0 + SI (d ^ 2)) := by
    unfold ewald
    have hn : (C.n₁ : ℝ) + C.n₂ = 2 * cellArea C.basis := C.filling
    have h2 : (C.n₂ : ℝ) = 2 * cellArea C.basis - C.n₁ := by linarith
    rw [h2]; ring
  unfold HasEnergy
  rw [h0]
  have h : Tendsto (fun t =>
      (1 / 2) * (shortSelf t C.basis C.X - C.n₁ * VLt t 0)
      + (1 / 2) * (shortSelf t C.basis C.Y - C.n₂ * VLt t 0)
      + shortCross t d C.basis C.X C.Y
      + (2 * cellArea C.basis)⁻¹ * ∑' m, dualTerm t d C m
      + C.dn ^ 2 / cellArea C.basis * (Lh t 0 0 - Lh t (d ^ 2) 0)
      - cellArea C.basis *
        ((∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + 0)) * VS (‖v‖ ^ 2 + 0)) +
          ∫ v : Plane, Real.exp (-t * (‖v‖ ^ 2 + d ^ 2)) * VS (‖v‖ ^ 2 + d ^ 2)))
      (𝓝[>] 0) (𝓝 (
      (1 / 2) * (shortSelf 0 C.basis C.X - C.n₁ * VLt 0 0)
      + (1 / 2) * (shortSelf 0 C.basis C.Y - C.n₂ * VLt 0 0)
      + shortCross 0 d C.basis C.X C.Y
      + (2 * cellArea C.basis)⁻¹ * ∑' m, dualTerm 0 d C m
      + C.dn ^ 2 / cellArea C.basis * Zz d
      - cellArea C.basis * (SI 0 + SI (d ^ 2)))) := by
    refine Tendsto.sub (Tendsto.add (Tendsto.add (Tendsto.add (Tendsto.add ?_ ?_) ?_) ?_) ?_) ?_
    · exact ((tendsto_shortSelf _ _).sub (tendsto_VLt_zero.const_mul _)).const_mul _
    · exact ((tendsto_shortSelf _ _).sub (tendsto_VLt_zero.const_mul _)).const_mul _
    · exact tendsto_shortCross _ _ _ _
    · exact (tendsto_tsum_dualTerm d C).const_mul _
    · exact (tendsto_Lh_sub d).const_mul _
    · exact ((tendsto_integral_damped le_rfl).add (tendsto_integral_damped (sq_nonneg d))).const_mul _
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (regEnergy_eq ht hd C).symm

end SQ
