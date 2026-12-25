import SQ.A.Torus
import SQ.A.Rigidity
import SQ.B.Main

/-!
# Theorems A and 1A from auxiliary functions

`AuxA α` lists the properties of the two auxiliary radial pairs `φ` (with `φ̂ = -φ`) and `m`.
They are constructed from the numerical certificate in `SQ/A/Certificate.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

namespace SQ

/-- `λ_-(s) = (1+α)e^{-πs} - (φ + f)/2`, `f = m̂`. -/
noncomputable def lmA (α : ℝ) (φ M : RadialPair) (s : ℝ) : ℝ :=
  (1 + α) * Real.exp (-(π * s)) - (φ.f s + M.g s) / 2
/-- `λ_+(s) = (1-α)e^{-πs} - (φ - f)/2`. -/
noncomputable def lpA (α : ℝ) (φ M : RadialPair) (s : ℝ) : ℝ :=
  (1 - α) * Real.exp (-(π * s)) - (φ.f s - M.g s) / 2

structure AuxA (α : ℝ) where
  φ : RadialPair
  M : RadialPair
  anti : ∀ s, φ.g s = -φ.f s
  lm_nonneg : ∀ s, 0 < s → 0 ≤ lmA α φ M s
  lp_nonneg : ∀ s, 0 ≤ s → 0 ≤ lpA α φ M s
  lp0_pos : 0 < lpA α φ M 0
  m_nonneg : ∀ s, 0 ≤ s → 0 ≤ M.f s
  lm_zero : ∀ s, 0 < s → lmA α φ M s = 0 → ∃ n : ℕ, s = 2 * n
  lp_zero : ∀ s, 0 ≤ s → lpA α φ M s = 0 → ∃ n : ℕ, s = 2 * n + 1
  lm_contact : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → Even (a + b) →
    lmA α φ M ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = 0
  lp_contact : ∀ a b : ℤ, Odd (a + b) → lpA α φ M ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = 0
  m_contact : ∀ a b : ℤ, M.f (((a : ℝ) + 1 / 2) ^ 2 + ((b : ℝ) + 1 / 2) ^ 2) = 0

/-! ### Gaussian lattice sums over `ℤ²` -/

noncomputable def wz (k : Fin 2 → ℤ) : ℝ := Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))

lemma summable_radial_int {f : ℝ → ℝ} (hf : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 2) :
    Summable (fun k : Fin 2 → ℤ => f ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
  refine (summable_lattice_decay squareBilayer.basis 0 hf).congr (fun k => ?_)
  rw [zero_add, AuxB.lvec_square, AuxB.norm_sq_intVec]

lemma summable_wz : Summable wz := by
  obtain ⟨C, hC⟩ := exp_le_quad Real.pi_pos
  exact summable_radial_int (f := fun s => Real.exp (-π * s))
    ⟨C, fun s hs => by rw [abs_of_pos (Real.exp_pos _)]; exact hC s hs⟩

lemma summable_wz_sign : Summable (fun k : Fin 2 → ℤ => wz k * (-1 : ℝ) ^ (k 0 + k 1)) := by
  refine Summable.of_norm (summable_wz.congr (fun k => ?_))
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, wz,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma eSqA_eq (α : ℝ) : eSqA α = 2 * (∑' k, wz k)
    + 2 * α * ∑' k : Fin 2 → ℤ, wz k * (-1 : ℝ) ^ (k 0 + k 1) := by
  unfold eSqA
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (summable_wz.mul_left 2).tsum_add (summable_wz_sign.mul_left (2 * α))]
  refine tsum_congr (fun k => ?_)
  unfold wz
  ring

/-- `2 λ_-(0) = E_sq(α)`, by Poisson summation on `ℤ²`. -/
lemma lm_zero_eq {α : ℝ} (A : AuxA α) : lmA α A.φ A.M 0 = eSqA α / 2 := by
  -- `∑ φ = 0`
  have hdvec : ∀ m : Fin 2 → ℤ, ‖dvec squareBilayer.basis m‖ ^ 2 = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 :=
    fun m => by rw [AuxB.dvec_square, AuxB.norm_sq_intVec]
  have hcov : covol squareBilayer.basis = 1 := by
    rw [← cellArea_eq_covol, AuxB.cellArea_square]
  have sf := summable_radial_int A.φ.decay_f
  have sg := summable_radial_int A.M.decay_g
  have hphi : ∑' k : Fin 2 → ℤ, A.φ.f ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) = 0 := by
    have h := A.φ.poisson squareBilayer.basis 0
    simp only [zero_add, AuxB.lvec_square, AuxB.norm_sq_intVec, hcov, inv_one, Complex.ofReal_one,
      one_mul, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hdvec] at h
    rw [← Complex.ofReal_tsum, Complex.ofReal_inj] at h
    simp only [A.anti, tsum_neg] at h
    linarith
  have hM : ∑' k : Fin 2 → ℤ, A.M.g ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * (-1 : ℝ) ^ (k 0 + k 1)
      = 0 := by
    have h := A.M.poisson squareBilayer.basis halfVec
    have h0 : ∀ k : Fin 2 → ℤ, A.M.f (‖halfVec + lvec squareBilayer.basis k‖ ^ 2) = 0 := by
      intro k
      have e : ‖halfVec + lvec squareBilayer.basis k‖ ^ 2 =
          (((k 0 : ℤ) : ℝ) + 1 / 2) ^ 2 + (((k 1 : ℤ) : ℝ) + 1 / 2) ^ 2 := by
        rw [AuxB.lvec_square, ← real_inner_self_eq_norm_sq, inner_plane]
        simp [halfVec, intVec]
        ring
      rw [e, A.m_contact]
    have h1 : ∀ k : Fin 2 → ℤ, Complex.exp (2 * π * Complex.I *
        (inner ℝ halfVec (dvec squareBilayer.basis k) : ℝ)) *
        (A.M.g (‖dvec squareBilayer.basis k‖ ^ 2) : ℂ) =
        ((A.M.g ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * (-1 : ℝ) ^ (k 0 + k 1) : ℝ) : ℂ) := by
      intro k
      have e : Complex.exp (2 * π * Complex.I *
          (inner ℝ halfVec (dvec squareBilayer.basis k) : ℝ)) = (-1 : ℂ) ^ (k 0 + k 1) := by
        rw [AuxB.dvec_square, AuxB.inner_half, ← AuxB.exp_pi_int]
        congr 1
        push_cast
        ring
      rw [e, hdvec]
      push_cast
      ring
    rw [tsum_congr h0, tsum_zero, hcov, inv_one, Complex.ofReal_one, one_mul, tsum_congr h1,
      ← Complex.ofReal_tsum, Complex.ofReal_zero] at h
    exact_mod_cast h.symm
  -- the sum of the contact values
  set h : (Fin 2 → ℤ) → ℝ := fun k =>
    wz k - A.φ.f ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) / 2
    + (α * (wz k * (-1 : ℝ) ^ (k 0 + k 1))
      - A.M.g ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * (-1 : ℝ) ^ (k 0 + k 1) / 2) with hh
  have sM : Summable (fun k : Fin 2 → ℤ =>
      A.M.g ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) * (-1 : ℝ) ^ (k 0 + k 1)) := by
    refine Summable.of_norm (sg.norm.congr (fun k => ?_))
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hsum : ∑' k, h k = eSqA α / 2 := by
    have s1 := summable_wz.sub (sf.div_const 2)
    have s2 := (summable_wz_sign.mul_left α).sub (sM.div_const 2)
    rw [hh, s1.tsum_add s2, summable_wz.tsum_sub (sf.div_const 2),
      (summable_wz_sign.mul_left α).tsum_sub (sM.div_const 2), tsum_div_const, tsum_div_const,
      tsum_mul_left, hphi, hM, eSqA_eq]
    ring
  have hzero : ∀ k : Fin 2 → ℤ, k ≠ 0 → h k = 0 := by
    intro k hk
    have hk' : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hk
      funext l; fin_cases l
      exacts [h0.1, h0.2]
    have hw : wz k = Real.exp (-(π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))) := by
      unfold wz; rw [neg_mul]
    rcases Int.even_or_odd (k 0 + k 1) with he | ho
    · have h1 := A.lm_contact _ _ hk' he
      unfold lmA at h1
      simp only [hh, he.neg_one_zpow, mul_one]
      rw [hw]; linear_combination h1
    · have h1 := A.lp_contact _ _ ho
      unfold lpA at h1
      simp only [hh, ho.neg_one_zpow, mul_neg, mul_one]
      rw [hw]; linear_combination h1
  have h0 : ∑' k, h k = h 0 := tsum_eq_single 0 (fun k hk => hzero k hk)
  rw [← hsum, h0]
  unfold lmA
  simp [hh, wz]
  ring

namespace Torus

variable {T : Torus}

/-- `w_k = e^{-π|a_k|²}`. -/
noncomputable def sk (T : Torus) (k : Fin 2 → ℤ) : ℝ := ‖T.ak k‖ ^ 2

noncomputable def A {p : T.Phase} (u : Sp p) (k : Fin 2 → ℤ) : ℂ := (rep p).amp u k

lemma A_def {p : T.Phase} (u : Sp p) (k : Fin 2 → ℤ) : A u k = ⟪u, (rep p).U k u⟫_ℂ := rfl

noncomputable def ms {p : T.Phase} (u : Sp p) : ℝ := mass T.ω u.fn

lemma norm_sq_eq_mass {p : T.Phase} (u : Sp p) : ‖u‖ ^ 2 = ms u := by
  have h : ⟪u, u⟫_ℂ = ((ms u : ℝ) : ℂ) := by
    rw [Sp.inner_def, ms, mass, ← avg_ofReal]
    congr 1; funext z
    rw [mul_comm, Complex.mul_conj']; push_cast; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2]
  simp [← Complex.ofReal_pow]

lemma ms_nonneg {p : T.Phase} (u : Sp p) : 0 ≤ ms u := by
  rw [← norm_sq_eq_mass]; positivity

lemma A_zero {p : T.Phase} (u : Sp p) : A u 0 = (ms u : ℂ) := by
  rw [A_def, (rep p).U_zero, inner_self_eq_norm_sq_to_K, ← norm_sq_eq_mass]
  push_cast; rfl

lemma norm_A_le {p : T.Phase} (u : Sp p) (k : Fin 2 → ℤ) : ‖A u k‖ ≤ ms u := by
  rw [← norm_sq_eq_mass, sq]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [(rep p).norm_U]

/-- Density on the unit square. -/
noncomputable def Gd {p : T.Phase} (u : Sp p) (s t : ℝ) : ℂ :=
  ((‖u.fn ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)‖ ^ 2 : ℝ) : ℂ)

lemma continuous_fn {p : T.Phase} (u : Sp p) : Continuous u.fn := V_continuous (u : T.V p.χ)

lemma continuous_Gd {p : T.Phase} (u : Sp p) : Continuous (Function.uncurry (Gd u)) := by
  have h : Continuous (fun q : ℝ × ℝ => (q.1 : ℂ) * T.ω 0 + (q.2 : ℂ) * T.ω 1) := by fun_prop
  exact Complex.continuous_ofReal.comp (((continuous_fn u).comp h).norm.pow 2)

lemma norm_fn_periodic {p : T.Phase} (u : Sp p) (k : Fin 2 → ℤ) (z : ℂ) :
    ‖u.fn (z - T.lat k)‖ = ‖u.fn z‖ := V_norm_periodic p.norm (u : T.V p.χ) k z

lemma Gd_periodic {p : T.Phase} (u : Sp p) :
    (∀ t, Function.Periodic (fun s => Gd u s t) 1) ∧ (∀ s, Function.Periodic (Gd u s) 1) := by
  have h : ∀ (k : Fin 2 → ℤ) (z w : ℂ), w = z - T.lat k → ‖u.fn z‖ = ‖u.fn w‖ := by
    intro k z w hw
    rw [hw, norm_fn_periodic]
  constructor
  · intro t s
    simp only [Gd]
    rw [h ![1, 0] (((s + 1 : ℝ) : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)
      ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) (by simp [lat, clat]; ring)]
  · intro s t
    simp only [Gd]
    rw [h ![0, 1] ((s : ℂ) * T.ω 0 + ((t + 1 : ℝ) : ℂ) * T.ω 1)
      ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) (by simp [lat, clat]; ring)]

/-- The index of the Fourier coefficient at `n`. -/
def kn (n : ℤ × ℤ) : Fin 2 → ℤ := ![-n.2, n.1]

def knEquiv : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun := kn
  invFun k := (k 1, -k 0)
  left_inv n := by simp [kn]
  right_inv k := by funext i; fin_cases i <;> simp [kn]

lemma coef2_Gd {p : T.Phase} (u : Sp p) (n : ℤ × ℤ) :
    coef2 (Gd u) n = (Real.exp (-(π * sk T (kn n)) / 2) : ℂ) * A u (kn n) := by
  have h := toeplitz u (kn n)
  rw [sk, A_def, ← h]
  unfold coef2 avg
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [Gd]
  rw [crs_ak_point]
  congr 1
  · rw [mul_comm (conj _), Complex.mul_conj']; push_cast; rfl
  · congr 1
    simp only [kn, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring

lemma summable_half (T : Torus) :
    Summable (fun k : Fin 2 → ℤ => Real.exp (-(π * sk T k) / 2)) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨C, hC⟩ := exp_le_quad hπ
  have h := summable_radial_ak (T := T) (f := fun s => Real.exp (-(π / 2) * s))
    ⟨C, fun s hs => by rw [abs_of_pos (Real.exp_pos _)]; exact hC s hs⟩
  refine h.congr (fun k => ?_)
  unfold sk; congr 1; ring

lemma norm_coef2_Gd {p : T.Phase} (u : Sp p) (n : ℤ × ℤ) :
    ‖coef2 (Gd u) n‖ ≤ Real.exp (-(π * sk T (kn n)) / 2) * ms u := by
  rw [coef2_Gd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_A_le u _) (Real.exp_pos _).le

lemma summable_coef2 {p : T.Phase} (u : Sp p) : Summable (coef2 (Gd u)) := by
  refine Summable.of_norm_bounded
    (((summable_half T).comp_injective knEquiv.injective).mul_right (ms u))
    (fun n => norm_coef2_Gd u n)

lemma Gd_fourier {p : T.Phase} (u : Sp p) (s t : ℝ) :
    HasSum (fun n : ℤ × ℤ => coef2 (Gd u) n *
      Complex.exp (2 * π * Complex.I * (n.1 * s + n.2 * t))) (Gd u s t) :=
  fourier_series_2d (continuous_Gd u) (Gd_periodic u).1 (Gd_periodic u).2 (summable_coef2 u) s t

/-- The product measure on the unit square. -/
noncomputable def mu01 : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))

instance : IsFiniteMeasure mu01 := by unfold mu01; infer_instance

lemma integrable_mu01 {F : ℝ × ℝ → ℂ} (hF : Continuous F) : Integrable F mu01 := by
  unfold mu01
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma iter_eq_mu {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F s t = ∫ q, F q.1 q.2 ∂mu01 := by
  have h : Integrable (fun q : ℝ × ℝ => F q.1 q.2) mu01 := integrable_mu01 hF
  unfold mu01 at *
  rw [integral_prod _ h]
  simp only [intervalIntegral.integral_of_le zero_le_one]

/-- **Parseval**: `⨍ρ₁ρ₂ = ∑ e^{-π|a_k|²} A₁(k) conj A₂(k)`. -/
lemma parseval {p₁ p₂ : T.Phase} (u₁ : Sp p₁) (u₂ : Sp p₂) :
    HasSum (fun k : Fin 2 → ℤ => (Real.exp (-(π * sk T k)) : ℂ) * (A u₁ k * conj (A u₂ k)))
      (cellAvg T.ω (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) : ℂ) := by
  have c1 := continuous_Gd u₁
  have c2 := continuous_Gd u₂
  set e : ℤ × ℤ → ℝ × ℝ → ℂ := fun n q =>
    Complex.exp (2 * π * Complex.I * (n.1 * q.1 + n.2 * q.2)) with he
  have hec : ∀ n, Continuous (e n) := fun n => by simp only [he]; fun_prop
  have hen : ∀ n q, ‖e n q‖ = 1 := by
    intro n q
    have h := norm_cexp_two_pi (n.1 * q.1 + n.2 * q.2)
    push_cast at h
    exact h
  set F : ℤ × ℤ → ℝ × ℝ → ℂ := fun n q => coef2 (Gd u₁) n * e n q * Gd u₂ q.1 q.2 with hF
  have hc2' : Continuous (fun q : ℝ × ℝ => Gd u₂ q.1 q.2) := c2
  have hFi : ∀ n, Integrable (F n) mu01 := fun n =>
    integrable_mu01 ((continuous_const.mul (hec n)).mul hc2')
  have hsum : Summable (fun n => ∫ q, ‖F n q‖ ∂mu01) := by
    have h : ∀ n, ∫ q, ‖F n q‖ ∂mu01 = ‖coef2 (Gd u₁) n‖ * ∫ q, ‖Gd u₂ q.1 q.2‖ ∂mu01 := by
      intro n
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hF, norm_mul, hen, mul_one]
    simp_rw [h]
    exact (summable_coef2 u₁).norm.mul_right _
  have h1 := hasSum_integral_of_summable_integral_norm hFi hsum
  have h2 : ∫ q, ∑' n, F n q ∂mu01 =
      (cellAvg T.ω (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) : ℂ) := by
    have h3 : ∀ q : ℝ × ℝ, ∑' n, F n q = Gd u₁ q.1 q.2 * Gd u₂ q.1 q.2 := by
      intro q
      exact ((Gd_fourier u₁ q.1 q.2).mul_right _).tsum_eq
    rw [integral_congr_ae (Eventually.of_forall h3),
      ← iter_eq_mu (F := fun s t => Gd u₁ s t * Gd u₂ s t) (c1.mul c2), ← avg_ofReal]
    unfold avg
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Gd]
    push_cast; rfl
  have h4 : ∀ n : ℤ × ℤ, ∫ q, F n q ∂mu01 =
      (Real.exp (-(π * sk T (kn n))) : ℂ) * (A u₁ (kn n) * conj (A u₂ (kn n))) := by
    intro n
    have h5 : ∫ q, F n q ∂mu01 = coef2 (Gd u₁) n * conj (coef2 (Gd u₂) n) := by
      have h6 : conj (coef2 (Gd u₂) n) = ∫ q, e n q * Gd u₂ q.1 q.2 ∂mu01 := by
        unfold coef2
        rw [iter_eq_mu (F := fun s t => Gd u₂ s t *
          Complex.exp (-(2 * π * Complex.I * (n.1 * s + n.2 * t))))
          (c2.mul (by fun_prop)), ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [he, map_mul, ← Complex.exp_conj, map_neg, map_add, Complex.conj_ofReal,
          Complex.conj_I, map_intCast, map_ofNat, Gd]
        rw [mul_comm]
        congr 2
        ring
      rw [h6, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hF]; ring
    rw [h5, coef2_Gd, coef2_Gd, map_mul, Complex.conj_ofReal]
    have e2 : (Real.exp (-(π * sk T (kn n))) : ℂ) =
        (Real.exp (-(π * sk T (kn n)) / 2) : ℂ) * (Real.exp (-(π * sk T (kn n)) / 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [e2]; ring
  rw [h2] at h1
  rw [← knEquiv.hasSum_iff]
  exact h1.congr_fun (fun n => (h4 n).symm)

/-! ### The Poisson identity (P) -/

section P

variable {p₁ p₂ : T.Phase} (κ : ℂ)
  (hκ : ∀ m, p₂.χ m = p₁.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)))

include hκ in
lemma mem_W (u : Sp p₁) (l : Fin 2 → ℤ) : magTrans (κ + T.ak l) u.fn ∈ T.V p₂.χ := by
  refine ⟨isLLL_magTrans _ (u : T.V p₁.χ).2.1, fun m => ?_⟩
  funext z
  set b := κ + T.ak l with hb
  have h1 := magTrans_magTrans (T.lat m) b u.fn z
  have h2 := magTrans_magTrans b (T.lat m) u.fn z
  have h3 : magTrans (T.lat m) u.fn = p₁.χ m • u.fn := (u : T.V p₁.χ).2.2 m
  rw [h3, magTrans_smul, Pi.smul_apply, smul_eq_mul, add_comm b,
    crs_antisymm (T.lat m) b] at h2
  have h4 : magTrans (T.lat m + b) u.fn z =
      (Complex.exp (π * Complex.I * ((-crs (T.lat m) b : ℝ) : ℂ)))⁻¹ *
        (p₁.χ m * magTrans b u.fn z) := by
    rw [h2, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  rw [h1, h4, Pi.smul_apply, smul_eq_mul, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add, hκ,
    ← mul_assoc, mul_comm _ (p₁.χ m)]
  congr 2
  have h5 : crs (T.lat m) b = crs (T.lat m) κ + det2 m l := by
    rw [hb, crs_add_right, T.crs_lat_ak]
  have h6 : (π : ℂ) * Complex.I * (crs (T.lat m) b : ℂ) +
      -(π * Complex.I * ((-crs (T.lat m) b : ℝ) : ℂ)) =
      2 * π * Complex.I * (crs (T.lat m) κ : ℂ) + (det2 m l : ℂ) * (2 * π * Complex.I) := by
    rw [h5]; push_cast; ring
  rw [h6, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `W_l u = T_{κ + a_l} u`. -/
noncomputable def W (l : Fin 2 → ℤ) (u : Sp p₁) : Sp p₂ := Sp.mk _ (mem_W κ hκ u l)

/-- `A₁₂(l) = ⟨u₂, T_{κ+a_l} u₁⟩`. -/
noncomputable def A12 (u₁ : Sp p₁) (u₂ : Sp p₂) (l : Fin 2 → ℤ) : ℂ := ⟪u₂, W κ hκ l u₁⟫_ℂ

lemma inner_W (l : Fin 2 → ℤ) (x y : Sp p₁) : ⟪W κ hκ l x, W κ hκ l y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_translate x y (κ + T.ak l)

lemma U_W (l k : Fin 2 → ℤ) (x : Sp p₁) : (rep p₂).U k (W κ hκ l x) =
    Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) •
      W κ hκ l ((rep p₁).U k x) := by
  apply Subtype.ext
  show magTrans (T.ak k) (magTrans (κ + T.ak l) x.fn) =
    Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) •
      magTrans (κ + T.ak l) (magTrans (T.ak k) x.fn)
  funext z
  rw [Pi.smul_apply, smul_eq_mul, magTrans_magTrans, magTrans_magTrans, add_comm (κ + T.ak l),
    crs_antisymm (T.ak k), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `Pk = A₁(k) conj A₂(k)`. -/
noncomputable def PA (u₁ : Sp p₁) (u₂ : Sp p₂) (k : Fin 2 → ℤ) : ℂ := A u₁ k * conj (A u₂ k)

lemma norm_PA_le (u₁ : Sp p₁) (u₂ : Sp p₂) (k : Fin 2 → ℤ) : ‖PA u₁ u₂ k‖ ≤ ms u₁ * ms u₂ := by
  unfold PA
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (norm_A_le _ _) (norm_A_le _ _) (norm_nonneg _) (ms_nonneg _)

lemma A_shift {p : T.Phase} (u : Sp p) (k m : Fin 2 → ℤ) :
    A u (k + (T.N : ℤ) • m) = p.χ m * (ph T.N (det2 ((T.N : ℤ) • m) k))⁻¹ * A u k := by
  have h1 := (rep p).U_mul ((T.N : ℤ) • m) k u
  have h2 : (rep p).U ((T.N : ℤ) • m) ((rep p).U k u) = p.χ m • (rep p).U k u := by
    apply Subtype.ext
    show magTrans (T.ak ((T.N : ℤ) • m)) (Sp.fn ((rep p).U k u)) = p.χ m • Sp.fn ((rep p).U k u)
    rw [ak_smul_N]
    exact ((rep p).U k u : T.V p.χ).2.2 m
  rw [h2, add_comm] at h1
  have h3 : p.χ m * A u k = ph T.N (det2 ((T.N : ℤ) • m) k) * A u (k + (T.N : ℤ) • m) := by
    have h := congrArg (fun v => ⟪u, v⟫_ℂ) h1
    exact ((inner_smul_right u ((rep p).U k u) (p.χ m)).symm.trans h).trans
      (inner_smul_right u _ _)
  have h4 := ph_ne_zero T.N (det2 ((T.N : ℤ) • m) k)
  field_simp
  rw [mul_comm] at h3
  linear_combination -h3

include hκ in
lemma PA_shift (u₁ : Sp p₁) (u₂ : Sp p₂) (k m : Fin 2 → ℤ) :
    PA u₁ u₂ (k + (T.N : ℤ) • m) =
      Complex.exp (-(2 * π * Complex.I * (crs (T.lat m) κ : ℂ))) * PA u₁ u₂ k := by
  unfold PA
  rw [A_shift, A_shift]
  set q := ph T.N (det2 ((T.N : ℤ) • m) k) with hq
  have hq1 : q⁻¹ * conj q⁻¹ = 1 := by
    have h : ‖q⁻¹‖ = 1 := by rw [norm_inv, hq, norm_ph, inv_one]
    rw [Complex.mul_conj', h]; simp
  have hχ : p₁.χ m * conj (p₁.χ m) = 1 := by
    rw [Complex.mul_conj', p₁.norm]; simp
  have he : conj (Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ))) =
      Complex.exp (-(2 * π * Complex.I * (crs (T.lat m) κ : ℂ))) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring_nf
  simp only [map_mul, hκ m, he]
  linear_combination (Complex.exp (-(2 * π * Complex.I * (crs (T.lat m) κ : ℂ))) *
    (A u₁ k * conj (A u₂ k)) * (q⁻¹ * conj q⁻¹)) * hχ
    + (Complex.exp (-(2 * π * Complex.I * (crs (T.lat m) κ : ℂ))) * (A u₁ k * conj (A u₂ k))) * hq1

/-- The reindexing `ℤ² = (ℤ/N)² + N ℤ²`. -/
def boxEquiv (N : ℕ) (hN : 0 < N) : (Fin 2 → Fin N) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun q := boxZ q.1 - (N : ℤ) • q.2
  invFun n := (fun i => ⟨(n i % N).toNat, by
      have h1 := Int.emod_nonneg (n i) (by exact_mod_cast hN.ne' : (N : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (n i) (by exact_mod_cast hN : (0 : ℤ) < N)
      omega⟩, fun i => -(n i / N))
  left_inv q := by
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have key : ∀ i, (boxZ q.1 - (N : ℤ) • q.2) i % N = ((q.1 i).val : ℤ) ∧
        (boxZ q.1 - (N : ℤ) • q.2) i / N = -q.2 i := by
      intro i
      have h1 := (q.1 i).isLt
      have e : (boxZ q.1 - (N : ℤ) • q.2) i = ((q.1 i).val : ℤ) + (-q.2 i) * N := by
        simp [boxZ]; ring
      rw [e, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN0,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast h1), zero_add]
      exact ⟨rfl, rfl⟩
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
    · show ((boxZ q.1 - (N : ℤ) • q.2) i % N).toNat = (q.1 i).val
      rw [(key i).1, Int.toNat_natCast]
    · show -((boxZ q.1 - (N : ℤ) • q.2) i / N) = q.2 i
      rw [(key i).2, neg_neg]
  right_inv n := by
    funext i
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 := Int.emod_nonneg (n i) hN0
    simp only [boxZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.toNat_of_nonneg h1, mul_neg, sub_neg_eq_add]
    exact Int.emod_add_mul_ediv (n i) N

/-- The Poisson summation used for (P). -/
lemma poisson_shift (R : RadialPair) (k : Fin 2 → ℤ) :
    ∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) =
      (T.N : ℂ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
          (R.f (‖T.ak (k - (T.N : ℤ) • m)‖ ^ 2) : ℂ) := by
  set v : Plane := toPlane (Complex.I * T.ak k) with hv
  set F : Plane → ℂ := fun y =>
    Complex.exp (2 * π * Complex.I * (inner ℝ v y : ℝ)) * (R.g (‖y‖ ^ 2) : ℂ) with hF
  have hFn : ∀ y, ‖F y‖ = |R.g (‖y‖ ^ 2)| := by
    intro y
    have h := norm_cexp_two_pi (inner ℝ v y)
    simp only [hF]
    rw [norm_mul, h, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hFc : Continuous F := by
    refine Continuous.mul ?_ R.swap.continuous_plane_f
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hFd : QuadDecay F := by
    obtain ⟨C, hC⟩ := R.decay_g
    exact ⟨C, fun y => (hFn y).le.trans (hC _ (sq_nonneg _))⟩
  have hFF : ∀ ξ : Plane, 𝓕 F ξ = (R.f (‖ξ - v‖ ^ 2) : ℂ) := by
    intro ξ
    have h := R.swap.fourier (ξ - v)
    change 𝓕 (fun x : Plane => (R.g (‖x‖ ^ 2) : ℂ)) (ξ - v) = (R.f (‖ξ - v‖ ^ 2) : ℂ) at h
    rw [← h, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm v y]
    push_cast; ring
  have hFFd : QuadDecay (𝓕 F) := by
    obtain ⟨C, hC⟩ := R.decay_f
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0 le_rfl)
      simpa using this
    refine ⟨C * (2 * (1 + ‖v‖ ^ 2)) ^ 2, fun ξ => ?_⟩
    rw [hFF, Complex.norm_real, Real.norm_eq_abs]
    refine (hC _ (sq_nonneg _)).trans ?_
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) * (1 + ‖ξ - v‖ ^ 2) := by
      have h2 : ‖ξ‖ ≤ ‖ξ - v‖ + ‖v‖ := by
        have := norm_add_le (ξ - v) v
        rwa [sub_add_cancel] at this
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖ξ - v‖ - ‖v‖), mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖ξ - v‖)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at h4
    calc C * (1 + ‖ξ‖ ^ 2) ^ 2 ≤ C * ((2 * (1 + ‖v‖ ^ 2)) ^ 2 * (1 + ‖ξ - v‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hC0
      _ = C * (2 * (1 + ‖v‖ ^ 2)) ^ 2 * (1 + ‖ξ - v‖ ^ 2) ^ 2 := by ring
  have h := (poisson_lattice T.B' F hFc hFd hFFd (toPlane κ)).2.2
  have e1 : ∀ l, F (toPlane κ + lvec T.B' l) = (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) *
      Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) := by
    intro l
    rw [lvec_B', ← map_add]
    simp only [hF]
    rw [hv, inner_toPlane, LinearIsometryEquiv.norm_map, mul_comm]
  rw [tsum_congr e1, covol_B', inv_inv] at h
  rw [h, Complex.ofReal_natCast]
  congr 1
  set σ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun μ => ![μ 1, -μ 0]
      invFun := fun m => ![-m 1, m 0]
      left_inv := fun μ => by funext i; fin_cases i <;> simp
      right_inv := fun m => by funext i; fin_cases i <;> simp } with hσ
  rw [← σ.tsum_eq (fun m => Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
    (R.f (‖T.ak (k - (T.N : ℤ) • m)‖ ^ 2) : ℂ))]
  refine tsum_congr (fun μ => ?_)
  have hσμ : σ μ = ![μ 1, -μ 0] := rfl
  rw [hFF, dvec_B', hσμ]
  set m : Fin 2 → ℤ := ![μ 1, -μ 0] with hm
  have h1 : (inner ℝ (toPlane κ) (toPlane (Complex.I * T.lat m)) : ℝ) = crs (T.lat m) κ := by
    rw [real_inner_comm, inner_toPlane]
  have h2 : ‖toPlane (Complex.I * T.lat m) - v‖ = ‖T.ak (k - (T.N : ℤ) • m)‖ := by
    rw [hv, ← map_sub, LinearIsometryEquiv.norm_map, ← mul_sub, norm_mul, Complex.norm_I,
      one_mul, norm_sub_rev]
    congr 1
    have e : k - (T.N : ℤ) • m = k + (T.N : ℤ) • (-m) := by rw [smul_neg, sub_eq_add_neg]
    rw [e, ak_add, ak_smul_N, lat_neg, sub_eq_add_neg]
  rw [h1, h2]

include hκ in
/-- **(P)**. -/
theorem identity_P (R : RadialPair) (u₁ : Sp p₁) (u₂ : Sp p₂) :
    Summable (fun k : Fin 2 → ℤ => (R.f (sk T k) : ℂ) * PA u₁ u₂ k) ∧
    Summable (fun l : Fin 2 → ℤ =>
      R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) ∧
    ∑' k : Fin 2 → ℤ, (R.f (sk T k) : ℂ) * PA u₁ u₂ k =
      ((∑' l : Fin 2 → ℤ, R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) := by
  have hN0 : (T.N : ℂ) ≠ 0 := T.N_ne
  have sf : Summable (fun k : Fin 2 → ℤ => (R.f (sk T k) : ℂ) * PA u₁ u₂ k) := by
    have h := summable_radial_ak (T := T) R.decay_f
    refine Summable.of_norm_bounded (h.norm.mul_right (ms u₁ * ms u₂)) (fun k => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_PA_le _ _ _) (norm_nonneg _)
  have sg : Summable (fun l : Fin 2 → ℤ => R.g (‖κ + T.ak l‖ ^ 2)) := by
    refine (summable_lattice_decay T.B' (toPlane κ) R.decay_g).congr (fun l => ?_)
    rw [lvec_B', ← map_add, LinearIsometryEquiv.norm_map]
  -- (M)
  set c : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ := fun l k =>
    Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) with hc
  have hcn : ∀ l k, ‖c l k‖ = 1 := by
    intro l k
    have h := norm_cexp_two_pi (crs (T.ak k) (κ + T.ak l))
    exact h
  have M : ∀ l, (T.N : ℂ) * (A12 κ hκ u₁ u₂ l * conj (A12 κ hκ u₁ u₂ l)) =
      ∑ j : Fin 2 → Fin T.N, c l (boxZ j) * PA u₁ u₂ (boxZ j) := by
    intro l
    have h := HeisRep.mixed (N := T.N) (F := Sp p₂) T.N_pos (finrank_V_le (T := T) p₂.norm).2
      (rep p₁) (rep p₂) (W κ hκ l) (c l) (inner_W κ hκ l) (fun k x => U_W κ hκ l k x) u₁ u₂
    rw [show A12 κ hκ u₁ u₂ l = ⟪u₂, W κ hκ l u₁⟫_ℂ from rfl, h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold PA
    rw [← A_def, ← A_def, mul_assoc]
  have hsq : ∀ l, A12 κ hκ u₁ u₂ l * conj (A12 κ hκ u₁ u₂ l) =
      ((‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) := by
    intro l; rw [Complex.mul_conj']; push_cast; rfl
  have sA : Summable (fun l : Fin 2 → ℤ =>
      R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) := by
    have hb : ∀ l, ‖A12 κ hκ u₁ u₂ l‖ ≤ ‖u₂‖ * ‖u₁‖ := by
      intro l
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
        (norm_nonneg _))
      have h := inner_W κ hκ l u₁ u₁
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      have h2 : ‖W κ hκ l u₁‖ ^ 2 = ‖u₁‖ ^ 2 := by exact_mod_cast h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
    refine Summable.of_norm_bounded (sg.norm.mul_right ((‖u₂‖ * ‖u₁‖) ^ 2)) (fun l => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖A12 κ hκ u₁ u₂ l‖)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb l) 2) (norm_nonneg _)
  refine ⟨sf, sA, ?_⟩
  have sgc : ∀ j : Fin 2 → Fin T.N, Summable (fun l : Fin 2 → ℤ =>
      (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) := by
    intro j
    refine Summable.of_norm (sg.norm.congr (fun l => ?_))
    rw [norm_mul, hcn, mul_one, Complex.norm_real]
  -- the right hand side
  have R1 : ((∑' l : Fin 2 → ℤ, R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
      (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, PA u₁ u₂ (boxZ j) *
        ∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j) := by
    rw [Complex.ofReal_tsum]
    have e : ∀ l, ((R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
        (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, PA u₁ u₂ (boxZ j) *
          ((R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) := by
      intro l
      have h : ((‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
          (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, c l (boxZ j) * PA u₁ u₂ (boxZ j) := by
        rw [← M l, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, hsq]
      rw [Complex.ofReal_mul, h, mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [tsum_congr e, tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (sgc j).mul_left _)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => tsum_mul_left)
  -- apply Poisson
  set E := boxEquiv T.N T.N_pos with hE
  have sprod : Summable (fun q : (Fin 2 → Fin T.N) × (Fin 2 → ℤ) =>
      (R.f (sk T (E q)) : ℂ) * PA u₁ u₂ (E q)) := (E.summable_iff (f := fun n =>
    (R.f (sk T n) : ℂ) * PA u₁ u₂ n)).mpr sf
  have key : ∀ (j : Fin 2 → Fin T.N) (m : Fin 2 → ℤ),
      (R.f (sk T (E (j, m))) : ℂ) * PA u₁ u₂ (E (j, m)) =
      PA u₁ u₂ (boxZ j) * (Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
        (R.f (‖T.ak (boxZ j - (T.N : ℤ) • m)‖ ^ 2) : ℂ)) := by
    intro j m
    have e : E (j, m) = boxZ j + (T.N : ℤ) • (-m) := by
      show boxZ j - (T.N : ℤ) • m = _
      rw [smul_neg, sub_eq_add_neg]
    have e2 : E (j, m) = boxZ j - (T.N : ℤ) • m := rfl
    have h : PA u₁ u₂ (E (j, m)) =
        Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) * PA u₁ u₂ (boxZ j) := by
      rw [e, PA_shift κ hκ]
      congr 2
      have h1 : crs (T.lat (-m)) κ = -crs (T.lat m) κ := by
        rw [lat_neg]; simp [crs]
      rw [h1]; push_cast; ring
    rw [h, e2, sk]
    ring
  rw [R1, ← E.tsum_eq (fun n => (R.f (sk T n) : ℂ) * PA u₁ u₂ n),
    sprod.tsum_prod' (fun j => sprod.comp_injective (i := fun m => (j, m))
      (fun a b h => (Prod.mk.inj h).2)), tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [tsum_congr (key j), tsum_mul_left]
  have h := poisson_shift (T := T) κ R (boxZ j)
  rw [show (∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) =
    (T.N : ℂ) * ∑' m : Fin 2 → ℤ, Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
      (R.f (‖T.ak (boxZ j - (T.N : ℤ) • m)‖ ^ 2) : ℂ) from h]
  field_simp

end P

end Torus

end SQ
