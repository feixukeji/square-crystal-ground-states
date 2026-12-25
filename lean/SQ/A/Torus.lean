import SQ.A.LLL
import SQ.Radial

/-!
# Fourier analysis on the torus: the Heisenberg representation, the Toeplitz identity (I),
Parseval, and the Poisson identity (P)
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

namespace SQ

namespace Torus

variable (T : Torus)

/-- Boundary phases satisfying the cocycle identity. -/
structure Phase where
  χ : (Fin 2 → ℤ) → ℂ
  norm : ∀ k, ‖χ k‖ = 1
  cocycle : T.Cocycle χ

variable {T}

/-- `V χ` with its inner product. -/
def Sp (p : T.Phase) : Type := T.V p.χ

namespace Sp

variable {p : T.Phase}

noncomputable instance : NormedAddCommGroup (Sp p) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (T.V p.χ) _ _ _ (core p.norm)
noncomputable instance : InnerProductSpace ℂ (Sp p) :=
  InnerProductSpace.ofCore (core p.norm).toCore

/-- The underlying function. -/
def fn (u : Sp p) : ℂ → ℂ := (u : T.V p.χ).1

def mk (u : ℂ → ℂ) (h : u ∈ T.V p.χ) : Sp p := (⟨u, h⟩ : T.V p.χ)

lemma inner_def (u v : Sp p) : ⟪u, v⟫_ℂ = T.avg (fun z => conj (u.fn z) * v.fn z) := rfl

instance : FiniteDimensional ℂ (Sp p) := (finrank_V_le (T := T) p.norm).1

lemma finrank_le : Module.finrank ℂ (Sp p) ≤ T.N := (finrank_V_le (T := T) p.norm).2

end Sp

lemma inner_translate {p : T.Phase} (x y : Sp p) (b : ℂ) :
    T.avg (fun z => conj (magTrans b x.fn z) * magTrans b y.fn z) = ⟪x, y⟫_ℂ := by
  have e : (fun z => conj (magTrans b x.fn z) * magTrans b y.fn z) =
      fun z => (fun w => conj (x.fn w) * y.fn w) (z + (-b)) := by
    funext z
    simp only [← sub_eq_add_neg]
    rw [magTrans_apply, magTrans_apply, map_mul]
    set e := Complex.exp (π * Complex.I * (crs b z : ℂ)) with he
    have h : conj e * e = 1 := by
      have h1 : ‖e‖ = 1 := by
        rw [he, show (π : ℂ) * Complex.I * (crs b z : ℂ) = ((π * crs b z : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [mul_comm, Complex.mul_conj', h1]; simp
    linear_combination (conj (x.fn (z - b)) * y.fn (z - b)) * h
  rw [e, Sp.inner_def]
  exact avg_translate (F := fun w => conj (x.fn w) * y.fn w)
    (fun k z => V_periodic p.norm x y k z) (-b)

/-- The Heisenberg representation of level `N`. -/
noncomputable def rep (p : T.Phase) : HeisRep T.N (Sp p) where
  U k := shiftV p.norm k
  U_zero v := by
    apply Subtype.ext
    show magTrans (T.ak 0) (Sp.fn v) = Sp.fn v
    rw [ak_zero, magTrans_zero_left]
  U_mul k l v := by
    apply Subtype.ext
    show magTrans (T.ak k) (magTrans (T.ak l) (Sp.fn v)) =
      ph T.N (det2 k l) • magTrans (T.ak (k + l)) (Sp.fn v)
    funext z
    rw [magTrans_magTrans, Pi.smul_apply, smul_eq_mul, ak_add]
    congr 1
    unfold ph
    rw [crs_ak]
    congr 1
    push_cast
    ring
  inner_U k v w := by
    exact inner_translate v w (T.ak k)
  central m := by
    refine ⟨p.χ m, p.norm m, fun v => ?_⟩
    apply Subtype.ext
    show magTrans (T.ak ((T.N : ℤ) • m)) (Sp.fn v) = p.χ m • Sp.fn v
    rw [ak_smul_N]
    exact (v : T.V p.χ).2.2 m

lemma rep_fn (p : T.Phase) (k : Fin 2 → ℤ) (u : Sp p) :
    Sp.fn ((rep p).U k u) = magTrans (T.ak k) u.fn := rfl

/-! ### Phases of given functions -/

lemma ph_one_even (x : ℤ) : ph 1 (2 * x) = 1 :=
  (ph_two_mul_eq_one one_pos x).mpr (one_dvd _)

lemma exists_phase {u : ℂ → ℂ} (hu : IsLLL u) (hq : QuasiPeriodic T.ω u) :
    ∃ p : T.Phase, u ∈ T.V p.χ := by
  by_cases h0 : u = 0
  · refine ⟨⟨fun m => ph 1 (T.N * (m 0 * m 1)), fun m => norm_ph _ _, fun m m' => ?_⟩, ?_⟩
    · simp only
      rw [← ph_add, ← ph_add]
      have e : (T.N : ℤ) * det2 m m' + T.N * ((m + m') 0 * (m + m') 1) =
          (T.N * (m 0 * m 1) + T.N * (m' 0 * m' 1)) + 2 * (T.N * (m 0 * m' 1)) := by
        simp only [det2, Pi.add_apply]; ring
      rw [e, ph_add _ _ (2 * _), ph_one_even, mul_one]
    · rw [h0]; exact Submodule.zero_mem _
  choose χ hχ h using hq
  have hmem : ∀ k, magTrans (T.lat k) u = χ k • u := fun k => funext (h k)
  obtain ⟨z0, hz0⟩ := Function.ne_iff.mp h0
  refine ⟨⟨χ, hχ, fun m m' => ?_⟩, hu, hmem⟩
  have h1 := congrFun (congrArg (magTrans (T.lat m)) (hmem m')) z0
  rw [magTrans_magTrans, magTrans_smul, hmem, ← lat_add, hmem, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ hz0 h1
  rw [mul_comm (χ m), ← h2]
  congr 1
  unfold ph
  rw [crs_lat]
  congr 1
  push_cast
  ring

/-- Two phases differ by a character `m ↦ e^{2πi λ_m × κ}`. -/
lemma exists_kappa (p₁ p₂ : T.Phase) : ∃ κ : ℂ, ∀ m,
    p₂.χ m = p₁.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) := by
  have hne : ∀ (p : T.Phase) m, p.χ m ≠ 0 := by
    intro p m h
    have := p.norm m
    rw [h, norm_zero] at this
    exact zero_ne_one this
  set ρ : (Fin 2 → ℤ) → ℂ := fun m => p₂.χ m / p₁.χ m with hρ
  have hmul : ∀ m m', ρ (m + m') = ρ m * ρ m' := by
    intro m m'
    have h1 := p₁.cocycle m m'
    have h2 := p₂.cocycle m m'
    have h3 := ph_ne_zero 1 (T.N * det2 m m')
    have e : ∀ p : T.Phase, p.χ (m + m') = p.χ m * p.χ m' / ph 1 (T.N * det2 m m') := by
      intro p
      rw [eq_div_iff h3, mul_comm, p.cocycle m m']
    simp only [hρ, e]
    have := hne p₁ m
    have := hne p₁ m'
    field_simp
  have hρ0 : ρ 0 = 1 := by
    have h := hmul 0 0
    rw [add_zero] at h
    have h0 : ρ 0 ≠ 0 := div_ne_zero (hne _ _) (hne _ _)
    have h' : ρ 0 * 1 = ρ 0 * ρ 0 := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ h0 h').symm
  have hρn : ∀ m, ‖ρ m‖ = 1 := by
    intro m
    simp only [hρ, norm_div, p₁.norm, p₂.norm, div_one]
  have hρne : ∀ m, ρ m ≠ 0 := fun m => div_ne_zero (hne _ _) (hne _ _)
  have hz : ∀ (v : Fin 2 → ℤ) (n : ℤ), ρ (n • v) = ρ v ^ n := by
    intro v n
    induction n using Int.induction_on with
    | zero => rw [zero_smul, zpow_zero, hρ0]
    | succ k ih => rw [add_smul, one_smul, hmul, ih, zpow_add₀ (hρne v), zpow_one]
    | pred k ih =>
      have h := hmul ((-(k : ℤ) - 1) • v) v
      rw [show (-(k : ℤ) - 1) • v + v = (-(k : ℤ)) • v by rw [sub_smul, one_smul, sub_add_cancel],
        ih] at h
      rw [zpow_sub₀ (hρne v), zpow_one, eq_div_iff (hρne v), ← h]
  set θ0 := Complex.arg (ρ ![1, 0]) with hθ0
  set θ1 := Complex.arg (ρ ![0, 1]) with hθ1
  have hexp : ∀ v, Complex.exp (Complex.arg (ρ v) * Complex.I) = ρ v := by
    intro v
    have h := Complex.norm_mul_exp_arg_mul_I (ρ v)
    rwa [hρn, Complex.ofReal_one, one_mul] at h
  refine ⟨((-θ1 / (2 * π * T.N) : ℝ) : ℂ) * T.ω 0 + ((θ0 / (2 * π * T.N) : ℝ) : ℂ) * T.ω 1,
    fun m => ?_⟩
  have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  have h1 : ρ m = ρ ![1, 0] ^ m 0 * ρ ![0, 1] ^ m 1 := by
    conv_lhs => rw [hm]
    rw [hmul, hz, hz]
  have h2 : crs (T.lat m) (((-θ1 / (2 * π * T.N) : ℝ) : ℂ) * T.ω 0
      + ((θ0 / (2 * π * T.N) : ℝ) : ℂ) * T.ω 1) = (m 0 * θ0 + m 1 * θ1) / (2 * π) := by
    have e : T.lat m = ((m 0 : ℝ) : ℂ) * T.ω 0 + ((m 1 : ℝ) : ℂ) * T.ω 1 := by
      unfold lat clat; push_cast; ring
    have := T.N_neR
    have := Real.pi_ne_zero
    rw [e, crs_comb, T.area]
    field_simp
    ring
  have h3 : p₂.χ m = p₁.χ m * ρ m := by
    simp only [hρ]
    rw [mul_div_cancel₀ _ (hne p₁ m)]
  rw [h3, h1, h2, ← hexp ![1, 0], ← hexp ![0, 1], ← hθ0, ← hθ1, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 2
  have := Real.pi_ne_zero
  push_cast
  field_simp

/-! ### The Toeplitz identity -/

section Toeplitz

variable {p : T.Phase} (u : Sp p)

lemma swap01 {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F s t =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F s t := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Averages of derivatives of periodic functions vanish. -/
lemma avg_dir_eq_zero (I : ℂ → ℂ) (DI : ℂ → ℂ → ℂ) (hper : ∀ k z, I (z - T.lat k) = I z)
    (hd : ∀ (z v : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => I (z + (x : ℂ) * v)) (DI v (z + x * v)) x)
    (hc : ∀ v, Continuous (DI v)) :
    T.avg (DI (T.ω 0)) = 0 ∧ T.avg (DI (T.ω 1)) = 0 := by
  have hp0 : ∀ z, I (z + T.ω 0) = I z := by
    intro z
    have h := hper (-![1, 0]) z
    have e : T.lat (-![1, 0]) = -T.ω 0 := by rw [lat_neg]; simp [lat, clat]
    rwa [e, sub_neg_eq_add] at h
  have hp1 : ∀ z, I (z + T.ω 1) = I z := by
    intro z
    have h := hper (-![0, 1]) z
    have e : T.lat (-![0, 1]) = -T.ω 1 := by rw [lat_neg]; simp [lat, clat]
    rwa [e, sub_neg_eq_add] at h
  have line : ∀ (z v : ℂ), I (z + v) = I z →
      ∫ x in (0 : ℝ)..1, DI v (z + (x : ℂ) * v) = 0 := by
    intro z v h
    have h1 : Continuous fun x : ℝ => DI v (z + (x : ℂ) * v) := (hc v).comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd z v x)
      (h1.intervalIntegrable _ _)]
    simp [h]
  constructor
  · unfold avg
    have hF : Continuous (Function.uncurry (fun s t : ℝ =>
        DI (T.ω 0) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1))) := (hc _).comp (by fun_prop)
    rw [swap01 hF]
    have : ∀ t : ℝ, ∫ s in (0 : ℝ)..1, DI (T.ω 0) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) = 0 := by
      intro t
      have h := line ((t : ℂ) * T.ω 1) (T.ω 0) (hp0 _)
      simp only [add_comm ((t : ℂ) * T.ω 1)] at h
      exact h
    simp only [this, intervalIntegral.integral_zero]
  · unfold avg
    have : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, DI (T.ω 1) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) = 0 :=
      fun s => line ((s : ℂ) * T.ω 0) (T.ω 1) (hp1 _)
    simp only [this, intervalIntegral.integral_zero]

lemma hasDerivAt_conj {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun x => conj (g x)) (conj g') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

/-- **(I)**, the Toeplitz identity, on the diagonal. -/
theorem toeplitz (k : Fin 2 → ℤ) :
    T.avg (fun z => conj (u.fn z) * u.fn z *
      Complex.exp (2 * π * Complex.I * (crs (T.ak k) z : ℂ))) =
      (Real.exp (-(π * ‖T.ak k‖ ^ 2) / 2) : ℂ) * ⟪u, (rep p).U k u⟫_ℂ := by
  set a := T.ak k with ha
  set f := hf u.fn with hfdef
  have hfd : Differentiable ℂ f := (u : T.V p.χ).2.1
  have hfc : Continuous f := hfd.continuous
  have hf'c : Continuous (deriv f) := by
    have h : AnalyticOnNhd ℂ f univ := fun z _ => hfd.analyticAt z
    exact continuousOn_univ.mp h.deriv.continuousOn
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ → ℂ, E = fun (s : ℝ) (z : ℂ) => Complex.exp (-(π * z * conj z) + π * z * conj a
    - π * (1 - s) * conj z * a - π * s * a * conj a) := ⟨_, rfl⟩
  obtain ⟨Is, hIs⟩ : ∃ Is : ℝ → ℂ → ℂ, Is = fun (s : ℝ) (z : ℂ) => conj (f z) * f (z - s * a) * E s z := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℂ → ℂ, J = fun (s : ℝ) (z : ℂ) => conj (f z) * E s z *
    (deriv f (z - s * a) - π * (conj z - conj a) * f (z - s * a)) := ⟨_, rfl⟩
  obtain ⟨DI, hDI⟩ : ∃ DI : ℝ → ℂ → ℂ → ℂ, DI = fun (s : ℝ) (v z : ℂ) =>
    conj (deriv f z * v) * f (z - s * a) * E s z
    + conj (f z) * (deriv f (z - s * a) * v) * E s z
    + conj (f z) * f (z - s * a) * (E s z *
      (-(π * (v * conj z + z * conj v)) + π * v * conj a - π * (1 - s) * conj v * a)) := ⟨_, rfl⟩
  have hEc : ∀ s, Continuous (E s) := by
    intro s; simp only [hE]; fun_prop
  have hcomp : ∀ s : ℝ, Continuous (fun z : ℂ => f (z - s * a)) := fun s =>
    hfc.comp (by fun_prop)
  have hcomp' : ∀ s : ℝ, Continuous (fun z : ℂ => deriv f (z - s * a)) := fun s =>
    hf'c.comp (by fun_prop)
  have hDIc : ∀ s v, Continuous (DI s v) := by
    intro s v
    simp only [hDI]
    have h1 := hEc s
    have h2 := hcomp s
    have h3 := hcomp' s
    fun_prop
  have hJc : ∀ s, Continuous (J s) := by
    intro s
    simp only [hJ]
    have h1 := hEc s
    have h2 := hcomp s
    have h3 := hcomp' s
    fun_prop
  have hIc : ∀ s, Continuous (Is s) := by
    intro s
    simp only [hIs]
    have h1 := hEc s
    have h2 := hcomp s
    fun_prop
  -- periodicity
  have hper : ∀ (s : ℝ) m z, Is s (z - T.lat m) = Is s z := by
    intro s m z
    set l := T.lat m with hl
    have shift : ∀ w : ℂ, f (w - l) = p.χ m * f w *
        Complex.exp (-(π * conj l * w) + π * (l * conj l) / 2) := by
      intro w
      have h := hf_magTrans l u.fn w
      have e2 : magTrans l u.fn = p.χ m • u.fn := (u : T.V p.χ).2.2 m
      rw [e2] at h
      have e : hf (p.χ m • Sp.fn u) w = p.χ m * f w := by
        simp only [hfdef, hf, Pi.smul_apply, smul_eq_mul, mul_assoc]
      change hf (p.χ m • Sp.fn u) w = _ at h
      rw [e] at h
      rw [h, mul_assoc, ← Complex.exp_add]
      have : π * conj l * w - π * (‖l‖ : ℂ) ^ 2 / 2 +
          (-(π * conj l * w) + π * (l * conj l) / 2) = 0 := by
        rw [Complex.mul_conj']; ring
      rw [this, Complex.exp_zero, mul_one]
    have hχ : conj (p.χ m) * p.χ m = 1 := by
      rw [mul_comm, Complex.mul_conj', p.norm]; simp
    have hint : Complex.exp (π * (conj l * a - l * conj a)) = 1 := by
      have h1 : conj l * a - l * conj a = 2 * Complex.I * (crs l a : ℂ) := by
        have h := Complex.sub_conj (conj l * a)
        rw [map_mul, Complex.conj_conj] at h
        unfold crs
        rw [h]; push_cast; ring
      have h2 : crs l a = det2 m k := by rw [hl, ha]; exact T.crs_lat_ak m k
      rw [h1, h2, show (π : ℂ) * (2 * Complex.I * ((det2 m k : ℝ) : ℂ)) =
        (det2 m k : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp only [hIs]
    rw [show z - l - (s : ℂ) * a = (z - s * a) - l by ring, shift z, shift (z - s * a)]
    simp only [map_mul]
    rw [← Complex.exp_conj]
    have key : Complex.exp (conj (-(π * conj l * z) + π * (l * conj l) / 2)) *
        Complex.exp (-(π * conj l * (z - s * a)) + π * (l * conj l) / 2) * E s (z - l) = E s z := by
      simp only [hE]
      rw [← Complex.exp_add, ← Complex.exp_add]
      have e : conj (-(π * conj l * z) + π * (l * conj l) / 2) +
          (-(π * conj l * (z - s * a)) + π * (l * conj l) / 2) +
          (-(π * (z - l) * conj (z - l)) + π * (z - l) * conj a
            - π * (1 - s) * conj (z - l) * a - π * s * a * conj a) =
          (-(π * z * conj z) + π * z * conj a - π * (1 - s) * conj z * a - π * s * a * conj a)
            + π * (conj l * a - l * conj a) := by
        simp only [map_add, map_neg, map_mul, map_div₀, map_sub, Complex.conj_conj,
          Complex.conj_ofReal, map_ofNat]
        ring
      rw [e, Complex.exp_add, hint, mul_one]
    linear_combination (conj (f z) * f (z - s * a) *
      (Complex.exp (conj (-(π * conj l * z) + π * (l * conj l) / 2)) *
        Complex.exp (-(π * conj l * (z - s * a)) + π * (l * conj l) / 2) * E s (z - l))) * hχ
      + (conj (f z) * f (z - s * a)) * key
  -- directional derivatives
  have hdir : ∀ (s : ℝ) (z v : ℂ) (x : ℝ),
      HasDerivAt (fun x : ℝ => Is s (z + (x : ℂ) * v)) (DI s v (z + x * v)) x := by
    intro s z v x
    have hline : HasDerivAt (fun x : ℝ => z + (x : ℂ) * v) v x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const v).const_add z
    have h1 : HasDerivAt (fun x : ℝ => f (z + (x : ℂ) * v)) (deriv f (z + x * v) * v) x :=
      (hfd _).hasDerivAt.comp x hline
    have h2 : HasDerivAt (fun x : ℝ => f (z + (x : ℂ) * v - s * a))
        (deriv f (z + x * v - s * a) * v) x :=
      HasDerivAt.comp x (h := fun x : ℝ => z + (x : ℂ) * v - s * a)
        (hfd _).hasDerivAt (hline.sub_const _)
    have hc := hasDerivAt_conj hline
    have h3 : HasDerivAt (fun x : ℝ => E s (z + (x : ℂ) * v)) (E s (z + x * v) *
        (-(π * (v * conj (z + x * v) + (z + x * v) * conj v)) + π * v * conj a
          - π * (1 - s) * conj v * a)) x := by
      simp only [hE]
      have h4 := ((((hline.const_mul (π : ℂ)).mul hc).neg.add
        ((hline.const_mul (π : ℂ)).mul_const (conj a))).sub
        ((hc.const_mul (π * (1 - s) : ℂ)).mul_const a)).sub_const (π * s * a * conj a)
      refine h4.cexp.congr_deriv ?_
      congr 1
      ring
    simp only [hIs, hDI]
    refine (((hasDerivAt_conj h1).mul h2).mul h3).congr_deriv ?_
    have e : z + v * (x : ℂ) = z + (x : ℂ) * v := by ring
    simp only [Pi.mul_apply, e]
    ring
  have hJ0 : ∀ s : ℝ, T.avg (J s) = 0 := by
    intro s
    have h0 := avg_dir_eq_zero (T := T) (Is s) (DI s) (hper s) (hdir s) (hDIc s)
    have hlin : ∀ (α β : ℝ) z, DI s ((α : ℂ) * T.ω 0 + (β : ℂ) * T.ω 1) z =
        (α : ℂ) * DI s (T.ω 0) z + (β : ℂ) * DI s (T.ω 1) z := by
      intro α β z
      simp only [hDI, map_add, map_mul, Complex.conj_ofReal]
      ring
    have hany : ∀ v : ℂ, T.avg (DI s v) = 0 := by
      intro v
      obtain ⟨α, β, rfl⟩ := T.coords v
      have e : DI s ((α : ℂ) * T.ω 0 + (β : ℂ) * T.ω 1) =
          fun z => (α : ℂ) * DI s (T.ω 0) z + (β : ℂ) * DI s (T.ω 1) z := funext (hlin α β)
      have c0 := hDIc s (T.ω 0)
      have c1 := hDIc s (T.ω 1)
      have a0 : Continuous (fun z => (α : ℂ) * DI s (T.ω 0) z) := continuous_const.mul c0
      have a1 : Continuous (fun z => (β : ℂ) * DI s (T.ω 1) z) := continuous_const.mul c1
      rw [e, avg_add a0 a1, avg_const_mul, avg_const_mul, h0.1, h0.2, mul_zero, mul_zero,
        add_zero]
    have e : J s = fun z => (1 / 2 : ℂ) * DI s 1 z + (-(Complex.I / 2)) * DI s Complex.I z := by
      funext z
      simp only [hJ, hDI, map_mul, map_one, Complex.conj_I, mul_one, one_mul]
      linear_combination (norm := ring_nf)
        ((1 / 2 : ℂ) * (conj (f z) * E s z * deriv f (z - s * a)
          - conj (deriv f z) * f (z - s * a) * E s z
          + conj (f z) * f (z - s * a) * E s z *
            (-(π * conj z) + π * z + π * conj a + π * (1 - s) * a))) * Complex.I_mul_I
    have c1 := hDIc s 1
    have cI := hDIc s Complex.I
    have a1 : Continuous (fun z => (1 / 2 : ℂ) * DI s 1 z) := continuous_const.mul c1
    have aI : Continuous (fun z => (-(Complex.I / 2)) * DI s Complex.I z) :=
      continuous_const.mul cI
    rw [e, avg_add a1 aI, avg_const_mul, avg_const_mul, hany, hany, mul_zero, mul_zero, add_zero]
  -- `Φ(s) = ⨍ I_s` is constant
  have hds : ∀ (s : ℝ) (z : ℂ), HasDerivAt (fun s : ℝ => Is s z) (-a * J s z) s := by
    intro s z
    have hline : HasDerivAt (fun s : ℝ => z - (s : ℂ) * a) (-a) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const a).const_sub z
    have h2 : HasDerivAt (fun s : ℝ => f (z - (s : ℂ) * a)) (deriv f (z - s * a) * (-a)) s :=
      HasDerivAt.comp s (h := fun s : ℝ => z - (s : ℂ) * a) (hfd _).hasDerivAt hline
    have h3 : HasDerivAt (fun s : ℝ => E s z)
        (E s z * (π * conj z * a - π * a * conj a)) s := by
      simp only [hE]
      have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      have h4 := (((((hs.const_sub 1).const_mul (π : ℂ)).mul_const (conj z)).mul_const a).const_sub
        (-(π * z * conj z) + π * z * conj a)).sub
        (((hs.const_mul (π : ℂ)).mul_const a).mul_const (conj a))
      refine h4.cexp.congr_deriv ?_
      congr 1
      ring
    simp only [hIs, hJ]
    refine ((h2.const_mul (conj (f z))).mul h3).congr_deriv ?_
    ring
  have hIsc : Continuous (fun q : ℝ × ℂ => Is q.1 q.2) := by
    simp only [hIs, hE]
    have h1 : Continuous (fun q : ℝ × ℂ => f (q.2 - q.1 * a)) := hfc.comp (by fun_prop)
    fun_prop
  have hJjc : Continuous (fun q : ℝ × ℂ => J q.1 q.2) := by
    simp only [hJ, hE]
    have h1 : Continuous (fun q : ℝ × ℂ => f (q.2 - q.1 * a)) := hfc.comp (by fun_prop)
    have h2 : Continuous (fun q : ℝ × ℂ => deriv f (q.2 - q.1 * a)) := hf'c.comp (by fun_prop)
    fun_prop
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℂ, Φ = fun (s : ℝ) => T.avg (Is s) := ⟨_, rfl⟩
  have hΦd : ∀ s, HasDerivAt Φ 0 s := by
    intro s0
    set g : ℝ → ℝ → ℝ → ℂ := fun s x y => Is s ((x : ℂ) * T.ω 0 + (y : ℂ) * T.ω 1) with hg
    set g' : ℝ → ℝ → ℝ → ℂ := fun s x y =>
      -a * J s ((x : ℂ) * T.ω 0 + (y : ℂ) * T.ω 1) with hg'
    have hg'c : Continuous (fun q : ℝ × ℝ × ℝ => g' q.1 q.2.1 q.2.2) := by
      simp only [hg']
      have h : Continuous (fun q : ℝ × ℝ × ℝ =>
          (q.1, (q.2.1 : ℂ) * T.ω 0 + (q.2.2 : ℂ) * T.ω 1)) := by fun_prop
      refine continuous_const.mul ?_
      exact Continuous.comp (g := fun q : ℝ × ℂ => J q.1 q.2) hJjc h
    have hgc : ∀ s, Continuous (fun q : ℝ × ℝ => g s q.1 q.2) := by
      intro s
      simp only [hg]
      exact (hIc s).comp (by fun_prop)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s0 - 1) (b := s0 + 1)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_bound_of_continuousOn hg'c.continuousOn
    have mem01 : ∀ y ∈ Set.uIoc (0 : ℝ) 1, y ∈ Icc (0 : ℝ) 1 := by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      exact ⟨hy.1.le, hy.2⟩
    have hball : ∀ s ∈ Metric.ball s0 1, s ∈ Icc (s0 - 1) (s0 + 1) := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith, by linarith⟩
    have inner : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball s0 1,
        HasDerivAt (fun s => ∫ y in (0 : ℝ)..1, g s x y) (∫ y in (0 : ℝ)..1, g' s x y) s := by
      intro x hx s hs
      have c1 : ∀ s, Continuous (fun y => g s x y) := fun s =>
        (hgc s).comp (Continuous.prodMk_right x)
      have c2 : Continuous (fun y => g' s x y) :=
        hg'c.comp (Continuous.prodMk_right s |>.comp (Continuous.prodMk_right x))
      have hsn : Metric.ball s0 1 ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F := fun s y => g s x y) (F' := fun s y => g' s x y) (bound := fun _ => C) hsn
        (Eventually.of_forall fun s => (c1 s).aestronglyMeasurable)
        ((c1 s).intervalIntegrable _ _) c2.aestronglyMeasurable
        (Eventually.of_forall fun y hy s' hs' => hC (s', x, y) ⟨hball s' hs', hx, mem01 y hy⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun y _ s' _ => hds s' _)).2
    have hF : ∀ s, Continuous (fun x => ∫ y in (0 : ℝ)..1, g s x y) := fun s =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hgc s) 0 1
    have hF' : Continuous (fun x => ∫ y in (0 : ℝ)..1, g' s0 x y) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact hg'c.comp (Continuous.prodMk_right s0)
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x => ∫ y in (0 : ℝ)..1, g s x y) (F' := fun s x => ∫ y in (0 : ℝ)..1, g' s x y)
      (bound := fun _ => C) (x₀ := s0) (a := 0) (b := 1) (s := Metric.ball s0 1)
      (Metric.ball_mem_nhds s0 one_pos) (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
      ((hF s0).intervalIntegrable _ _) hF'.aestronglyMeasurable
      (Eventually.of_forall fun x hx s hs => by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (f := fun y => g' s x y) (C := C)
          (fun y hy => hC (s, x, y) ⟨hball s hs, mem01 x hx, mem01 y hy⟩)
        simpa using h)
      intervalIntegrable_const
      (Eventually.of_forall fun x hx s hs => inner x (mem01 x hx) s hs)).2
    have e : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g' s0 x y = 0 := by
      have h0 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g' s0 x y = T.avg (fun z => -a * J s0 z) := rfl
      rw [h0, avg_const_mul, hJ0, mul_zero]
    rw [e] at h
    have hΦe : Φ = fun x => ∫ t in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x t y := by
      rw [hΦ, hg]; rfl
    rw [hΦe]
    exact h
  have hconst : Φ 0 = Φ 1 :=
    is_const_of_deriv_eq_zero (fun s => (hΦd s).differentiableAt) (fun s => (hΦd s).deriv) 0 1
  -- the two ends
  have h0 : Φ 0 = T.avg (fun z => conj (u.fn z) * u.fn z *
      Complex.exp (2 * π * Complex.I * (crs a z : ℂ))) := by
    simp only [hΦ]
    congr 1
    funext z
    have h1 : u.fn z = f z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) := eq_hf u.fn z
    have h2 : conj a * z - conj z * a = 2 * Complex.I * (crs a z : ℂ) := by
      have h := Complex.sub_conj (conj a * z)
      rw [map_mul, Complex.conj_conj, mul_comm a] at h
      unfold crs
      rw [h]; push_cast; ring
    have h3 : (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ)
        * Complex.exp (2 * π * Complex.I * (crs a z : ℂ)) = E 0 z := by
      simp only [hE, Complex.ofReal_exp]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h4 : z * conj z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
      push_cast
      linear_combination (-(π : ℂ)) * h2 + (π : ℂ) * h4
    simp only [hIs, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [h1, map_mul, Complex.conj_ofReal, ← h3]
    ring
  have h1 : Φ 1 = (Real.exp (-(π * ‖a‖ ^ 2) / 2) : ℂ) * ⟪u, (rep p).U k u⟫_ℂ := by
    rw [Sp.inner_def, rep_fn, ← ha, ← avg_const_mul]
    simp only [hΦ]
    congr 1
    funext z
    have e1 : u.fn z = f z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) := eq_hf u.fn z
    have e2 : magTrans a u.fn z = f (z - a) *
        Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2) *
          (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) := by
      rw [eq_hf (magTrans a u.fn) z, hf_magTrans]
    have h3 : (Real.exp (-(π * ‖a‖ ^ 2) / 2) : ℂ) * ((Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ)
        * (Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2)
          * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ))) = E 1 z := by
      simp only [hE, Complex.ofReal_exp]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h4 : z * conj z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
      have h5 : a * conj a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
      push_cast
      linear_combination (π : ℂ) * h4 + (π : ℂ) * h5
    simp only [hIs, Complex.ofReal_one, one_mul]
    rw [e1, e2, map_mul, Complex.conj_ofReal, ← h3]
    ring
  rw [← h0, ← h1, hconst]

end Toeplitz

/-! ### Parseval -/

/-- Fourier series of a continuous 1-periodic function with summable coefficients. -/
lemma fourier_series_1d {h : ℝ → ℂ} (hc : Continuous h) (hp : Function.Periodic h 1)
    (a : ℤ → ℂ) (ha : ∀ n : ℤ, a n =
      ∫ x in (0 : ℝ)..1, h x * Complex.exp (-(2 * π * Complex.I * n * x)))
    (hs : Summable a) (x : ℝ) :
    HasSum (fun n : ℤ => a n * Complex.exp (2 * π * Complex.I * n * x)) (h x) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set f : AddCircle (1 : ℝ) → ℂ := hp.lift with hfdef
  have hfc : Continuous f := continuous_coinduced_dom.mpr hc
  set g : C(AddCircle (1 : ℝ), ℂ) := ⟨f, hfc⟩ with hg
  have hgx : ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = h x := by
    intro x; simp [hg, hfdef]
  have hcoef : ∀ n : ℤ, fourierCoeff g n = a n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add, ha]
    simp only [one_div, inv_one, one_smul]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    try simp only
    rw [hgx, fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast; ring
  have hs' : Summable (fourierCoeff g) := by rwa [funext hcoef]
  have hsum := has_pointwise_sum_fourier_series_of_summable hs' (x : AddCircle (1 : ℝ))
  rw [hgx] at hsum
  refine hsum.congr_fun (fun n => ?_)
  rw [hcoef, fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast; ring

/-- Fourier coefficient on the unit square. -/
noncomputable def coef2 (G : ℝ → ℝ → ℂ) (n : ℤ × ℤ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    G s t * Complex.exp (-(2 * π * Complex.I * (n.1 * s + n.2 * t)))

lemma norm_cexp_two_pi (x : ℝ) : ‖Complex.exp (2 * π * Complex.I * x)‖ = 1 := by
  rw [show 2 * π * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Fourier series on the unit square. -/
lemma fourier_series_2d {G : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry G))
    (hp1 : ∀ t, Function.Periodic (fun s => G s t) 1) (hp2 : ∀ s, Function.Periodic (G s) 1)
    (hs : Summable (coef2 G)) (s t : ℝ) :
    HasSum (fun n : ℤ × ℤ => coef2 G n * Complex.exp (2 * π * Complex.I * (n.1 * s + n.2 * t)))
      (G s t) := by
  set g : ℤ → ℝ → ℂ := fun n t => ∫ x in (0 : ℝ)..1,
    G x t * Complex.exp (-(2 * π * Complex.I * n * x)) with hg
  have hgc : ∀ n, Continuous (g n) := by
    intro n
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have h1 : Continuous (fun q : ℝ × ℝ => G q.2 q.1) := hc.comp continuous_swap
    exact h1.mul (by fun_prop)
  have hgp : ∀ n, Function.Periodic (g n) 1 := by
    intro n t
    simp only [hg]
    exact intervalIntegral.integral_congr (fun x _ => by simp only [hp2 x t])
  have hcoef : ∀ n m : ℤ, coef2 G (n, m) =
      ∫ y in (0 : ℝ)..1, g n y * Complex.exp (-(2 * π * Complex.I * m * y)) := by
    intro n m
    have hF : Continuous (Function.uncurry (fun x y : ℝ =>
        G x y * Complex.exp (-(2 * π * Complex.I * (n * x + m * y))))) :=
      hc.mul (by fun_prop)
    unfold coef2
    rw [swap01 hF]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    simp only [hg]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    try simp only
    rw [mul_assoc (G x y), ← Complex.exp_add]
    congr 2
    ring
  have hsn : ∀ n : ℤ, Summable (fun m : ℤ => coef2 G (n, m)) := fun n =>
    hs.comp_injective (i := fun m => (n, m)) (fun a b h => (Prod.mk.inj h).2)
  have hg1 : ∀ n : ℤ, ∀ y : ℝ,
      HasSum (fun m : ℤ => coef2 G (n, m) * Complex.exp (2 * π * Complex.I * m * y)) (g n y) :=
    fun n y => fourier_series_1d (hgc n) (hgp n) _ (hcoef n) (hsn n) y
  have hnorm : Summable (fun q : ℤ × ℤ => ‖coef2 G q‖) := hs.norm
  have hfib := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hnorm
  have hgs : Summable (fun n => g n t) := by
    refine Summable.of_norm_bounded hfib.2 (fun n => ?_)
    rw [← (hg1 n t).tsum_eq]
    have h1 : ∀ m : ℤ, ‖coef2 G (n, m) * Complex.exp (2 * π * Complex.I * m * t)‖ =
        ‖coef2 G (n, m)‖ := by
      intro m
      have h := norm_cexp_two_pi (m * t)
      push_cast at h
      rw [norm_mul, show 2 * π * Complex.I * m * t = 2 * π * Complex.I * (m * t) by ring, h,
        mul_one]
    refine (norm_tsum_le_tsum_norm ((hfib.1 n).congr (fun m => (h1 m).symm))).trans
      (le_of_eq (tsum_congr h1))
  have hGs : HasSum (fun n : ℤ => g n t * Complex.exp (2 * π * Complex.I * n * s)) (G s t) := by
    have hct : Continuous (fun x => G x t) := hc.comp (Continuous.prodMk_left t)
    exact fourier_series_1d hct (hp1 t) (fun n => g n t) (fun n => rfl) hgs s
  have hterm : ∀ q : ℤ × ℤ,
      ‖coef2 G q * Complex.exp (2 * π * Complex.I * (q.1 * s + q.2 * t))‖ = ‖coef2 G q‖ := by
    intro q
    have h := norm_cexp_two_pi (q.1 * s + q.2 * t)
    push_cast at h
    rw [norm_mul, h, mul_one]
  have hsum : Summable (fun q : ℤ × ℤ =>
      coef2 G q * Complex.exp (2 * π * Complex.I * (q.1 * s + q.2 * t))) :=
    Summable.of_norm (hnorm.congr (fun q => (hterm q).symm))
  have h1 : ∀ n : ℤ, HasSum (fun m : ℤ =>
      coef2 G (n, m) * Complex.exp (2 * π * Complex.I * (n * s + m * t)))
      (g n t * Complex.exp (2 * π * Complex.I * n * s)) := by
    intro n
    refine ((hg1 n t).mul_right _).congr_fun (fun m => ?_)
    rw [mul_assoc (coef2 G (n, m)), ← Complex.exp_add]
    congr 2; ring
  have h4 : (∑' q : ℤ × ℤ, coef2 G q * Complex.exp (2 * π * Complex.I * (q.1 * s + q.2 * t))) =
      G s t := (hsum.hasSum.prod_fiberwise h1).unique hGs
  exact h4 ▸ hsum.hasSum

/-! ### Lattice vectors in the plane -/

noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma toPlane_apply (z : ℂ) : toPlane z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]

lemma inner_toPlane (a z : ℂ) : (inner ℝ (toPlane (Complex.I * a)) (toPlane z) : ℝ) = crs a z := by
  rw [LinearIsometryEquiv.inner_map_map, Complex.inner]
  simp [crs, Complex.mul_re, Complex.mul_im]
  ring

variable (T) in
/-- The lattice `Λ / N` in the plane. -/
noncomputable def B' : Module.Basis (Fin 2) ℝ Plane :=
  (T.ω.map toPlane.toLinearEquiv).unitsSMul
    (fun _ => Units.mk0 ((T.N : ℝ)⁻¹) (inv_ne_zero T.N_neR))

lemma B'_apply (j : Fin 2) : T.B' j = toPlane (T.ω j / T.N) := by
  have h : T.ω j / T.N = ((T.N : ℝ)⁻¹) • T.ω j := by
    rw [Complex.real_smul]; push_cast; ring
  rw [h, map_smul]
  simp [B', Module.Basis.unitsSMul_apply, Units.smul_def]

lemma lvec_B' (k : Fin 2 → ℤ) : lvec T.B' k = toPlane (T.ak k) := by
  have e : T.ak k = (k 0 : ℝ) • (T.ω 0 / T.N) + (k 1 : ℝ) • (T.ω 1 / T.N) := by
    unfold ak lat clat
    rw [Complex.real_smul, Complex.real_smul]
    push_cast; ring
  rw [e, map_add, map_smul, map_smul, ← B'_apply, ← B'_apply]
  simp [lvec, Fin.sum_univ_two]

lemma norm_lvec_B' (k : Fin 2 → ℤ) : ‖lvec T.B' k‖ = ‖T.ak k‖ := by
  rw [lvec_B', LinearIsometryEquiv.norm_map]

lemma covol_B' : covol T.B' = (T.N : ℝ)⁻¹ := by
  rw [← cellArea_eq_covol]
  unfold cellArea
  rw [B'_apply, B'_apply, toPlane_apply, toPlane_apply]
  have h := T.area
  unfold crs at h
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
  have hN := T.N_neR
  have e : (T.ω 0 / T.N).re * (T.ω 1 / T.N).im - (T.ω 0 / T.N).im * (T.ω 1 / T.N).re =
      (T.N : ℝ)⁻¹ := by
    simp only [Complex.div_natCast_re, Complex.div_natCast_im]
    field_simp
    linear_combination h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e, abs_of_nonneg (by positivity)]

lemma dvec_B' (μ : Fin 2 → ℤ) :
    dvec T.B' μ = toPlane (Complex.I * T.lat ![μ 1, -μ 0]) := by
  have key : ∀ w : Plane, (∀ j, (inner ℝ w (T.B' j) : ℝ) = μ j) → w = dvec T.B' μ := by
    intro w hw
    have h2 : ∀ j, (inner ℝ (T.B' j) (dvec T.B' μ) : ℝ) = μ j := by
      intro j
      have h := inner_dvec T.B' μ (Pi.single j 1)
      rw [toLp_mulVec_bmat] at h
      fin_cases j <;> simpa [Fin.sum_univ_two] using h
    have h3 : (innerₛₗ ℝ).flip w = (innerₛₗ ℝ).flip (dvec T.B' μ) := by
      refine T.B'.ext (fun j => ?_)
      rw [LinearMap.flip_apply, LinearMap.flip_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply,
        real_inner_comm, hw j, h2 j]
    refine ext_inner_left ℝ (fun v => ?_)
    have h4 := congrArg (fun L : Plane →ₗ[ℝ] ℝ => L v) h3
    simpa only [LinearMap.flip_apply, innerₛₗ_apply_apply] using h4
  refine (key _ (fun j => ?_)).symm
  rw [B'_apply, inner_toPlane]
  have h := crs_div_nat (T.lat ![μ 1, -μ 0]) (T.ω j) 1 T.N
  simp only [Nat.cast_one, div_one, one_mul] at h
  have e : T.lat ![μ 1, -μ 0] = ((μ 1 : ℝ) : ℂ) * T.ω 0 + ((-μ 0 : ℝ) : ℂ) * T.ω 1 := by
    unfold lat clat; simp
  have hN := T.N_neR
  rw [h]
  fin_cases j
  · show crs (T.lat ![μ 1, -μ 0]) (T.ω 0) / T.N = μ 0
    have h0 := crs_comb (μ 1) (-μ 0) 1 0 (T.ω 0) (T.ω 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h0
    rw [e, h0, T.area]
    field_simp
    ring
  · show crs (T.lat ![μ 1, -μ 0]) (T.ω 1) / T.N = μ 1
    have h0 := crs_comb (μ 1) (-μ 0) 0 1 (T.ω 0) (T.ω 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_add] at h0
    rw [e, h0, T.area]
    field_simp
    ring

lemma summable_radial_ak {f : ℝ → ℝ} (hf : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 2) :
    Summable (fun k : Fin 2 → ℤ => f (‖T.ak k‖ ^ 2)) := by
  have h := summable_lattice_decay T.B' 0 hf
  refine h.congr (fun k => ?_)
  rw [zero_add, norm_lvec_B']

end Torus

end SQ
