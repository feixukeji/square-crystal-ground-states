import SQ.Num.Expint

/-!
# The integrals `I_m(y, c) = ∫₁^∞ u^{m-1/2} e^{-πyu - πc/u} du`

The target functions of theorem B and all their Taylor coefficients in `s` (or `y`) and in the
parameter `δ = d²` are combinations of these.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

noncomputable def Ig (m : ℤ) (y c u : ℝ) : ℝ :=
  u ^ ((m : ℝ) - 1 / 2) * Real.exp (-π * y * u - π * c / u)

noncomputable def Iint (m : ℤ) (y c : ℝ) : ℝ := ∫ u in Ioi (1 : ℝ), Ig m y c u

/-- `g(n, z) = ∫₀^∞ (1+v)^{-n-1/2} e^{-zv} dv = e^z E_{n+1/2}(z)` -/
noncomputable def Gh (n : ℕ) (z : ℝ) : ℝ := Real.exp z * Iint (-(n : ℤ)) (z / π) 0

lemma Ig_nonneg {m : ℤ} {y c u : ℝ} (hu : 0 ≤ u) : 0 ≤ Ig m y c u :=
  mul_nonneg (Real.rpow_nonneg hu _) (Real.exp_pos _).le

lemma measurable_Ig (m : ℤ) (y c : ℝ) : Measurable (Ig m y c) := by
  unfold Ig
  exact (measurable_id.pow_const _).mul (Real.measurable_exp.comp
    ((measurable_const.mul measurable_id).sub (measurable_const.div measurable_id)))

lemma Ig_le_pow {m : ℤ} {y c u : ℝ} (hc : 0 ≤ c) (hu : 1 ≤ u) :
    Ig m y c u ≤ u ^ m.natAbs * Real.exp (-(π * y) * u) := by
  unfold Ig
  have h0 : 0 < u := by linarith
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (pow_nonneg h0.le _)
  · rw [← Real.rpow_natCast u]
    refine Real.rpow_le_rpow_of_exponent_le hu ?_
    have h1 : (m : ℝ) ≤ (m.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
    linarith
  · have h1 : 0 ≤ π * c / u := by have := Real.pi_pos; positivity
    nlinarith

lemma integrable_Ig (m : ℤ) {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    IntegrableOn (Ig m y c) (Ioi 1) := by
  have h := ((integral_pow_exp m.natAbs (by positivity : 0 < π * y)).1).mono_set
    (Ioi_subset_Ioi (zero_le_one' ℝ))
  refine h.mono' (measurable_Ig m y c).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
  rw [Real.norm_of_nonneg (Ig_nonneg (by linarith))]
  exact Ig_le_pow hc hu1

lemma Iint_nonneg (m : ℤ) (y c : ℝ) : 0 ≤ Iint m y c :=
  setIntegral_nonneg measurableSet_Ioi fun u hu => by
    have : (1 : ℝ) < u := hu
    exact Ig_nonneg (by linarith)

/-- decreasing in `y` and in `c`, increasing in `m` -/
lemma Iint_mono {m m' : ℤ} {y y' c c' : ℝ} (hm : m ≤ m') (hy : 0 < y) (hyy : y ≤ y') (hc : 0 ≤ c)
    (hcc : c ≤ c') : Iint m y' c' ≤ Iint m' y c := by
  refine setIntegral_mono_on (integrable_Ig m (hy.trans_le hyy) (hc.trans hcc))
    (integrable_Ig m' hy hc) measurableSet_Ioi (fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  unfold Ig
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu1.le ?_) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
  · have : (m : ℝ) ≤ m' := by exact_mod_cast hm
    linarith
  · have hπ := Real.pi_pos
    have h1 : π * y * u ≤ π * y' * u := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyy hπ.le) hu0.le
    have h2 : π * c / u ≤ π * c' / u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hπ.le) hu0.le
    linarith

/-! ### Recurrence -/

lemma hasDerivAt_Ig_prim (m : ℤ) (y c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => u ^ ((m : ℝ) + 1 / 2) * Real.exp (-π * y * u - π * c / u))
      (((m : ℝ) + 1 / 2) * Ig m y c u - π * y * Ig (m + 1) y c u + π * c * Ig (m - 1) y c u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ ((m : ℝ) + 1 / 2))
      (((m : ℝ) + 1 / 2) * u ^ ((m : ℝ) + 1 / 2 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun u : ℝ => -π * y * u - π * c / u)
      (-π * y - π * c * (-(u ^ 2)⁻¹)) u := by
    have a : HasDerivAt (fun u : ℝ => -π * y * u) (-π * y) u :=
      ((hasDerivAt_id u).const_mul (-π * y)).congr_deriv (mul_one _)
    have b : HasDerivAt (fun u : ℝ => π * c / u) (π * c * (-(u ^ 2)⁻¹)) u := by
      simp only [div_eq_mul_inv]
      exact (hasDerivAt_inv hu.ne').const_mul (π * c)
    exact a.sub b
  refine (h1.mul h2.exp).congr_deriv ?_
  unfold Ig
  have e1 : u ^ ((m : ℝ) + 1 / 2 - 1) = u ^ ((m : ℝ) - 1 / 2) := by congr 1; ring
  have e2 : u ^ ((m : ℝ) + 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * u := by
    rw [show (m : ℝ) + 1 / 2 = ((m : ℝ) - 1 / 2) + 1 by ring, Real.rpow_add hu, Real.rpow_one]
  have e3 : u ^ (((m + 1 : ℤ) : ℝ) - 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * u := by
    rw [← e2]; congr 1; push_cast; ring
  have e4 : u ^ (((m - 1 : ℤ) : ℝ) - 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * u⁻¹ := by
    rw [show (((m - 1 : ℤ) : ℝ) - 1 / 2) = ((m : ℝ) - 1 / 2) + (-1) by push_cast; ring,
      Real.rpow_add hu, Real.rpow_neg_one]
  rw [e1, e2, e3, e4]
  have hu0 : u ≠ 0 := hu.ne'
  field_simp
  ring

lemma Iint_rec (m : ℤ) {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    ((m : ℝ) + 1 / 2) * Iint m y c - π * y * Iint (m + 1) y c + π * c * Iint (m - 1) y c =
      -Real.exp (-π * y - π * c) := by
  set f : ℝ → ℝ := fun u => u ^ ((m : ℝ) + 1 / 2) * Real.exp (-π * y * u - π * c / u) with hf
  set g : ℝ → ℝ := fun u => ((m : ℝ) + 1 / 2) * Ig m y c u - π * y * Ig (m + 1) y c u +
    π * c * Ig (m - 1) y c u with hg
  have h1 := (integrable_Ig m hy hc).const_mul ((m : ℝ) + 1 / 2)
  have h2 := (integrable_Ig (m + 1) hy hc).const_mul (π * y)
  have h3 := (integrable_Ig (m - 1) hy hc).const_mul (π * c)
  have hgi : IntegrableOn g (Ioi 1) := (h1.sub h2).add h3
  have hder : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt f (g u) u := fun u hu =>
    hasDerivAt_Ig_prim m y c (lt_trans one_pos hu)
  have hcont : ContinuousWithinAt f (Ici 1) 1 :=
    (hasDerivAt_Ig_prim m y c one_pos).continuousAt.continuousWithinAt
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m.natAbs + 1 : ℕ) : ℝ) (π * y)
      (by positivity)
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      rw [hf]
      refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu ?_) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
      · have h1 : (m : ℝ) ≤ (m.natAbs : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
        push_cast
        push_cast at h1
        linarith
      · have h1 : 0 ≤ π * c / u := by
          have := Real.pi_pos; have : 0 < u := by linarith
          positivity
        nlinarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hgi hlim
  have hval : ∫ u in Ioi (1 : ℝ), g u = ((m : ℝ) + 1 / 2) * Iint m y c -
      π * y * Iint (m + 1) y c + π * c * Iint (m - 1) y c := by
    have e1 : ∫ u in Ioi (1 : ℝ), g u = (∫ u in Ioi (1 : ℝ), (((m : ℝ) + 1 / 2) * Ig m y c u -
          π * y * Ig (m + 1) y c u)) + ∫ u in Ioi (1 : ℝ), π * c * Ig (m - 1) y c u :=
      integral_add (h1.sub h2) h3
    have e2 : ∫ u in Ioi (1 : ℝ), (((m : ℝ) + 1 / 2) * Ig m y c u - π * y * Ig (m + 1) y c u) =
        (∫ u in Ioi (1 : ℝ), ((m : ℝ) + 1 / 2) * Ig m y c u) -
          ∫ u in Ioi (1 : ℝ), π * y * Ig (m + 1) y c u := integral_sub h1 h2
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hval] at h
  rw [h, hf]
  dsimp only
  rw [Real.one_rpow, one_mul, zero_sub, mul_one, div_one]

/-! ### The case `c = 0` -/

lemma Ig_shift (n : ℕ) (z u : ℝ) (hu : 0 ≤ u) :
    Real.exp z * Ig (-(n : ℤ)) (z / π) 0 (u + 1) =
      (u + 1) ^ (-(n : ℝ) - 1 / 2) * Real.exp (-z * u) := by
  unfold Ig
  have h : -π * (z / π) * (u + 1) - π * 0 / (u + 1) = -z * u - z := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [h, mul_left_comm, ← Real.exp_add]
  push_cast
  congr 2
  ring

lemma Gh_eq (n : ℕ) (z : ℝ) :
    Gh n z = ∫ u in Ioi (0 : ℝ), (u + 1) ^ (-(n : ℝ) - 1 / 2) * Real.exp (-z * u) := by
  unfold Gh Iint
  rw [← integral_const_mul]
  have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (fun v => Real.exp z * Ig (-(n : ℤ)) (z / π) 0 v) (Ioi 1)
  rw [preimage_add_const_Ioi, sub_self] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  exact Ig_shift n z u (le_of_lt hu)

lemma Gh_zero (z : ℝ) : Gh 0 z = gj 0 z := by
  rw [Gh_eq]
  unfold gj Gint
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
    neg_zero, zero_sub]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  rw [add_comm u 1, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]

lemma Gh_succ (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Gh (n + 1) z = (1 - z * Gh n z) / (n + 1 / 2) := by
  have hy : 0 < z / π := by have := Real.pi_pos; positivity
  have h := Iint_rec (-((n + 1 : ℕ) : ℤ)) hy (le_refl (0 : ℝ))
  have e1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
  have e2 : (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by push_cast; ring
  have e3 : π * (z / π) = z := by
    have := Real.pi_pos.ne'; field_simp
  have e4 : -π * (z / π) - π * 0 = -z := by rw [neg_mul, e3, mul_zero, sub_zero]
  rw [e1, e2, e3, e4, mul_zero, zero_mul, add_zero] at h
  have hn : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  have h' := congrArg (fun t => Real.exp z * t) h
  have e5 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [mul_neg, e5] at h'
  rw [eq_div_iff hn]
  unfold Gh
  linear_combination -h'

lemma Iint_zero_c (n : ℕ) (y : ℝ) : Iint (-(n : ℤ)) y 0 = Real.exp (-π * y) * Gh n (π * y) := by
  unfold Gh
  have e : π * y / π = y := by have := Real.pi_pos.ne'; field_simp
  rw [e, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Exponential series -/

lemma abs_exp_sub_sum_neg (N : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |Real.exp (-x) - ∑ n ∈ Finset.range N, (-x) ^ n / n.factorial| ≤ x ^ N / N.factorial := by
  induction N with
  | zero =>
    intro x hx
    simp [abs_of_pos (Real.exp_pos _), hx]
  | succ N ih =>
    intro x hx
    set R : ℝ → ℝ := fun t => Real.exp (-t) - ∑ n ∈ Finset.range (N + 1), (-t) ^ n / n.factorial
      with hR
    have hd : ∀ t, HasDerivAt R
        (-(Real.exp (-t) - ∑ n ∈ Finset.range N, (-t) ^ n / n.factorial)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        have h := (hasDerivAt_neg t).exp
        rwa [mul_neg_one] at h
      have h2 : ∀ n : ℕ, HasDerivAt (fun t : ℝ => (-t) ^ (n + 1) / (n + 1).factorial)
          (-((-t) ^ n / n.factorial)) t := by
        intro n
        have h := ((hasDerivAt_neg t).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
        refine h.congr_deriv ?_
        have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp
      have h3 : HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), (-t) ^ n / n.factorial)
          (-∑ n ∈ Finset.range N, (-t) ^ n / n.factorial) t := by
        have e : (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), (-t) ^ n / n.factorial) =
            fun t : ℝ => (∑ n ∈ Finset.range N, (-t) ^ (n + 1) / (n + 1).factorial) + 1 := by
          funext s
          rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        rw [e, ← Finset.sum_neg_distrib]
        exact (HasDerivAt.fun_sum fun n _ => h2 n).add_const 1
      exact (h1.sub h3).congr_deriv (by ring)
    have hR0 : R 0 = 0 := by
      rw [hR]; dsimp only
      rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := R)
      (f' := fun t => -(Real.exp (-t) - ∑ n ∈ Finset.range N, (-t) ^ n / n.factorial))
      (a := 0) (b := x) (B := fun t => t ^ (N + 1) / (N + 1).factorial)
      (B' := fun t => t ^ N / N.factorial)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (by rw [hR0, norm_zero]; simp)
      (fun s => by
        have h := (hasDerivAt_pow (N + 1) s).div_const ((N + 1).factorial : ℝ)
        refine h.congr_deriv ?_
        have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp)
      (fun s hs => by
        rw [norm_neg, Real.norm_eq_abs]
        exact ih s hs.1)
    have h2 := h (right_mem_Icc.mpr hx)
    rwa [Real.norm_eq_abs] at h2

/-- `e^x` minus its Taylor polynomial, for any real `x` -/
lemma abs_exp_sub_sum (N : ℕ) (x : ℝ) :
    |Real.exp x - ∑ n ∈ Finset.range N, x ^ n / n.factorial| ≤
      |x| ^ N / N.factorial * max 1 (Real.exp x) := by
  rcases le_total x 0 with hx | hx
  · have h := abs_exp_sub_sum_neg N (-x) (by linarith)
    rw [neg_neg] at h
    rw [abs_of_nonpos hx]
    refine h.trans (le_mul_of_one_le_right ?_ (le_max_left _ _))
    exact div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  · rw [abs_of_nonneg hx, max_eq_right (Real.one_le_exp hx),
      abs_of_nonneg (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx N))]
    revert x
    induction N with
    | zero => intro x _; simp
    | succ N ih =>
      intro x hx
      set R : ℝ → ℝ := fun t => Real.exp t - ∑ n ∈ Finset.range (N + 1), t ^ n / n.factorial
        with hR
      set B : ℝ → ℝ := fun t => t ^ (N + 1) / (N + 1).factorial * Real.exp t with hB
      have hd : ∀ t, HasDerivAt R (Real.exp t - ∑ n ∈ Finset.range N, t ^ n / n.factorial) t := by
        intro t
        have h2 : ∀ n : ℕ, HasDerivAt (fun t : ℝ => t ^ (n + 1) / (n + 1).factorial)
            (t ^ n / n.factorial) t := by
          intro n
          have h := (hasDerivAt_pow (n + 1) t).div_const ((n + 1).factorial : ℝ)
          refine h.congr_deriv ?_
          have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp
        have h3 : HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), t ^ n / n.factorial)
            (∑ n ∈ Finset.range N, t ^ n / n.factorial) t := by
          have e : (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), t ^ n / n.factorial) =
              fun t : ℝ => (∑ n ∈ Finset.range N, t ^ (n + 1) / (n + 1).factorial) + 1 := by
            funext s
            rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
          rw [e]
          exact (HasDerivAt.fun_sum fun n _ => h2 n).add_const 1
        exact (Real.hasDerivAt_exp t).sub h3
      have hR0 : R 0 = 0 := by
        rw [hR]; dsimp only
        rw [Real.exp_zero, Finset.sum_range_succ']
        simp
      have h := image_le_of_deriv_right_le_deriv_boundary (f := R)
        (f' := fun t => Real.exp t - ∑ n ∈ Finset.range N, t ^ n / n.factorial)
        (a := 0) (b := x) (B := B)
        (B' := fun t => t ^ N / N.factorial * Real.exp t +
          t ^ (N + 1) / (N + 1).factorial * Real.exp t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt)
        (by rw [hR0, hB]; simp)
        (by
          rw [hB]
          exact ((continuous_pow _).div_const _ |>.mul Real.continuous_exp).continuousOn)
        (fun s _ => by
          have h := (hasDerivAt_pow (N + 1) s).div_const ((N + 1).factorial : ℝ)
          refine ((h.mul (Real.hasDerivAt_exp s)).congr_deriv ?_).hasDerivWithinAt
          have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp)
        (fun s hs => by
          refine (ih s hs.1).trans (le_add_of_nonneg_right ?_)
          exact mul_nonneg (div_nonneg (pow_nonneg hs.1 _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
      exact h (right_mem_Icc.mpr hx)

/-! ### Expansion in `c` -/

/-- the exponential series of `e^{-π h/u}` under the integral -/
lemma Iint_expand (m : ℤ) (J : ℕ) {y c h : ℝ} (hy : 0 < y) (hc : 0 ≤ c) (hch : 0 ≤ c + h)
    {w : ℝ} (hw : |h| ≤ w) :
    |Iint m y (c + h) - ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Iint (m - j) y c| ≤
      (π * w) ^ J / J.factorial * Iint (m - J) y (min c (c + h)) := by
  have hπ := Real.pi_pos
  have hmin : 0 ≤ min c (c + h) := le_min hc hch
  have hint : ∀ j : ℕ, IntegrableOn (fun u => (-(π * h)) ^ j / j.factorial * Ig (m - j) y c u)
      (Ioi 1) := fun j => (integrable_Ig _ hy hc).const_mul _
  have hsum : ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Iint (m - j) y c =
      ∫ u in Ioi (1 : ℝ), ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Ig (m - j) y c u := by
    rw [integral_finsetSum _ (fun j _ => hint j)]
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul]; rfl)
  rw [hsum]
  unfold Iint
  rw [← integral_sub (integrable_Ig _ hy hch) (integrable_finsetSum _ (fun j _ => hint j)),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_Ig _ hy hmin).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  set x : ℝ := -(π * h) / u with hx
  have hpow : ∀ j : ℕ, u ^ (((m - j : ℤ) : ℝ) - 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * (u⁻¹) ^ j := by
    intro j
    rw [show (((m - j : ℤ) : ℝ) - 1 / 2) = ((m : ℝ) - 1 / 2) - (j : ℝ) by push_cast; ring,
      Real.rpow_sub hu0, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  set A : ℝ := u ^ ((m : ℝ) - 1 / 2) * Real.exp (-π * y * u - π * c / u) with hA
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
  have e1 : Ig m y (c + h) u = A * Real.exp x := by
    unfold Ig
    rw [hA, mul_assoc (u ^ ((m : ℝ) - 1 / 2)), ← Real.exp_add, hx]
    congr 2
    field_simp
    ring
  have e2 : ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Ig (m - j) y c u =
      A * ∑ j ∈ Finset.range J, x ^ j / j.factorial := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold Ig
    rw [hpow, hA, hx, div_pow, inv_pow]
    ring
  rw [e1, e2, ← mul_sub, norm_mul, Real.norm_of_nonneg hA0, Real.norm_eq_abs]
  have h3 := abs_exp_sub_sum J x
  have e3 : (π * w) ^ J / J.factorial * Ig (m - J) y (min c (c + h)) u =
      A * ((π * w / u) ^ J / J.factorial * Real.exp (π * c / u - π * min c (c + h) / u)) := by
    unfold Ig
    have e : Real.exp (-π * y * u - π * min c (c + h) / u) =
        Real.exp (-π * y * u - π * c / u) * Real.exp (π * c / u - π * min c (c + h) / u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpow, hA, e, div_pow, inv_pow]
    ring
  rw [e3]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) hA0
  have h4 : |x| ≤ π * w / u := by
    rw [hx, abs_div, abs_neg, abs_mul, abs_of_pos hπ, abs_of_pos hu0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hπ.le) hu0.le
  have h5 : max 1 (Real.exp x) = Real.exp (π * c / u - π * min c (c + h) / u) := by
    have e : π * c / u - π * min c (c + h) / u = max 0 x := by
      rcases le_total 0 h with h0 | h0
      · have hx0 : x ≤ 0 := by
          rw [hx]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hu0.le
        rw [min_eq_left (by linarith), max_eq_left hx0, sub_self]
      · have hx0 : 0 ≤ x := by
          rw [hx]
          exact div_nonneg (by nlinarith) hu0.le
        rw [min_eq_right (by linarith), max_eq_right hx0, hx]
        field_simp
        ring
    rw [e, Real.exp_monotone.map_max, Real.exp_zero]
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h4 _) (Nat.cast_nonneg _)

/-! ### Derivatives in `y` -/

lemma hasDerivAt_Iint (m : ℤ) {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    HasDerivAt (fun y => Iint m y c) (-π * Iint (m + 1) y c) y := by
  have hπ := Real.pi_pos
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun y u => Ig m y c u) (F' := fun y u => -π * Ig (m + 1) y c u)
    (x₀ := y) (s := Ioi (y / 2)) (bound := fun u => π * Ig (m + 1) (y / 2) c u)
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun x => (measurable_Ig m x c).aestronglyMeasurable)
    (integrable_Ig m hy hc)
    (measurable_const.mul (measurable_Ig (m + 1) y c)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu x hx => by
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      have hx' : y / 2 < x := hx
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hπ.le,
        Real.norm_of_nonneg (Ig_nonneg hu0.le)]
      refine mul_le_mul_of_nonneg_left ?_ hπ.le
      unfold Ig
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hu0.le _)
      have h1 : π * (y / 2) * u ≤ π * x * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'.le hπ.le) hu0.le
      linarith))
    ((integrable_Ig (m + 1) (by linarith : 0 < y / 2) hc).const_mul π)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu x _ => by
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      have h1 : HasDerivAt (fun x : ℝ => -π * x * u - π * c / u) (-π * u) x := by
        have h := (((hasDerivAt_id x).const_mul (-π)).mul_const u).sub_const (π * c / u)
        exact h.congr_deriv (by ring)
      refine (h1.exp.const_mul (u ^ ((m : ℝ) - 1 / 2))).congr_deriv ?_
      unfold Ig
      have e : u ^ (((m + 1 : ℤ) : ℝ) - 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * u := by
        rw [show (((m + 1 : ℤ) : ℝ) - 1 / 2) = ((m : ℝ) - 1 / 2) + 1 by push_cast; ring,
          Real.rpow_add hu0, Real.rpow_one]
      rw [e]; ring))
  refine h.2.congr_deriv ?_
  rw [integral_const_mul]
  rfl

/-- the `k`-th Taylor coefficient in `y` of `I_m` -/
noncomputable def Ic (m : ℤ) (c : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (-π) ^ k / k.factorial * Iint (m + k) y c

lemma hasDerivAt_Ic (m : ℤ) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Ic m c k) ((k + 1) * Ic m c (k + 1) y) y := by
  refine ((hasDerivAt_Iint (m + k) hy hc).const_mul ((-π) ^ k / (k.factorial : ℝ))).congr_deriv ?_
  unfold Ic
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one,
    show m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 by push_cast; ring]
  field_simp

end SQC
