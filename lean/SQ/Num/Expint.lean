import SQ.Num.Jet
import SQ.Check.Expint
import SQ.Num.Cover
import SQ.B.Ewald

/-!
# Soundness of the exponential integral `G(z) = ∫₀^∞ (1+u)^{-1/2} e^{-zu} du`

`VS s = e^{-πs} G(πs)`, the basic target function of theorem B.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

noncomputable def Gint (k : ℕ) (z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ k * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u)

/-- the `k`-th Taylor coefficient of `G = Gint 0` -/
noncomputable def gj (k : ℕ) (z : ℝ) : ℝ := (-1) ^ k / k.factorial * Gint k z

lemma integral_pow_exp (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u => u ^ k * Real.exp (-z * u)) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-z * u) = k.factorial / z ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := z) (by positivity) hz
  have e : ∀ u ∈ Ioi (0 : ℝ), u ^ ((k : ℝ) + 1 - 1) * Real.exp (-(z * u)) =
      u ^ k * Real.exp (-z * u) := by
    intro u _
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  have hv : (1 / z) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) =
      k.factorial / z ^ (k + 1) := by
    rw [Real.Gamma_nat_eq_factorial, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [hv] at h
  refine ⟨?_, h⟩
  by_contra hc
  rw [integral_undef hc] at h
  have h1 : (0 : ℝ) < k.factorial / z ^ (k + 1) :=
    div_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos hz _)
  linarith

lemma inv_sqrt_le_one {u : ℝ} (hu : 0 ≤ u) : (Real.sqrt (1 + u))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

lemma Gint_integrable (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u => u ^ k * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u)) (Ioi 0) := by
  refine (integral_pow_exp k hz).1.mono' ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ =>
      u ^ k * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hu0.le _) (inv_sqrt_le_one hu0.le)) (Real.exp_pos _).le

lemma Gint_nonneg (k : ℕ) (z : ℝ) : 0 ≤ Gint k z :=
  setIntegral_nonneg measurableSet_Ioi fun u hu => by
    have : (0 : ℝ) < u := hu
    positivity

lemma Gint_le (k : ℕ) {z : ℝ} (hz : 0 < z) : Gint k z ≤ k.factorial / z ^ (k + 1) := by
  rw [← (integral_pow_exp k hz).2]
  refine setIntegral_mono_on (Gint_integrable k hz) (integral_pow_exp k hz).1 measurableSet_Ioi
    (fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg hu0.le _) (inv_sqrt_le_one hu0.le)) (Real.exp_pos _).le

lemma abs_gj_le (k : ℕ) {z : ℝ} (hz : 0 < z) : |gj k z| ≤ (z ^ (k + 1))⁻¹ := by
  unfold gj
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast,
    abs_of_nonneg (Gint_nonneg _ _)]
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  refine (mul_le_mul_of_nonneg_left (Gint_le k hz) (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma hasDerivAt_Gint (k : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Gint k) (-Gint (k + 1) z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z u => u ^ k * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u))
    (F' := fun z u => -(u ^ (k + 1) * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u)))
    (x₀ := z) (s := Ioi (z / 2))
    (bound := fun u => u ^ (k + 1) * Real.exp (-(z / 2) * u))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun x => (by fun_prop : Measurable fun u : ℝ =>
      u ^ k * (Real.sqrt (1 + u))⁻¹ * Real.exp (-x * u)).aestronglyMeasurable)
    (Gint_integrable k hz)
    (by fun_prop : Measurable fun u : ℝ =>
      -(u ^ (k + 1) * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u))).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu x hx => by
      have hu0 : (0 : ℝ) < u := hu
      have hx' : z / 2 < x := hx
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (mul_le_of_le_one_right (pow_nonneg hu0.le _) (inv_sqrt_le_one hu0.le))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (pow_nonneg hu0.le _)
      nlinarith))
    (integral_pow_exp (k + 1) (by linarith : 0 < z / 2)).1
    (Eventually.of_forall fun u x _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x * u)) (Real.exp (-x * u) * (-u)) x := by
        refine HasDerivAt.exp ?_
        simpa using (hasDerivAt_id x).neg.mul_const u
      refine (h1.const_mul (u ^ k * (Real.sqrt (1 + u))⁻¹)).congr_deriv ?_
      ring)
  refine h.2.congr_deriv ?_
  rw [integral_neg]
  rfl

lemma hasDerivAt_gj (k : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (gj k) ((k + 1) * gj (k + 1) z) z := by
  refine ((hasDerivAt_Gint k hz).const_mul ((-1) ^ k / (k.factorial : ℝ))).congr_deriv ?_
  unfold gj
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp

/-! ### The recurrence -/

lemma hasDerivAt_ibp (k : ℕ) (z u : ℝ) (hu : 0 < 1 + u) :
    HasDerivAt (fun u => u ^ k * Real.sqrt (1 + u) * Real.exp (-z * u))
      ((k * u ^ (k - 1) * Real.sqrt (1 + u) + u ^ k * (1 / (2 * Real.sqrt (1 + u)))
        - z * (u ^ k * Real.sqrt (1 + u))) * Real.exp (-z * u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u)) (1 / (2 * Real.sqrt (1 + u))) u :=
    ((hasDerivAt_id u).const_add 1).sqrt hu.ne'
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-z * u)) (Real.exp (-z * u) * (-z)) u := by
    refine HasDerivAt.exp ?_
    exact ((hasDerivAt_id u).const_mul (-z)).congr_deriv (mul_one _)
  refine (((hasDerivAt_pow k u).mul h1).mul h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

lemma sqrt_split {u : ℝ} (hu : 0 < 1 + u) :
    Real.sqrt (1 + u) = (1 + u) * (Real.sqrt (1 + u))⁻¹ := by
  have h : Real.sqrt (1 + u) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  rw [eq_mul_inv_iff_mul_eq₀ h, Real.mul_self_sqrt hu.le]

/-- integration by parts -/
lemma ibp (k : ℕ) {z : ℝ} (hz : 0 < z) :
    k * (Gint (k - 1) z + Gint k z) + Gint k z / 2 - z * (Gint k z + Gint (k + 1) z) =
      -(if k = 0 then 1 else 0) := by
  set f : ℝ → ℝ := fun u => u ^ k * Real.sqrt (1 + u) * Real.exp (-z * u) with hf
  set I : ℕ → ℝ → ℝ := fun j u => u ^ j * (Real.sqrt (1 + u))⁻¹ * Real.exp (-z * u) with hI
  set g : ℝ → ℝ := fun u => k * (I (k - 1) u + I k u) + I k u / 2 - z * (I k u + I (k + 1) u)
    with hg
  have hII : ∀ j, IntegrableOn (I j) (Ioi 0) := fun j => Gint_integrable j hz
  have hgi : IntegrableOn g (Ioi 0) := by
    rw [hg]
    exact ((((hII (k - 1)).add (hII k)).const_mul (k : ℝ)).add ((hII k).div_const 2)).sub
      (((hII k).add (hII (k + 1))).const_mul z)
  have hder : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (g u) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by have : (0 : ℝ) < u := hu; linarith
    refine (hasDerivAt_ibp k z u hu1).congr_deriv ?_
    have hs : Real.sqrt (1 + u) ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
    have e2 : 1 / (2 * Real.sqrt (1 + u)) = (Real.sqrt (1 + u))⁻¹ / 2 := by
      field_simp
    have hk : (k : ℝ) * u ^ (k - 1) * (1 + u) = k * (u ^ (k - 1) + u ^ k) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · rw [mul_add, mul_one, mul_add, mul_assoc (k : ℝ) (u ^ (k - 1)) u, ← pow_succ,
          Nat.sub_add_cancel h]
    have es := sqrt_split hu1
    rw [hg, hI]
    dsimp only
    rw [e2]
    set w := (Real.sqrt (1 + u))⁻¹ with hw
    rw [es]
    linear_combination (w * Real.exp (-z * u)) * hk
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    refine (ContinuousAt.continuousWithinAt ?_)
    rw [hf]
    exact ((continuousAt_id.pow k).mul ((continuousAt_const.add continuousAt_id).sqrt)).mul
      (by fun_prop)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (u ^ k + u ^ (k + 1)) * Real.exp (-z * u)) atTop (𝓝 0) := by
      have h := fun n : ℕ => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) z hz
      have h2 := (h k).add (h (k + 1))
      rw [add_zero] at h2
      refine h2.congr (fun u => ?_)
      rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [hf]; positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [hf]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h3 : Real.sqrt (1 + u) ≤ 1 + u := by
        have h4 : Real.sqrt (1 + u) ≤ Real.sqrt ((1 + u) ^ 2) :=
          Real.sqrt_le_sqrt (le_self_pow₀ (by linarith) two_ne_zero)
        rwa [Real.sqrt_sq (by linarith)] at h4
      refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hu k)).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hgi hlim
  have hval : ∫ u in Ioi (0 : ℝ), g u =
      k * (Gint (k - 1) z + Gint k z) + Gint k z / 2 - z * (Gint k z + Gint (k + 1) z) := by
    have h1 := ((hII (k - 1)).add (hII k)).const_mul (k : ℝ)
    have h2 := (hII k).div_const 2
    have h3 := ((hII k).add (hII (k + 1))).const_mul z
    rw [hg]
    have e1 : ∫ u in Ioi (0 : ℝ), ((k : ℝ) * (I (k - 1) u + I k u) + I k u / 2) =
        (∫ u in Ioi (0 : ℝ), (k : ℝ) * (I (k - 1) u + I k u)) +
          ∫ u in Ioi (0 : ℝ), I k u / 2 := integral_add h1 h2
    have e2 : ∫ u in Ioi (0 : ℝ), ((k : ℝ) * (I (k - 1) u + I k u) + I k u / 2 -
          z * (I k u + I (k + 1) u)) =
        (∫ u in Ioi (0 : ℝ), ((k : ℝ) * (I (k - 1) u + I k u) + I k u / 2)) -
          ∫ u in Ioi (0 : ℝ), z * (I k u + I (k + 1) u) := integral_sub (h1.add h2) h3
    rw [e2, e1, integral_const_mul, integral_const_mul, integral_div,
      integral_add (hII (k - 1)) (hII k), integral_add (hII k) (hII (k + 1))]
    rfl
  rw [hval] at h
  rw [h, hf]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · simp [h0]
  · dsimp only
    rw [if_neg h0.ne', neg_zero, zero_pow h0.ne']
    ring

/-- `z (k+1) g_{k+1} = (z - k - 1/2) g_k + g_{k-1} - δ_{k0}` -/
lemma gj_rec (k : ℕ) {z : ℝ} (hz : 0 < z) :
    z * (k + 1) * gj (k + 1) z = (z - (2 * k + 1) / 2) * gj k z +
      (if k = 0 then 0 else gj (k - 1) z) - (if k = 0 then 1 else 0) := by
  have h := ibp k hz
  rcases k with _ | k
  · rw [if_pos rfl] at h
    rw [if_pos rfl, if_pos rfl]
    unfold gj
    simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_zero, zero_add] at h ⊢
    norm_num at h ⊢
    linarith
  · rw [if_neg (Nat.succ_ne_zero k)] at h
    rw [if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k)]
    simp only [Nat.add_sub_cancel] at h ⊢
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast at h
    have key : z * Gint (k + 1 + 1) z =
        ((k : ℝ) + 1) * Gint k z + ((k : ℝ) + 3 / 2 - z) * Gint (k + 1) z := by linarith
    set c : ℝ := (-1) ^ k / k.factorial with hc
    have eA : gj (k + 1 + 1) z = c * (Gint (k + 1 + 1) z / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      unfold gj
      rw [hc, Nat.factorial_succ (k + 1), Nat.factorial_succ k, pow_succ, pow_succ]
      push_cast; field_simp; ring
    have eB : gj (k + 1) z = c * (-Gint (k + 1) z / ((k : ℝ) + 1)) := by
      unfold gj
      rw [hc, Nat.factorial_succ k, pow_succ]
      push_cast; field_simp
    have eC : gj k z = c * Gint k z := rfl
    rw [eA, eB, eC]
    have h4 : z * (((k + 1 : ℕ) : ℝ) + 1) *
        (c * (Gint (k + 1 + 1) z / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        c / ((k : ℝ) + 1) * (z * Gint (k + 1 + 1) z) := by
      push_cast; field_simp; ring
    rw [h4, key]
    push_cast; field_simp; ring

/-! ### The series -/

/-- the solution of the recurrence with initial value `v`; `δ = 1` is the inhomogeneous one -/
noncomputable def cSeq (z0 δ v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (v, 0)
  | k + 1 =>
    let p := cSeq z0 δ v k
    (((z0 - (2 * k + 1) / 2) * p.1 + p.2 - (if k = 0 then δ else 0)) / (z0 * (k + 1)), p.1)

lemma cSeq_snd (z0 δ v : ℝ) (k : ℕ) :
    (cSeq z0 δ v k).2 = if k = 0 then 0 else (cSeq z0 δ v (k - 1)).1 := by
  rcases k with _ | k
  · rfl
  · rw [if_neg (Nat.succ_ne_zero k)]
    rfl

lemma cSeq_gj {z0 : ℝ} (hz : 0 < z0) (k : ℕ) : (cSeq z0 1 (gj 0 z0) k).1 = gj k z0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rfl
    · have h := gj_rec k hz
      have h2 : (cSeq z0 1 (gj 0 z0) k).2 = if k = 0 then 0 else gj (k - 1) z0 := by
        rw [cSeq_snd]
        split
        · rfl
        · exact ih (k - 1) (by omega)
      show ((z0 - (2 * k + 1) / 2) * (cSeq z0 1 (gj 0 z0) k).1 + (cSeq z0 1 (gj 0 z0) k).2 -
        (if k = 0 then 1 else 0)) / (z0 * (k + 1)) = gj (k + 1) z0
      rw [ih k (Nat.lt_succ_self k), h2, ← h]
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp

/-- linearity in the initial value -/
lemma cSeq_add (z0 v w : ℝ) (k : ℕ) :
    (cSeq z0 1 (v + w) k).1 = (cSeq z0 1 v k).1 + (cSeq z0 0 w k).1 ∧
    (cSeq z0 1 (v + w) k).2 = (cSeq z0 1 v k).2 + (cSeq z0 0 w k).2 := by
  induction k with
  | zero => simp [cSeq]
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    simp only [cSeq]
    rw [ih.1, ih.2, ite_self]
    ring

lemma cSeq_smul (z0 c v : ℝ) (k : ℕ) :
    (cSeq z0 0 (c * v) k).1 = c * (cSeq z0 0 v k).1 ∧
    (cSeq z0 0 (c * v) k).2 = c * (cSeq z0 0 v k).2 := by
  induction k with
  | zero => simp [cSeq]
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    simp only [cSeq]
    rw [ih.1, ih.2, ite_self]
    ring

lemma mem_gSeries (inh : Bool) {z0 h g : RB} {a b v : ℝ} (hz : z0.Mem a) (hpos : z0.pos = true)
    (hh : h.Mem b) (hg : g.Mem v) (K : ℕ) :
    (gSeries inh z0 h g K).Mem
      (∑ k ∈ Finset.range K, (cSeq a (if inh then 1 else 0) v k).1 * b ^ k) := by
  have ha : 0 < a := RB.pos_of_mem hz hpos
  set δ : ℝ := if inh then 1 else 0 with hδ
  set r := h * RB.inv z0 with hr
  have hrm : r.Mem (b / a) := by
    rw [div_eq_mul_inv]; exact RB.mem_mul hh (RB.mem_inv hz hpos)
  set step : ℕ → RB × RB × RB → RB × RB × RB := fun k x =>
    let y := gStep inh z0 h r k (x.2.1, x.2.2)
    (x.1 + x.2.1, y.1, y.2) with hstep
  set c : ℕ → ℝ := fun k => (cSeq a δ v k).1 with hc
  have key : ∀ n, (iterFn (RB.zero, g, RB.zero) step n).1.Mem
        (∑ k ∈ Finset.range n, c k * b ^ k) ∧
      (iterFn (RB.zero, g, RB.zero) step n).2.1.Mem (c n * b ^ n) ∧
      (iterFn (RB.zero, g, RB.zero) step n).2.2.Mem ((cSeq a δ v n).2 * b ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.sum_range_zero]; exact RB.mem_zero
      · show g.Mem (c 0 * b ^ 0)
        rw [pow_zero, mul_one]; exact hg
      · show RB.zero.Mem ((cSeq a δ v 0).2 * b ^ 0)
        rw [show (cSeq a δ v 0).2 = 0 from rfl, zero_mul]; exact RB.mem_zero
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set x := iterFn (RB.zero, g, RB.zero) step n with hx
      have e : iterFn (RB.zero, g, RB.zero) step (n + 1) = step n x := rfl
      rw [e]
      have hA : (z0 - RB.ofFrac (2 * n + 1 : ℕ) 2).Mem (a - (2 * n + 1) / 2) := by
        have h := RB.mem_ofFrac ((2 * n + 1 : ℕ) : ℤ) (q := 2) (by norm_num)
        refine RB.mem_sub hz (cast (congrArg _ ?_) h)
        push_cast; ring
      have hC := RB.mem_add (RB.mem_mul h2 hA) h3
      have hB : (if inh && n == 0 then
            x.2.1 * (z0 - RB.ofFrac (2 * n + 1 : ℕ) 2) + x.2.2 - RB.ofInt 1
          else x.2.1 * (z0 - RB.ofFrac (2 * n + 1 : ℕ) 2) + x.2.2).Mem
          (c n * b ^ n * (a - (2 * n + 1) / 2) + (cSeq a δ v n).2 * b ^ n -
            (if n = 0 then δ else 0)) := by
        have h01 : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          cases inh
          · simp only [Bool.false_and, Bool.false_eq_true, if_false, hδ, if_pos, sub_zero]
            exact hC
          · simp only [Bool.true_and, beq_self_eq_true, if_true, hδ]
            exact RB.mem_sub hC h01
        · have e1 : (inh && n == 0) = false := by
            rw [beq_eq_false_iff_ne.mpr h0.ne', Bool.and_false]
          rw [e1, if_neg Bool.false_ne_true, if_neg h0.ne', sub_zero]
          exact hC
      have hrec : c (n + 1) * b ^ (n + 1) =
          (c n * b ^ n * (a - (2 * n + 1) / 2) + (cSeq a δ v n).2 * b ^ n -
            (if n = 0 then δ else 0)) * (b / a) / ((n + 1 : ℕ) : ℝ) := by
        have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : a ≠ 0 := ha.ne'
        have e1 : c (n + 1) = ((a - (2 * n + 1) / 2) * c n + (cSeq a δ v n).2 -
            (if n = 0 then δ else 0)) / (a * (n + 1)) := rfl
        have e2 : (if n = 0 then δ else 0) = (if n = 0 then δ else 0) * b ^ n := by
          split
          · rename_i h; rw [h, pow_zero, mul_one]
          · rw [zero_mul]
        rw [e1]
        conv_rhs => rw [e2]
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp
      refine ⟨?_, ?_, ?_⟩
      · show (x.1 + x.2.1).Mem _
        rw [Finset.sum_range_succ]
        exact RB.mem_add h1 h2
      · show (gStep inh z0 h r n (x.2.1, x.2.2)).1.Mem _
        rw [hrec]
        exact RB.mem_divNat (Nat.succ_pos n) (RB.mem_mul hB hrm)
      · show (x.2.1 * h).Mem _
        have e2 : (cSeq a δ v (n + 1)).2 * b ^ (n + 1) = c n * b ^ n * b := by
          show c n * b ^ (n + 1) = _
          rw [pow_succ]; ring
        rw [e2]
        exact RB.mem_mul h2 hh
  exact (key K).1

/-! ### One step, the march, and `G(z)` -/

lemma gj_taylor {z0 ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ z0) (K : ℕ) :
    |gj 0 ζ - ∑ k ∈ Finset.range K, gj k z0 * (ζ - z0) ^ k| ≤
      (z0 - ζ) ^ K * (ζ ^ (K + 1))⁻¹ := by
  -- Taylor's theorem in the variable `x = z - z0`, on the segment `[ζ - z0, 0]`
  set f : ℕ → ℝ → ℝ := fun k t => gj k (z0 + (ζ - z0) * t) * (ζ - z0) ^ k with hf
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ζ ≤ z0 + (ζ - z0) * t := by
    intro t ht
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr h)]
  have hder : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f k) ((k + 1) * f (k + 1) t) t := by
    intro k t ht
    have h1 : HasDerivAt (fun t => z0 + (ζ - z0) * t) (ζ - z0) t := by
      simpa using ((hasDerivAt_id t).const_mul (ζ - z0)).const_add z0
    refine (((hasDerivAt_gj k (lt_of_lt_of_le hζ (hpos t ht))).comp t h1).mul_const _).congr_deriv ?_
    rw [hf]; dsimp only; rw [pow_succ]; ring
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |f K t| ≤ (z0 - ζ) ^ K * (ζ ^ (K + 1))⁻¹ := by
    intro t ht
    rw [hf]
    dsimp only
    rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr h) _)
    have h1 := lt_of_lt_of_le hζ (hpos t ht)
    exact (abs_gj_le K h1).trans (inv_anti₀ (pow_pos hζ _) (pow_le_pow_left₀ hζ.le (hpos t ht) _))
  have key : ∀ (K : ℕ) (f : ℕ → ℝ → ℝ),
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f k) ((k + 1) * f (k + 1) t) t) →
      ∀ B : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, |f K t| ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, |f 0 t - ∑ k ∈ Finset.range K, f k 0 * t ^ k| ≤ B * t ^ K := by
    intro K
    induction K with
    | zero => intro f _ B hB t ht; simpa using hB t ht
    | succ K ih =>
      intro f hf B hB t ht
      set g : ℕ → ℝ → ℝ := fun k t => (k + 1) * f (k + 1) t with hg
      have hgd : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g k) ((k + 1) * g (k + 1) t) t := by
        intro k t ht
        refine ((hf (k + 1) t ht).const_mul ((k : ℝ) + 1)).congr_deriv ?_
        simp only [hg, Nat.cast_add, Nat.cast_one]
      have hgB : ∀ t ∈ Icc (0 : ℝ) 1, |g K t| ≤ (K + 1) * B := by
        intro t ht
        rw [hg]; dsimp only
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left (hB t ht) (by positivity)
      have hIH := ih g hgd _ hgB
      set R : ℝ → ℝ := fun t => f 0 t - ∑ k ∈ Finset.range (K + 1), f k 0 * t ^ k with hR
      have hR0 : R 0 = 0 := by
        rw [hR]; dsimp only; rw [Finset.sum_range_succ']; simp
      have hRd : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt R (g 0 t - ∑ k ∈ Finset.range K, g k 0 * t ^ k) t := by
        intro t ht
        have hS : HasDerivAt (fun t => ∑ k ∈ Finset.range (K + 1), f k 0 * t ^ k)
            (∑ k ∈ Finset.range (K + 1), f k 0 * ((k : ℝ) * t ^ (k - 1))) t :=
          HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).const_mul _
        refine ((hf 0 t ht).sub hS).congr_deriv ?_
        rw [Finset.sum_range_succ' (fun k => f k 0 * ((k : ℝ) * t ^ (k - 1))) K]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_add,
          Nat.cast_one, Nat.add_sub_cancel, one_mul, hg]
        congr 1
        exact Finset.sum_congr rfl (fun k _ => by ring)
      have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := R)
        (f' := fun t => g 0 t - ∑ k ∈ Finset.range K, g k 0 * t ^ k) (a := 0) (b := 1)
        (B := fun t => B * t ^ (K + 1)) (B' := fun t => (K + 1) * B * t ^ K)
        (fun s hs => (hRd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hRd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (by simp [hR0])
        (fun s => by
          have := (hasDerivAt_pow (K + 1) s).const_mul B
          refine this.congr_deriv ?_
          rw [Nat.add_sub_cancel]; push_cast; ring)
        (fun s hs => by simpa only [Real.norm_eq_abs] using hIH s (Ico_subset_Icc_self hs))
      simpa only [Real.norm_eq_abs] using h ht
  have h1 := key K f hder _ hbound 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_pow, mul_one] at h1
  have e0 : f 0 1 = gj 0 ζ := by
    rw [hf]; dsimp only; rw [pow_zero, mul_one]; congr 1; ring
  have es : ∑ k ∈ Finset.range K, f k 0 * 1 ^ k =
      ∑ k ∈ Finset.range K, gj k z0 * (ζ - z0) ^ k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hf]; dsimp only; rw [one_pow, mul_one, mul_zero, add_zero]
  rwa [e0, es] at h1

lemma mem_gDown {z0 z g0 : RB} {a ζ : ℝ} (hz0 : z0.Mem a) (hz : z.Mem ζ) (h0 : z0.pos = true)
    (h1 : z.pos = true) (hle : z.hi ≤ z0.lo) (hg : g0.Mem (gj 0 a)) :
    (gDown z0 z g0).Mem (gj 0 ζ) := by
  have ha : 0 < a := RB.pos_of_mem hz0 h0
  have hζ : 0 < ζ := RB.pos_of_mem hz h1
  have hlt : ζ ≤ a := by
    have k1 := RB.le_hi hz
    have k2 := RB.lo_le hz0
    have k3 : ((z.hi : ℤ) : ℝ) ≤ ((z0.lo : ℤ) : ℝ) := by exact_mod_cast hle
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 2 ^ 128)
  set m : ℝ := (g0.mid : ℝ) / 2 ^ 128 with hm
  set rd : ℝ := (g0.rad : ℝ) / 2 ^ 128 with hrd
  have hmm : (⟨g0.mid, 0⟩ : RB).Mem m := mem_exact g0.mid
  have hrm : (⟨g0.rad, 0⟩ : RB).Mem rd := by
    have h := mem_exact (g0.rad : ℤ)
    rwa [Int.cast_natCast] at h
  have hh : (z - z0).Mem (ζ - a) := RB.mem_sub hz hz0
  have hs := mem_gSeries true hz0 h0 hh hmm gK
  have he := mem_gSeries false hz0 h0 hh hrm gK
  simp only [if_true, Bool.false_eq_true, if_false] at hs he
  set q := (z0 - z) * RB.inv z with hq
  have hqm : q.Mem ((a - ζ) / ζ) := by
    rw [div_eq_mul_inv]
    exact RB.mem_mul (RB.mem_sub hz0 hz) (RB.mem_inv hz h1)
  set rem := iterFn (RB.inv z) (fun _ v => v * q) gK with hrem
  have hremm : rem.Mem ((a - ζ) ^ gK * (ζ ^ (gK + 1))⁻¹) := by
    have key : ∀ n, (iterFn (RB.inv z) (fun _ v => v * q) n).Mem (ζ⁻¹ * ((a - ζ) / ζ) ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]; exact RB.mem_inv hz h1
      | succ n ih =>
        rw [pow_succ, ← mul_assoc]
        exact RB.mem_mul ih hqm
    refine cast (congrArg _ ?_) (key gK)
    rw [div_pow, pow_succ, mul_inv, div_eq_mul_inv]
    ring
  show (((gSeries true z0 (z - z0) ⟨g0.mid, 0⟩ gK).widen
    ((gSeries false z0 (z - z0) ⟨g0.rad, 0⟩ gK).absHi + rem.absHi))).Mem (gj 0 ζ)
  refine RB.mem_widen _ hs ?_
  set d : ℕ → ℝ := fun k => (cSeq a 0 1 k).1 with hd
  -- the computed series is the true one plus a multiple of the homogeneous series
  set e : ℝ := m - gj 0 a with hee
  have hem : |e| ≤ rd := by
    have h := hg
    unfold RB.Mem at h
    rw [hee, hm, hrd, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128),
      ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), ← abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), sub_mul,
      div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 128 ≠ 0), abs_sub_comm]
    exact h
  have hser : ∑ k ∈ Finset.range gK, (cSeq a 1 m k).1 * (ζ - a) ^ k =
      (∑ k ∈ Finset.range gK, gj k a * (ζ - a) ^ k) +
        e * ∑ k ∈ Finset.range gK, d k * (ζ - a) ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : m = gj 0 a + e := by rw [hee]; ring
    rw [h1, (cSeq_add a (gj 0 a) e k).1, cSeq_gj ha, show e = e * 1 by ring,
      (cSeq_smul a e 1 k).1, hd]
    ring
  have hhom : ∑ k ∈ Finset.range gK, (cSeq a 0 rd k).1 * (ζ - a) ^ k =
      rd * ∑ k ∈ Finset.range gK, d k * (ζ - a) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show rd = rd * 1 by ring, (cSeq_smul a rd 1 k).1, hd]
    ring
  rw [hser, Nat.cast_add]
  set H := ∑ k ∈ Finset.range gK, d k * (ζ - a) ^ k with hH
  have k1 := gj_taylor hζ hlt gK
  have k2 : |e * H| * 2 ^ 128 ≤
      ((gSeries false z0 (z - z0) ⟨g0.rad, 0⟩ gK).absHi : ℝ) := by
    have h := abs_le_absHi_nat he
    rw [hhom] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hem.trans (le_abs_self _)) (abs_nonneg _)
  have k3 : (a - ζ) ^ gK * (ζ ^ (gK + 1))⁻¹ * 2 ^ 128 ≤ (rem.absHi : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (abs_le_absHi_nat hremm)
  set S := ∑ k ∈ Finset.range gK, gj k a * (ζ - a) ^ k with hS
  have hsplit : |gj 0 ζ - (S + e * H)| ≤ |gj 0 ζ - S| + |e * H| := by
    rw [← sub_sub]; exact abs_sub _ _
  refine (mul_le_mul_of_nonneg_right hsplit (by positivity)).trans ?_
  rw [add_mul, add_comm]
  exact add_le_add k2 ((mul_le_mul_of_nonneg_right k1 (by positivity)).trans k3)

lemma mem_gMarch (f : ℕ) (z0 g0 z r : RB) {a ζ : ℝ} (hz0 : z0.Mem a) (hz : z.Mem ζ)
    (hg : g0.Mem (gj 0 a)) (h : gMarch f z0 g0 z = some r) : r.Mem (gj 0 ζ) := by
  induction f generalizing z0 g0 a with
  | zero => simp [gMarch] at h
  | succ f ih =>
    rw [gMarch] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨p0, p1⟩, hle⟩ := hc
        set z1 : RB := ⟨max ((3 * z0.mid) / 4) (z0.mid - 6 * unit), 0⟩ with hz1
        have hz1m : z1.Mem ((z1.mid : ℝ) / 2 ^ 128) := mem_exact z1.mid
        exact ih z1 _ hz1m (mem_gDown hz0 hz1m p0 p1 hle hg) h
      · exact absurd h (by simp)
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨p0, p1⟩, hle⟩ := hc
        rw [← Option.some.inj h]
        exact mem_gDown hz0 hz p0 p1 hle hg
      · exact absurd h (by simp)

lemma mem_gAt (z r : RB) {ζ : ℝ} (hz : z.Mem ζ) (h : gAt z = some r) : r.Mem (gj 0 ζ) := by
  unfold gAt at h
  dsimp only at h
  set Z : ℕ := (z.hi / unit).toNat + 81 with hZ
  have hZ0 : 0 < Z := by omega
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ0
  refine mem_gMarch 200 _ _ z r (a := (Z : ℝ)) ?_ hz ?_ h
  · simpa using RB.mem_ofInt (Z : ℤ)
  -- `0 ≤ G(Z) ≤ 1/Z`
  have h0 : 0 ≤ gj 0 (Z : ℝ) := by
    unfold gj
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact Gint_nonneg _ _
  have h1 : gj 0 (Z : ℝ) ≤ (Z : ℝ)⁻¹ := by
    have h := abs_gj_le 0 hZr
    rw [zero_add, pow_one] at h
    exact (le_abs_self _).trans h
  unfold RB.Mem
  dsimp only
  set m : ℕ := (unit / (2 * Z : ℕ)).toNat with hm
  have hu : unit = 2 ^ 128 := by decide
  have hmz : (unit / (2 * Z : ℕ) : ℤ) = (m : ℤ) := by
    rw [hm, Int.toNat_of_nonneg]
    exact Int.ediv_nonneg (by decide) (by positivity)
  have hmn : m = 2 ^ 128 / (2 * Z) := by
    have h2 : (m : ℤ) = ((2 ^ 128 / (2 * Z) : ℕ) : ℤ) := by
      rw [← hmz, hu]; push_cast; rfl
    exact_mod_cast h2
  have hlo : (m : ℝ) * (2 * Z) ≤ 2 ^ 128 := by
    have h2 : m * (2 * Z) ≤ 2 ^ 128 := by rw [hmn]; exact Nat.div_mul_le_self _ _
    exact_mod_cast h2
  have hhi : (2 : ℝ) ^ 128 ≤ (m + 1) * (2 * Z) := by
    have h2 : 2 ^ 128 < (m + 1) * (2 * Z) := by
      rw [hmn, mul_comm (_ + 1) (2 * Z)]
      exact Nat.lt_mul_div_succ _ (by omega)
    exact_mod_cast h2.le
  rw [hmz, Int.cast_natCast, abs_le, Nat.cast_add, Nat.cast_ofNat]
  have h2 : gj 0 (Z : ℝ) * Z ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 hZr.le
    rwa [inv_mul_cancel₀ hZr.ne'] at h
  have h3 : gj 0 (Z : ℝ) * 2 ^ 128 * Z ≤ 2 ^ 128 := by
    have h := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
    linarith [h]
  have h4 : gj 0 (Z : ℝ) * 2 ^ 128 ≤ 2 * m + 2 := by
    refine le_of_mul_le_mul_right ?_ hZr
    linarith [h3, hhi]
  have h5 : 0 ≤ gj 0 (Z : ℝ) * 2 ^ 128 := mul_nonneg h0 (by positivity)
  constructor <;> linarith

end SQC
