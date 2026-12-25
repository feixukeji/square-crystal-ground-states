import SQ.B.Jets
import SQ.Num.Cells
import SQ.Check.ProbB

/-!
# Soundness of the target coefficients of theorem B
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ

/-! ### The scaled integrals `g_m = e^{πy} I_m` -/

noncomputable def gm (m : ℤ) (y κ : ℝ) : ℝ := Real.exp (π * y) * Iint m y κ

lemma gm_nonneg (m : ℤ) (y κ : ℝ) : 0 ≤ gm m y κ :=
  mul_nonneg (Real.exp_pos _).le (Iint_nonneg _ _ _)

lemma Iint_eq_gm (m : ℤ) (y κ : ℝ) : Iint m y κ = Real.exp (-(π * y)) * gm m y κ := by
  unfold gm
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma gm_neg_nat (n : ℕ) (y : ℝ) : gm (-(n : ℤ)) y 0 = Gh n (π * y) := by
  unfold gm Gh
  have e : π * y / π = y := by have := Real.pi_pos.ne'; field_simp
  rw [e]

lemma gm_succ (m : ℤ) {y κ : ℝ} (hy : 0 < y) (hκ : 0 ≤ κ) :
    gm (m + 1) y κ =
      (((m : ℝ) + 1 / 2) * gm m y κ + π * κ * gm (m - 1) y κ + Real.exp (-(π * κ))) / (π * y) := by
  have h := Iint_rec m hy hκ
  have hπy : π * y ≠ 0 := (mul_pos Real.pi_pos hy).ne'
  rw [eq_div_iff hπy]
  have e : Real.exp (π * y) * Real.exp (-π * y - π * κ) = Real.exp (-(π * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h' := congrArg (fun t => Real.exp (π * y) * t) h
  simp only [mul_neg, e] at h'
  unfold gm
  linear_combination -h'

/-- decreasing in `y` -/
lemma gm_anti (m : ℤ) {y y' κ : ℝ} (hy : 0 < y) (h : y ≤ y') (hκ : 0 ≤ κ) :
    gm m y' κ ≤ gm m y κ := by
  unfold gm Iint
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_Ig m (hy.trans_le h) hκ).const_mul _)
    ((integrable_Ig m hy hκ).const_mul _) measurableSet_Ioi (fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  unfold Ig
  have e : ∀ z : ℝ, Real.exp (π * z) * (u ^ ((m : ℝ) - 1 / 2) * Real.exp (-π * z * u - π * κ / u)) =
      u ^ ((m : ℝ) - 1 / 2) * Real.exp (-(π * z * (u - 1)) - π * κ / u) := by
    intro z
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [e, e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hu0.le _)
  have : π * y * (u - 1) ≤ π * y' * (u - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h Real.pi_pos.le) (by linarith)
  linarith

/-! ### Evaluators -/

lemma aget_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : aget (a.push x) a.size = x := by
  unfold aget
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

lemma aget_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : ℕ} (hi : i < a.size) :
    aget (a.push x) i = aget a i := by
  unfold aget
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

/-- an array built by pushing values computed from earlier entries -/
lemma mem_push_rec (f : ℕ → Array RB → RB) (x0 : RB) (v : ℕ → ℝ) (N : ℕ)
    (h0 : x0.Mem (v 0))
    (hstep : ∀ n, n < N → ∀ a : Array RB, a.size = n + 1 →
      (∀ i ≤ n, (aget a i).Mem (v i)) → (f n a).Mem (v (n + 1))) :
    ∀ n ≤ N, (iterFn (#[x0] : Array RB) (fun n a => a.push (f n a)) n).size = n + 1 ∧
      ∀ i ≤ n, (aget (iterFn (#[x0] : Array RB) (fun n a => a.push (f n a)) n) i).Mem (v i) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, fun i hi => ?_⟩
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    exact h0
  | succ n ih =>
    intro hn
    obtain ⟨hs, hm⟩ := ih (by omega)
    set a := iterFn (#[x0] : Array RB) (fun n a => a.push (f n a)) n with ha
    have e : iterFn (#[x0] : Array RB) (fun n a => a.push (f n a)) (n + 1) = a.push (f n a) := rfl
    rw [e]
    refine ⟨by rw [Array.size_push, hs], fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [aget_push_lt _ _ (by omega)]
      exact hm i (by omega)
    · have hi' : i = n + 1 := by omega
      rw [hi', show n + 1 = a.size from hs.symm, aget_push_eq, hs]
      exact hstep n (by omega) a hs hm

lemma mem_ofInt_one : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1

def gStepG (z g : RB) (n : ℕ) : RB := ((RB.ofInt 1 - z * g).mulInt 2).divNat (2 * n + 1)

lemma mem_gStepG {z g : RB} {ζ : ℝ} (hζ : 0 < ζ) (hz : z.Mem ζ) {n : ℕ} (hg : g.Mem (Gh n ζ)) :
    (gStepG z g n).Mem (Gh (n + 1) ζ) := by
  have h1 := RB.mem_sub mem_ofInt_one (RB.mem_mul hz hg)
  have h2 := RB.mem_divNat (k := 2 * n + 1) (by omega) (RB.mem_mulInt 2 h1)
  have e : ((2 : ℤ) : ℝ) * (1 - ζ * Gh n ζ) / ((2 * n + 1 : ℕ) : ℝ) = Gh (n + 1) ζ := by
    rw [Gh_succ n hζ]
    have : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [e] at h2
  exact h2

lemma gSeq_eq (z g0 : RB) (N : ℕ) : gSeq z g0 N =
    iterFn (#[g0] : Array RB) (fun n a => a.push (gStepG z (aget a n) n)) (N - 1) := rfl

lemma mem_gSeq {z g0 : RB} {ζ : ℝ} (hζ : 0 < ζ) (hz : z.Mem ζ) (hg : g0.Mem (Gh 0 ζ)) (N n : ℕ)
    (hn : n ≤ N - 1) : (aget (gSeq z g0 N) n).Mem (Gh n ζ) := by
  have h := mem_push_rec (fun n a => gStepG z (aget a n) n) g0 (fun n => Gh n ζ) (N - 1) hg
    (fun k _ a _ hm => mem_gStepG hζ hz (hm k le_rfl))
  rw [gSeq_eq]
  exact (h (N - 1) le_rfl).2 n hn

lemma mem_g0Of (o : Option RB) {v : ℝ} (hsome : ∀ g, o = some g → g.Mem v) (hv : |v| ≤ 4096) :
    (g0Of o).Mem v := by
  cases o with
  | some g => exact hsome g rfl
  | none =>
    show (⟨0, 2 ^ 200⟩ : RB).Mem v
    unfold RB.Mem
    dsimp only
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128),
      Nat.cast_pow, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
    have e : (4096 : ℝ) = 2 ^ 12 := by norm_num
    rw [e, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)

lemma mem_g0B {y : RB} {η : ℝ} (hη : 1 / 4096 ≤ η) (hy : y.Mem η) : (g0B y).Mem (Gh 0 (π * η)) := by
  have hz := RB.mem_mul mem_piR hy
  have hη0 : 0 < η := lt_of_lt_of_le (by norm_num) hη
  have hz0 : 0 < π * η := mul_pos Real.pi_pos hη0
  refine mem_g0Of _ (fun g hg => ?_) ?_
  · rw [Gh_zero]
    exact mem_gAt _ _ hz hg
  · rw [Gh_zero]
    refine (abs_gj_le 0 hz0).trans ?_
    rw [zero_add, pow_one]
    refine inv_le_of_inv_le₀ (by norm_num) ?_
    have h3 := mul_le_mul Real.pi_gt_three.le hη (by norm_num) Real.pi_pos.le
    linarith

lemma mem_powDiv {t : RB} {τ : ℝ} (ht : t.Mem τ) (K n : ℕ) (hn : n ≤ K) :
    (aget (powDiv t K) n).Mem (τ ^ n / n.factorial) := by
  have h := mem_push_rec (fun n a => (aget a n * t).divNat (n + 1)) (RB.ofInt 1)
    (fun n => τ ^ n / n.factorial) K (by simpa using mem_ofInt_one)
    (fun k _ a _ hm => by
      have h2 := RB.mem_divNat (Nat.succ_pos k) (RB.mem_mul (hm k le_rfl) ht)
      refine cast (congrArg _ ?_) h2
      have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
      field_simp)
  exact (h K le_rfl).2 n hn

lemma mem_eUp {j : ℕ} {gj r : RB} {t : Array RB} {K : ℕ} {η ρ : ℝ} (hη : 0 < η)
    (hg : gj.Mem (gm j η 0)) (hr : r.Mem (ρ / η))
    (ht : ∀ k < K, (aget t k).Mem ((π * ρ) ^ k / k.factorial)) (k : ℕ) (hk : k < K) :
    (aget (eUp j gj r t K) k).Mem (gm (k + j) η 0 * ((π * ρ) ^ k / k.factorial)) := by
  have h := mem_push_rec (fun k a =>
      ((aget a k * RB.ofFrac (2 * (k + j) + 1 : Nat) (2 * (k + 1))) + (aget t k).divNat (k + 1)) * r)
    gj (fun k => gm (k + j) η 0 * ((π * ρ) ^ k / k.factorial)) (K - 1)
    (by simpa using hg)
    (fun n hn a _ hm => by
      have h1 := RB.mem_ofFrac ((2 * (n + j) + 1 : ℕ) : ℤ) (q := 2 * (n + 1)) (by omega)
      have h2 := RB.mem_add (RB.mem_mul (hm n le_rfl) h1)
        (RB.mem_divNat (Nat.succ_pos n) (ht n (by omega)))
      have h3 := RB.mem_mul h2 hr
      refine cast (congrArg _ ?_) h3
      have e : (((n + 1 : ℕ) : ℤ) + (j : ℤ)) = ((n : ℤ) + j) + 1 := by push_cast; ring
      have hπ := Real.pi_pos.ne'
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [e, gm_succ _ hη le_rfl]
      simp only [mul_zero, zero_mul, add_zero, neg_zero, Real.exp_zero]
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
      push_cast
      field_simp
      try ring)
  exact (h (K - 1) le_rfl).2 k (by omega)

lemma mem_hUp {g0 gm1 c ec r pr : RB} {t : Array RB} {K : ℕ} {y κ ρ : ℝ} (hy : 0 < y)
    (hκ : 0 ≤ κ) (h0 : g0.Mem (gm 0 y κ)) (h1 : gm1.Mem (gm (-1) y κ)) (hc : c.Mem (π * κ))
    (hec : ec.Mem (Real.exp (-(π * κ)))) (hr : r.Mem (ρ / y)) (hpr : pr.Mem (π * ρ))
    (ht : ∀ k < K, (aget t k).Mem ((π * ρ) ^ k / k.factorial)) (m : ℕ) (hm : m < K) :
    (aget (hUp g0 gm1 c ec r pr t K) m).Mem (gm m y κ * ((π * ρ) ^ m / m.factorial)) := by
  have h := mem_push_rec (fun m a =>
      (if m = 0 then (aget a 0).divNat 2 + c * gm1 + ec
        else aget a m * RB.ofFrac (2 * m + 1 : Nat) (2 * (m + 1)) +
          (c * pr * aget a (m - 1)).divNat (m * (m + 1)) + (ec * aget t m).divNat (m + 1)) * r)
    g0 (fun m => gm m y κ * ((π * ρ) ^ m / m.factorial)) (K - 1) (by simpa using h0)
    (fun n hn a _ hmem => by
      have hπ := Real.pi_pos.ne'
      have hy0 := hy.ne'
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [if_pos rfl]
        have a0 := hmem 0 le_rfl
        simp only [Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          mul_one] at a0
        have h2 := RB.mem_add (RB.mem_add (RB.mem_divNat two_pos a0) (RB.mem_mul hc h1)) hec
        refine cast (congrArg _ ?_) (RB.mem_mul h2 hr)
        rw [zero_add, show ((1 : ℕ) : ℤ) = 0 + 1 by norm_num, gm_succ 0 hy hκ, pow_one,
          Nat.factorial_one, Nat.cast_one, div_one, zero_sub, Int.cast_zero, zero_add]
        push_cast
        field_simp
      · rw [if_neg h.ne']
        have a1 := hmem n le_rfl
        have a2 := hmem (n - 1) (by omega)
        have q := RB.mem_ofFrac ((2 * n + 1 : ℕ) : ℤ) (q := 2 * (n + 1)) (by omega)
        have h2 := RB.mem_add (RB.mem_add (RB.mem_mul a1 q)
          (RB.mem_divNat (Nat.mul_pos h (Nat.succ_pos n)) (RB.mem_mul (RB.mem_mul hc hpr) a2)))
          (RB.mem_divNat (Nat.succ_pos n) (RB.mem_mul hec (ht n (by omega))))
        refine cast (congrArg _ ?_) (RB.mem_mul h2 hr)
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have e1 : ((k + 1 + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        have e2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        rw [e1, gm_succ _ hy hκ, e2, Nat.factorial_succ (k + 1), Nat.factorial_succ k,
          pow_succ _ (k + 1), pow_succ _ k]
        push_cast
        field_simp
        try ring)
  exact (h (K - 1) le_rfl).2 m (by omega)

lemma mem_gNegC {c : RB} {gs : Array RB} {p : ℕ} {y κ : ℝ} (hy : 0 < y) (hκ : 0 ≤ κ)
    (hc : c.Mem (π * κ)) (hgs : ∀ n ≤ nS + p, (aget gs n).Mem (Gh n (π * y))) :
    (gNegC c gs p).Mem (gm (-(p : ℤ)) y κ) := by
  set q : ℝ := π * κ with hq
  have hq0 : 0 ≤ q := mul_nonneg Real.pi_pos.le hκ
  unfold gNegC
  dsimp only
  set step : ℕ → RB × RB → RB × RB := fun n x =>
    (x.1 + x.2 * aget gs (n + p), (x.2 * (-c)).divNat (n + 1)) with hstep
  have key : ∀ N ≤ nS, (iterFn (RB.zero, RB.ofInt 1) step N).1.Mem
        (∑ n ∈ Finset.range N, (-q) ^ n / n.factorial * Gh (n + p) (π * y)) ∧
      (iterFn (RB.zero, RB.ofInt 1) step N).2.Mem ((-q) ^ N / N.factorial) := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨by rw [Finset.sum_range_zero]; exact RB.mem_zero, ?_⟩
      show (RB.ofInt 1).Mem ((-q) ^ 0 / ((0 : ℕ).factorial : ℝ))
      simpa using mem_ofInt_one
    | succ N ih =>
      intro hN
      obtain ⟨i1, i2⟩ := ih (by omega)
      set x := iterFn (RB.zero, RB.ofInt 1) step N with hx
      have e : iterFn (RB.zero, RB.ofInt 1) step (N + 1) = step N x := rfl
      rw [e]
      constructor
      · show (x.1 + x.2 * aget gs (N + p)).Mem _
        rw [Finset.sum_range_succ]
        exact RB.mem_add i1 (RB.mem_mul i2 (hgs (N + p) (by omega)))
      · show ((x.2 * (-c)).divNat (N + 1)).Mem _
        have h := RB.mem_divNat (Nat.succ_pos N) (RB.mem_mul i2 (RB.mem_neg hc))
        refine cast (congrArg _ ?_) h
        have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
        rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
        field_simp
  obtain ⟨k1, k2⟩ := key nS le_rfl
  refine RB.mem_widen _ k1 ?_
  have hlast := RB.mem_mul k2 (hgs (nS + p) le_rfl)
  have habs := abs_le_absHi_nat hlast
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) habs
  -- the truncation error of the exponential series
  have hy' : π * y / π = y := by have := Real.pi_pos.ne'; field_simp
  have hGh : ∀ n, Gh n (π * y) = Real.exp (π * y) * Iint (-(n : ℤ)) y 0 := by
    intro n; unfold Gh; rw [hy']
  have hmain : |Iint (-(p : ℤ)) y κ -
      ∑ n ∈ Finset.range nS, (-q) ^ n / n.factorial * Iint (-((n + p : ℕ) : ℤ)) y 0| ≤
      q ^ nS / nS.factorial * Iint (-((nS + p : ℕ) : ℤ)) y 0 := by
    have hint : ∀ n : ℕ, IntegrableOn
        (fun u => (-q) ^ n / n.factorial * Ig (-((n + p : ℕ) : ℤ)) y 0 u) (Ioi 1) :=
      fun n => (integrable_Ig _ hy le_rfl).const_mul _
    have hsum : ∑ n ∈ Finset.range nS, (-q) ^ n / n.factorial * Iint (-((n + p : ℕ) : ℤ)) y 0 =
        ∫ u in Ioi (1 : ℝ), ∑ n ∈ Finset.range nS,
          (-q) ^ n / n.factorial * Ig (-((n + p : ℕ) : ℤ)) y 0 u := by
      rw [integral_finsetSum _ (fun n _ => hint n)]
      exact Finset.sum_congr rfl (fun n _ => by rw [integral_const_mul]; rfl)
    rw [hsum]
    unfold Iint
    rw [← integral_sub (integrable_Ig _ hy hκ) (integrable_finsetSum _ (fun n _ => hint n)),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_Ig _ hy le_rfl).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hpow : ∀ n : ℕ, u ^ (((-((n + p : ℕ) : ℤ) : ℤ) : ℝ) - 1 / 2) =
        u ^ (((-(p : ℤ) : ℤ) : ℝ) - 1 / 2) * (u⁻¹) ^ n := by
      intro n
      rw [show (((-((n + p : ℕ) : ℤ) : ℤ) : ℝ) - 1 / 2) =
          (((-(p : ℤ) : ℤ) : ℝ) - 1 / 2) - (n : ℝ) by push_cast; ring,
        Real.rpow_sub hu0, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    set A : ℝ := u ^ (((-(p : ℤ) : ℤ) : ℝ) - 1 / 2) * Real.exp (-π * y * u) with hA
    have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
    have e0 : ∀ m : ℤ, Ig m y 0 u = u ^ ((m : ℝ) - 1 / 2) * Real.exp (-π * y * u) := by
      intro m; unfold Ig; rw [mul_zero, zero_div, sub_zero]
    have e1 : Ig (-(p : ℤ)) y κ u = A * Real.exp (-(q / u)) := by
      unfold Ig
      rw [hA, mul_assoc (u ^ (((-(p : ℤ) : ℤ) : ℝ) - 1 / 2)), ← Real.exp_add, hq]
      congr 2
    have e2 : ∑ n ∈ Finset.range nS, (-q) ^ n / n.factorial * Ig (-((n + p : ℕ) : ℤ)) y 0 u =
        A * ∑ n ∈ Finset.range nS, (-(q / u)) ^ n / n.factorial := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [e0, hpow, hA, ← neg_div, div_pow, inv_pow]
      ring
    have e3 : q ^ nS / nS.factorial * Ig (-((nS + p : ℕ) : ℤ)) y 0 u =
        A * ((q / u) ^ nS / nS.factorial) := by
      rw [e0, hpow, hA, div_pow, inv_pow]
      ring
    rw [e1, e2, e3, ← mul_sub, norm_mul, Real.norm_of_nonneg hA0, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_sum_neg nS (q / u) (div_nonneg hq0 hu0.le)) hA0
  have hE := Real.exp_pos (π * y)
  have e1 : gm (-(p : ℤ)) y κ - ∑ n ∈ Finset.range nS, (-q) ^ n / n.factorial * Gh (n + p) (π * y) =
      Real.exp (π * y) * (Iint (-(p : ℤ)) y κ -
        ∑ n ∈ Finset.range nS, (-q) ^ n / n.factorial * Iint (-((n + p : ℕ) : ℤ)) y 0) := by
    rw [mul_sub, Finset.mul_sum]
    unfold gm
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by rw [hGh]; ring)
  have e2 : |(-q) ^ nS / nS.factorial * Gh (nS + p) (π * y)| =
      Real.exp (π * y) * (q ^ nS / nS.factorial * Iint (-((nS + p : ℕ) : ℤ)) y 0) := by
    rw [hGh, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hq0, Nat.abs_cast,
      abs_of_nonneg (mul_nonneg hE.le (Iint_nonneg _ _ _))]
    ring
  rw [e1, e2, abs_mul, abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left hmain hE.le

lemma mem_cauchyEx {ex f : Array RB} {K : ℕ} {E F : ℕ → ℝ} (he : ∀ i < K, (aget ex i).Mem (E i))
    (hf : ∀ i < K, (aget f i).Mem (F i)) (k : ℕ) (hk : k < K) :
    (aget (cauchyEx ex f K) k).Mem (∑ i ∈ Finset.range (k + 1), E i * F (k - i)) := by
  unfold cauchyEx
  rw [aget_memo _ hk]
  have key : ∀ n ≤ k + 1, (iterFn RB.zero (fun i s => s + aget ex i * aget f (k - i)) n).Mem
      (∑ i ∈ Finset.range n, E i * F (k - i)) := by
    intro n
    induction n with
    | zero => intro _; rw [Finset.sum_range_zero]; exact RB.mem_zero
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      exact RB.mem_add (ih (by omega))
        (RB.mem_mul (he n (by omega)) (hf (k - n) (by omega)))
  exact key (k + 1) le_rfl

lemma mem_sgnPow {x : RB} {v : ℝ} (n : ℕ) (h : x.Mem v) : (sgnPow n x).Mem ((-1) ^ n * v) := by
  unfold sgnPow
  split
  · rename_i hn
    rw [(Nat.even_iff.mpr hn).neg_one_pow, one_mul]; exact h
  · rename_i hn
    have : Odd n := Nat.odd_iff.mpr (by omega)
    rw [this.neg_one_pow, neg_one_mul]
    exact RB.mem_neg h

lemma factorial'_eq : ∀ n, wCo.Nat.factorial' n = n.factorial
  | 0 => rfl
  | n + 1 => by
    show (n + 1) * wCo.Nat.factorial' n = _
    rw [factorial'_eq n, Nat.factorial_succ]

/-- the coefficient of order `j` of `W` -/
lemma mem_wCo {c : CellB} {hc gneg : Array RB} {wj : RB} {j k K : ℕ} {y κ ρ W : ℝ}
    (ht : ∀ n ≤ K, (aget c.t n).Mem ((π * ρ) ^ n / n.factorial))
    (hh : ∀ m < K, (aget hc m).Mem (gm m y κ * ((π * ρ) ^ m / m.factorial)))
    (hg : ∀ p, p ≤ j → (aget gneg p).Mem (gm (-(p : ℤ)) y κ))
    (hw : wj.Mem W) (hk : k < K) :
    (wCo c hc gneg wj j k).Mem
      ((-1) ^ (k + j) * (gm ((k : ℤ) - j) y κ * ((π * ρ) ^ k / k.factorial) * W)) := by
  unfold wCo
  dsimp only
  refine mem_sgnPow _ (RB.mem_mul ?_ hw)
  split
  · rename_i h
    have h1 := RB.mem_mul (hh (k - j) (by omega)) (ht j (by omega))
    have h2 := RB.mem_divNat (k := wCo.Nat.factorial' k)
      (by rw [factorial'_eq]; exact Nat.factorial_pos k)
      (RB.mem_mulInt ((wCo.Nat.factorial' j * wCo.Nat.factorial' (k - j) : ℕ) : ℤ) h1)
    refine cast (congrArg _ ?_) h2
    rw [factorial'_eq, factorial'_eq, factorial'_eq]
    have e : (((k - j : ℕ)) : ℤ) = (k : ℤ) - j := by omega
    have f1 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have f2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have f3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have ep : (π * ρ) ^ k = (π * ρ) ^ (k - j) * (π * ρ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, ep, Int.cast_natCast, Nat.cast_mul]
    field_simp
  · rename_i h
    have h1 := RB.mem_mul (hg (j - k) (by omega)) (ht k (by omega))
    refine cast (congrArg _ ?_) h1
    have e : -((j - k : ℕ) : ℤ) = (k : ℤ) - j := by omega
    rw [e]

end SQC
