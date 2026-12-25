import SQ.Num.Cells

/-!
# Soundness of the cell checkers
-/

open Set

namespace SQC

/-- Taylor's theorem with a remainder bound, in the scaled variable `x = c + ρσ`.
(From `lennard-jones-crystallization/anc/lean/LJ/Num/Jets.lean`.) -/
theorem taylor_bound {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ B : ℝ} (hρ : 0 < ρ) (K : ℕ)
    (hB : ∀ x ∈ Icc (c - ρ) (c + ρ), |F K x| * ρ ^ K ≤ B) {σ : ℝ} (hσ : |σ| ≤ 1) :
    |F 0 (c + ρ * σ) - ∑ k ∈ Finset.range K, F k c * ρ ^ k * σ ^ k| ≤ B * |σ| ^ K := by
  induction K generalizing F B σ with
  | zero =>
    have hx : c + ρ * σ ∈ Icc (c - ρ) (c + ρ) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hσ
      constructor <;> nlinarith
    simpa using hB _ hx
  | succ K ih =>
    set G : ℕ → ℝ → ℝ := fun k x => (k + 1) * F (k + 1) x with hG
    set B' : ℝ := (K + 1) * B / ρ with hB'
    have hGB : ∀ x ∈ Icc (c - ρ) (c + ρ), |G K x| * ρ ^ K ≤ B' := by
      intro x hx
      have h := hB x hx
      rw [hB', hG]
      dsimp only
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1), le_div_iff₀ hρ,
        mul_assoc, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hIH : ∀ τ : ℝ, |τ| ≤ 1 →
        |G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k| ≤ B' * |τ| ^ K :=
      fun τ hτ => ih hF.shift hGB hτ
    set R : ℝ → ℝ := fun τ => F 0 (c + ρ * τ) -
      ∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * τ ^ k with hR
    have hR0 : R 0 = 0 := by
      rw [hR]; dsimp only
      rw [Finset.sum_range_succ']
      simp
    have hRd : ∀ τ : ℝ, HasDerivAt R
        (ρ * (G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k)) τ := by
      intro τ
      have hA : HasDerivAt (fun τ => F 0 (c + ρ * τ)) (((0 : ℕ) + 1) * F 1 (c + ρ * τ) * ρ) τ := by
        have hin : HasDerivAt (fun τ => c + ρ * τ) ρ τ := by
          have := ((hasDerivAt_id τ).const_mul ρ).const_add c
          simpa using this
        exact (hF 0 _).comp τ hin
      have hS : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * τ ^ k)
          (∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * ((k : ℝ) * τ ^ (k - 1))) τ :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k τ).const_mul _
      refine (hA.sub hS).congr_deriv ?_
      rw [Finset.sum_range_succ' (fun k => F k c * ρ ^ k * ((k : ℝ) * τ ^ (k - 1))) K]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel]
      have e : ∑ k ∈ Finset.range K, F (k + 1) c * ρ ^ (k + 1) * (((k : ℝ) + 1) * τ ^ k) =
          ρ * ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hG]; dsimp only; rw [pow_succ]; ring
      rw [e, hG]
      simp only [Nat.cast_zero, zero_add, one_mul]
      ring
    have hRb : ∀ τ : ℝ, |τ| ≤ 1 →
        |ρ * (G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k)| ≤
          (K + 1) * B * |τ| ^ K := by
      intro τ hτ
      rw [abs_mul, abs_of_pos hρ]
      refine (mul_le_mul_of_nonneg_left (hIH τ hτ) hρ.le).trans (le_of_eq ?_)
      rw [hB']; field_simp
    have bound_from_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ t, HasDerivAt f (f' t) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ (K + 1) * B * t ^ K) →
        ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ B * t ^ (K + 1) := by
      intro f f' h0 hd hb t ht
      have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f')
        (a := 0) (b := 1) (B := fun t => B * t ^ (K + 1)) (B' := fun t => (K + 1) * B * t ^ K)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt)
        (by simp [h0])
        (fun s => by
          have := (hasDerivAt_pow (K + 1) s).const_mul B
          refine this.congr_deriv ?_
          rw [Nat.add_sub_cancel]; push_cast; ring)
        (fun s hs => by simpa only [Real.norm_eq_abs] using hb s (Ico_subset_Icc_self hs))
      simpa only [Real.norm_eq_abs] using h ht
    change |R σ| ≤ B * |σ| ^ (K + 1)
    rcases le_total 0 σ with hs | hs
    · have h1 : σ ≤ 1 := (le_abs_self σ).trans hσ
      have habs : ∀ t ∈ Icc (0 : ℝ) 1, |t| = t := fun t ht => abs_of_nonneg ht.1
      have h := bound_from_deriv R _ hR0 hRd
        (fun t ht => by
          have := hRb t (by rw [habs t ht]; exact ht.2)
          rwa [habs t ht] at this) σ ⟨hs, h1⟩
      rwa [abs_of_nonneg hs]
    · have h1 : -σ ≤ 1 := (neg_le_abs σ).trans hσ
      have habs : ∀ t ∈ Icc (0 : ℝ) 1, |-t| = t := fun t ht => by
        rw [abs_neg, abs_of_nonneg ht.1]
      have h := bound_from_deriv (fun t => R (-t))
        (fun t => -(ρ * (G 0 (c + ρ * -t) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * (-t) ^ k)))
        (by simpa using hR0)
        (fun t => by
          have h2 := (hRd (-t)).comp t (hasDerivAt_neg t)
          exact h2.congr_deriv (by ring))
        (fun t ht => by
          have := hRb (-t) (by rw [habs t ht]; exact ht.2)
          rw [abs_neg]
          rwa [habs t ht] at this) (-σ) ⟨by linarith, h1⟩
      rw [neg_neg] at h
      rwa [abs_of_nonpos hs]

/-! ### Cells -/

/-- the evaluator `f` encloses the jet `F` on all admissible cells -/
structure JfOk (lo0 : ℕ) (f : Jf) (F : ℕ → ℝ → ℝ) : Prop where
  isJet : IsJet F
  coeff : ∀ cn rn, cellOk cn rn = true → lo0 ≤ cn - rn → ∀ i < KT,
    (aget (f cn rn).1 i).Mem (F i (cn / 4096) * (rn / 4096 : ℝ) ^ i)
  rem : ∀ cn rn, cellOk cn rn = true → lo0 ≤ cn - rn →
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096),
      |F KT y| * (rn / 4096 : ℝ) ^ KT * 2 ^ 128 ≤ ((f cn rn).2 : ℝ)

variable {lo0 : ℕ} {f : Jf} {F : ℕ → ℝ → ℝ}

lemma cellOk_spec {cn rn : ℕ} (h : cellOk cn rn = true) :
    0 < rn ∧ rn ≤ cn ∧ rn ≤ 4096 ∧ cn + rn ≤ 1048575 := by
  unfold cellOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma lo_le' {a : RB} {x : ℝ} (h : a.Mem x) : ((a.lo : ℤ) : ℝ) ≤ x * 2 ^ 128 := RB.lo_le h

/-- the Taylor polynomial and the remainder, in units -/
lemma taylor_units (h : JfOk lo0 f F) {cn rn : ℕ} (hc : cellOk cn rn = true)
    (hlo : lo0 ≤ cn - rn) {σ : ℝ} (hσ : |σ| ≤ 1) :
    |F 0 (cn / 4096 + rn / 4096 * σ) * 2 ^ 128 -
      ∑ k ∈ Finset.range KT, F k (cn / 4096) * (rn / 4096 : ℝ) ^ k * 2 ^ 128 * σ ^ k| ≤
      ((f cn rn).2 : ℝ) * |σ| ^ KT := by
  obtain ⟨h0, -, -, -⟩ := cellOk_spec hc
  have hρ : (0 : ℝ) < rn / 4096 := by
    have : (0 : ℝ) < rn := by exact_mod_cast h0
    positivity
  have ht := taylor_bound h.isJet (c := (cn : ℝ) / 4096) hρ KT
    (B := ((f cn rn).2 : ℝ) / 2 ^ 128) (fun x hx => by
      rw [le_div_iff₀ (by positivity)]
      exact h.rem cn rn hc hlo x hx) hσ
  have e : F 0 (cn / 4096 + rn / 4096 * σ) * 2 ^ 128 -
      ∑ k ∈ Finset.range KT, F k (cn / 4096) * (rn / 4096 : ℝ) ^ k * 2 ^ 128 * σ ^ k =
      (F 0 (cn / 4096 + rn / 4096 * σ) -
        ∑ k ∈ Finset.range KT, F k (cn / 4096) * (rn / 4096 : ℝ) ^ k * σ ^ k) * 2 ^ 128 := by
    rw [sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma abs_coeff_le (h : JfOk lo0 f F) {cn rn : ℕ} (hc : cellOk cn rn = true) (hlo : lo0 ≤ cn - rn)
    {k : ℕ} (hk : k < KT) :
    |F k (cn / 4096) * (rn / 4096 : ℝ) ^ k * 2 ^ 128| ≤ ((aget (f cn rn).1 k).absHi : ℝ) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
  exact abs_le_absHi_nat (h.coeff cn rn hc hlo k hk)

lemma valCheck_sound (h : JfOk lo0 f F) {cn rn : ℕ} (hv : valCheck f cn rn = true)
    (hlo : lo0 ≤ cn - rn) :
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096), 0 < F 0 y := by
  unfold valCheck at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hc, hv⟩ := hv
  obtain ⟨h0, -, -, -⟩ := cellOk_spec hc
  intro y hy
  have hρ : (0 : ℝ) < rn / 4096 := by
    have : (0 : ℝ) < rn := by exact_mod_cast h0
    positivity
  set c : ℝ := cn / 4096 with hcd
  set ρ : ℝ := rn / 4096 with hρd
  set σ := (y - c) / ρ with hσd
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hy' : y = c + ρ * σ := by rw [hσd]; field_simp; ring
  have ht := taylor_units h hc hlo hσ
  rw [← hcd, ← hρd, ← hy'] at ht
  set T : ℕ → ℝ := fun k => F k c * ρ ^ k * 2 ^ 128 with hT
  have hKT : KT = 23 + 1 := rfl
  have hsum : ∑ k ∈ Finset.range KT, F k c * ρ ^ k * 2 ^ 128 * σ ^ k =
      T 0 + ∑ k ∈ Finset.range 23, T (k + 1) * σ ^ (k + 1) := by
    rw [hKT, Finset.sum_range_succ', add_comm, pow_zero, mul_one]
    congr 1
    simp [hT]
  have h1 : |∑ k ∈ Finset.range 23, T (k + 1) * σ ^ (k + 1)| ≤
      (sumNat (fun k => (aget (f cn rn).1 (k + 1)).absHi) (KT - 1) : ℝ) := by
    rw [sumNat_eq, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    have hk' : k + 1 < KT := by have := Finset.mem_range.mp hk; rw [hKT]; omega
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)).trans
      (abs_coeff_le h hc hlo hk')
  have h2 := lo_le' (h.coeff cn rn hc hlo 0 (by decide))
  have h3 : ((f cn rn).2 : ℝ) * |σ| ^ KT ≤ ((f cn rn).2 : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)
  have h4 : (0 : ℝ) < (lbVal (f cn rn).1 (f cn rn).2 KT : ℝ) := by exact_mod_cast hv
  unfold lbVal at h4
  rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h4
  have h5 : 0 < F 0 y * 2 ^ 128 := by
    have hT0 : F 0 c * ρ ^ 0 * 2 ^ 128 = T 0 := rfl
    rw [hT0] at h2
    have ha := (abs_le.mp ht).1
    rw [hsum] at ha
    have hb := (abs_le.mp h1).1
    linarith
  exact pos_of_mul_pos_left h5 (by positivity)

lemma nodeCheck_sound (h : JfOk lo0 f F) {cn rn : ℕ} (hv : nodeCheck f cn rn = true)
    (hlo : lo0 ≤ cn - rn) (h0 : F 0 (cn / 4096) = 0) (h1 : F 1 (cn / 4096) = 0) :
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096),
      0 ≤ F 0 y ∧ (F 0 y = 0 → y = cn / 4096) := by
  unfold nodeCheck at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hc, hv⟩ := hv
  obtain ⟨hr, -, -, -⟩ := cellOk_spec hc
  intro y hy
  have hρ : (0 : ℝ) < rn / 4096 := by
    have : (0 : ℝ) < rn := by exact_mod_cast hr
    positivity
  set c : ℝ := cn / 4096 with hcd
  set ρ : ℝ := rn / 4096 with hρd
  set σ := (y - c) / ρ with hσd
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hy' : y = c + ρ * σ := by rw [hσd]; field_simp; ring
  have ht := taylor_units h hc hlo hσ
  rw [← hcd, ← hρd, ← hy'] at ht
  set T : ℕ → ℝ := fun k => F k c * ρ ^ k * 2 ^ 128 with hT
  have hKT : KT = 21 + 1 + 1 + 1 := rfl
  have T0 : T 0 = 0 := by rw [hT]; dsimp only; rw [h0]; ring
  have T1 : T 1 = 0 := by rw [hT]; dsimp only; rw [h1]; ring
  have hsum : ∑ k ∈ Finset.range KT, F k c * ρ ^ k * 2 ^ 128 * σ ^ k =
      T 2 * σ ^ 2 + ∑ k ∈ Finset.range 21, T (k + 3) * σ ^ (k + 3) := by
    have e : ∑ k ∈ Finset.range KT, F k c * ρ ^ k * 2 ^ 128 * σ ^ k =
        ∑ k ∈ Finset.range KT, T k * σ ^ k := rfl
    rw [e, hKT, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', T0, T1]
    ring
  have h2' : |∑ k ∈ Finset.range 21, T (k + 3) * σ ^ (k + 3)| ≤
      (sumNat (fun k => (aget (f cn rn).1 (k + 3)).absHi) (KT - 3) : ℝ) * σ ^ 2 := by
    rw [sumNat_eq, Nat.cast_sum, show KT - 3 = 21 from rfl, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    have hk' : k + 3 < KT := by have := Finset.mem_range.mp hk; rw [hKT]; omega
    have hs : |σ| ^ (k + 3) ≤ σ ^ 2 := by
      rw [← sq_abs σ]
      exact pow_le_pow_of_le_one (abs_nonneg _) hσ (by omega)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (abs_coeff_le h hc hlo hk') hs (by positivity) (Nat.cast_nonneg _)
  have h3 := lo_le' (h.coeff cn rn hc hlo 2 (by decide))
  have h4 : ((f cn rn).2 : ℝ) * |σ| ^ KT ≤ ((f cn rn).2 : ℝ) * σ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← sq_abs σ]
    exact pow_le_pow_of_le_one (abs_nonneg _) hσ (by decide)
  have h5 : (0 : ℝ) < (lbNode (f cn rn).1 (f cn rn).2 KT : ℝ) := by exact_mod_cast hv
  unfold lbNode at h5
  rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h5
  set L : ℝ := (((aget (f cn rn).1 2).lo : ℤ) : ℝ) -
    (sumNat (fun k => (aget (f cn rn).1 (k + 3)).absHi) (KT - 3) : ℝ) - ((f cn rn).2 : ℝ) with hL
  have key : L * σ ^ 2 ≤ F 0 y * 2 ^ 128 := by
    have hT2 : F 2 c * ρ ^ 2 * 2 ^ 128 = T 2 := rfl
    rw [hT2] at h3
    have ha := (abs_le.mp ht).1
    rw [hsum] at ha
    have hb := (abs_le.mp h2').1
    have hc' := mul_le_mul_of_nonneg_right h3 (sq_nonneg σ)
    rw [hL]
    nlinarith [ha, hb, hc', h4]
  constructor
  · have : 0 ≤ F 0 y * 2 ^ 128 := le_trans (mul_nonneg h5.le (sq_nonneg σ)) key
    exact nonneg_of_mul_nonneg_left this (by positivity)
  · intro hz
    rw [hz, zero_mul] at key
    have hs : σ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right key h5
    have : σ = 0 := by
      have := le_antisymm hs (sq_nonneg σ)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rw [hy', this, mul_zero, add_zero]

lemma checkReg_lt (fu lo hi : ℕ) (hc : checkReg f fu lo hi = true) : lo < hi := by
  cases fu with
  | zero => simp [checkReg] at hc
  | succ fu =>
    rw [checkReg] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨-, hv⟩ | ⟨⟨hlt, -⟩, -⟩
    · unfold valCheck cellOk at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
    · omega

lemma checkReg_sound (h : JfOk lo0 f F) (fu lo hi : ℕ) (hc : checkReg f fu lo hi = true)
    (hlo : lo0 ≤ 2 * lo) :
    ∀ y ∈ Icc ((lo : ℝ) / 2048) ((hi : ℝ) / 2048), 0 < F 0 y := by
  induction fu generalizing lo hi with
  | zero => simp [checkReg] at hc
  | succ fu ih =>
    rw [checkReg] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro y hy
    rcases hc with ⟨-, hv⟩ | ⟨⟨hlt, h1⟩, h2⟩
    · have hlohi : lo ≤ hi := by
        by_contra hcon
        unfold valCheck cellOk at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        omega
      refine valCheck_sound h hv (by omega) y ?_
      rw [Nat.cast_add, Nat.cast_sub hlohi]
      have e1 : ((lo : ℝ) + hi) / 4096 - ((hi : ℝ) - lo) / 4096 = (lo : ℝ) / 2048 := by ring
      have e2 : ((lo : ℝ) + hi) / 4096 + ((hi : ℝ) - lo) / 4096 = (hi : ℝ) / 2048 := by ring
      rw [e1, e2]; exact hy
    · rcases le_total y ((((lo + hi) / 2 : ℕ) : ℝ) / 2048) with hm | hm
      · exact ih lo _ h1 hlo y ⟨hy.1, hm⟩
      · exact ih _ hi h2 (by omega) y ⟨hm, hy.2⟩

lemma nodeRad_spec {m2 : ℕ} (h : 0 < nodeRad f m2) :
    nodeCheck f (2048 * m2) (nodeRad f m2) = true ∧ 2 ∣ nodeRad f m2 := by
  unfold nodeRad at h ⊢
  split at h
  · rename_i h1; rw [if_pos h1]; exact ⟨h1, by norm_num⟩
  · rename_i h1
    rw [if_neg h1]
    split at h
    · rename_i h2; rw [if_pos h2]; exact ⟨h2, by norm_num⟩
    · rename_i h2
      rw [if_neg h2]
      split at h
      · rename_i h3; rw [if_pos h3]; exact ⟨h3, by norm_num⟩
      · rename_i h3
        rw [if_neg h3]
        split at h
        · rename_i h4; rw [if_pos h4]; exact ⟨h4, by norm_num⟩
        · rename_i h4
          rw [if_neg h4]
          split at h
          · rename_i h5; rw [if_pos h5]; exact ⟨h5, by norm_num⟩
          · exact absurd h (lt_irrefl 0)

/-- positivity on `[prev, stop]`, with double zeros at the listed nodes -/
theorem checkCover_sound (h : JfOk lo0 f F) (nodes : List ℕ)
    (hz : ∀ m2 ∈ nodes, F 0 ((m2 : ℝ) / 2) = 0 ∧ F 1 ((m2 : ℝ) / 2) = 0) (prev stop : ℕ)
    (hc : checkCover f prev nodes stop = true) (hlo0 : lo0 ≤ 2 * prev) :
    ∀ y ∈ Icc ((prev : ℝ) / 2048) ((stop : ℝ) / 2048),
      0 ≤ F 0 y ∧ (F 0 y = 0 → ∃ m2 ∈ nodes, y = (m2 : ℝ) / 2) := by
  induction nodes generalizing prev with
  | nil =>
    intro y hy
    have hp := checkReg_sound h 40 prev stop (by rwa [checkCover] at hc) hlo0 y hy
    exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
  | cons m2 rest ih =>
    rw [checkCover] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hr, h1⟩, h2⟩ := hc
    obtain ⟨hn, heven⟩ := nodeRad_spec hr
    set r := nodeRad f m2 with hrd
    have hcell : cellOk (2048 * m2) r = true := by
      unfold nodeCheck at hn
      simp only [Bool.and_eq_true] at hn
      exact hn.1
    obtain ⟨-, hle, -, -⟩ := cellOk_spec hcell
    have hr2 : r / 2 ≤ 1024 * m2 := by omega
    have hcast : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
      rw [Nat.cast_div heven (by norm_num), Nat.cast_ofNat]
    have ec : (((2048 * m2 : ℕ)) : ℝ) / 4096 = (m2 : ℝ) / 2 := by push_cast; ring
    have hlt := checkReg_lt 40 prev _ h1
    have hcell0 : lo0 ≤ 2048 * m2 - r := by omega
    intro y hy
    by_cases hlo : y ≤ ((1024 * m2 - r / 2 : ℕ) : ℝ) / 2048
    · have hp := checkReg_sound h 40 prev _ h1 hlo0 y ⟨hy.1, hlo⟩
      exact ⟨hp.le, fun h0 => absurd h0 hp.ne'⟩
    by_cases hhi : y ≤ ((1024 * m2 + r / 2 : ℕ) : ℝ) / 2048
    · have hz' := hz m2 (List.mem_cons_self ..)
      rw [← ec] at hz'
      have hmem : y ∈ Icc (((2048 * m2 : ℕ) : ℝ) / 4096 - r / 4096)
          (((2048 * m2 : ℕ) : ℝ) / 4096 + r / 4096) := by
        rw [ec]
        rw [Nat.cast_sub hr2, hcast] at hlo
        rw [Nat.cast_add, hcast] at hhi
        push_cast at hlo hhi
        constructor <;> linarith [not_le.mp hlo]
      have hnc := nodeCheck_sound h hn hcell0 hz'.1 hz'.2 y hmem
      refine ⟨hnc.1, fun h0 => ⟨m2, List.mem_cons_self .., ?_⟩⟩
      rw [hnc.2 h0, ec]
    · have := ih (fun m hm => hz m (List.mem_cons_of_mem _ hm)) _ h2 (by omega) y
        ⟨(not_le.mp hhi).le, hy.2⟩
      refine ⟨this.1, fun h0 => ?_⟩
      obtain ⟨m, hm, e⟩ := this.2 h0
      exact ⟨m, List.mem_cons_of_mem _ hm, e⟩

end SQC
