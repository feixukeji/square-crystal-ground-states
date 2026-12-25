import SQ.Num.FixSound
import SQ.Num.Rep
import SQ.Check.Model

/-!
# Soundness of the high precision coefficients of the sine product

`sineCoeffs` computes the coefficients of `∏ (-w_j + 2X - w̄_j X²)` exactly from approximations of
precision `2^-315` of the roots of unity `w_j`, so that the only errors left are the final
rounding and the (negligible) effect of the errors of the roots.
-/

open Complex
open scoped Real ComplexConjugate

namespace SQC

open SQ SQ.Family

set_option exponentiation.threshold 1024

/-! ### Roots of unity -/

lemma gpow_eq (a b : ℤ) (n : ℕ) :
    (((gpow a b n).1 : ℤ) : ℂ) + ((gpow a b n).2 : ℂ) * I = ((a : ℂ) + (b : ℂ) * I) ^ n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [gpow]
    push_cast
    linear_combination (-(((gpow a b n).2 : ℂ) * (b : ℂ))) * Complex.I_mul_I

lemma norm_pow_sub_pow_le {x ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℕ) :
    ‖x ^ k - ζ ^ k‖ ≤ (1 + ‖x - ζ‖) ^ k - 1 := by
  set δ := ‖x - ζ‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hx : ‖x‖ ≤ 1 + δ := by
    have h := norm_add_le ζ (x - ζ)
    rwa [add_sub_cancel, hζ] at h
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - ζ ^ (k + 1) = x * (x ^ k - ζ ^ k) + (x - ζ) * ζ ^ k := by
      rw [pow_succ, pow_succ]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hζ, one_pow, mul_one, ← hδ, pow_succ]
    have h1 := mul_le_mul hx ih (norm_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + δ)
    nlinarith

lemma pow_near {x ζ : ℂ} (hζ : ‖ζ‖ = 1) {n : ℕ} (hn : n ≤ 512) (hd : ‖x - ζ‖ ≤ 1 / 2048) :
    ∀ k < n, ‖x ^ k - ζ ^ k‖ ≤ 1 / 2 := by
  intro k hk
  refine (norm_pow_sub_pow_le hζ k).trans ?_
  have h1 : (k : ℝ) * ‖x - ζ‖ ≤ 512 * (1 / 2048) :=
    mul_le_mul (by exact_mod_cast (hk.le.trans hn)) hd (norm_nonneg _) (by norm_num)
  have h0 : 0 ≤ (k : ℝ) * ‖x - ζ‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have h3 : (1 + ‖x - ζ‖) ^ k ≤ Real.exp ((k : ℝ) * ‖x - ζ‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) k
  have h4 := Real.abs_exp_sub_one_le (x := (k : ℝ) * ‖x - ζ‖) (by
    rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h4
  have h5 := (le_abs_self _).trans h4
  linarith

/-- A point near a root of unity at which `xⁿ - 1` is small is very close to the root. -/
lemma root_close {x ζ : ℂ} {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 512) (hζ : ζ ^ n = 1)
    (hζ1 : ‖ζ‖ = 1) (hd : ‖x - ζ‖ ≤ 1 / 2048) {ε : ℝ} (h : ‖x ^ n - 1‖ ≤ n * ε) :
    ‖x - ζ‖ ≤ 2 * ε := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsmall := pow_near (x := x) hζ1 hn hd
  set sumv : ℂ := ∑ k ∈ Finset.range n, x ^ k * ζ ^ (n - 1 - k) with hS
  have hfac : sumv * (x - ζ) = x ^ n - 1 := by
    rw [hS, geom_sum₂_mul, hζ]
  have hSb : (n : ℝ) / 2 ≤ ‖sumv‖ := by
    have e : sumv = (n : ℂ) * ζ ^ (n - 1) +
        ∑ k ∈ Finset.range n, (x ^ k - ζ ^ k) * ζ ^ (n - 1 - k) := by
      have h1 : ∀ k ∈ Finset.range n, x ^ k * ζ ^ (n - 1 - k) =
          ζ ^ (n - 1) + (x ^ k - ζ ^ k) * ζ ^ (n - 1 - k) := by
        intro k hk
        have hk' : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
        have e : ζ ^ (n - 1) = ζ ^ k * ζ ^ (n - 1 - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk']
        rw [e]; ring
      rw [hS, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have h1 : ‖(n : ℂ) * ζ ^ (n - 1)‖ = n := by
      rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_natCast]
    have h2 : ‖∑ k ∈ Finset.range n, (x ^ k - ζ ^ k) * ζ ^ (n - 1 - k)‖ ≤ (n : ℝ) * (1 / 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ)) (fun k hk => ?_)).trans (le_of_eq ?_)
      · rw [norm_mul, norm_pow, hζ1, one_pow, mul_one]
        exact hsmall k (Finset.mem_range.mp hk)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 := norm_sub_norm_le ((n : ℂ) * ζ ^ (n - 1))
      (-∑ k ∈ Finset.range n, (x ^ k - ζ ^ k) * ζ ^ (n - 1 - k))
    rw [sub_neg_eq_add, norm_neg, h1, ← e] at h3
    linarith
  have h1 : ‖sumv‖ * ‖x - ζ‖ = ‖x ^ n - 1‖ := by rw [← norm_mul, hfac]
  have h2 : (n : ℝ) / 2 * ‖x - ζ‖ ≤ n * ε :=
    (mul_le_mul_of_nonneg_right hSb (norm_nonneg _)).trans (h1 ▸ h)
  have h3 : (n : ℝ) / 2 * ‖x - ζ‖ ≤ (n : ℝ) / 2 * (2 * ε) := by linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- the Gaussian integer test of `|xⁿ - 1|` at scale `u` -/
lemma gpow_test {a b u : ℤ} (hu : 0 < u) {n C : ℕ} (hn0 : 0 < n)
    (h : ((gpow a b n).1 - u ^ n).natAbs + (gpow a b n).2.natAbs ≤ C * (u ^ (n - 1)).natAbs) :
    ‖(((a : ℂ) + (b : ℂ) * I) / (u : ℂ)) ^ n - 1‖ * (u : ℝ) ≤ C := by
  set x : ℂ := ((a : ℂ) + (b : ℂ) * I) / (u : ℂ) with hx
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hx' : x * (u : ℂ) = (a : ℂ) + (b : ℂ) * I := by rw [hx]; field_simp
  have h1 : x ^ n * (u : ℂ) ^ n = ((gpow a b n).1 : ℂ) + ((gpow a b n).2 : ℂ) * I := by
    rw [← mul_pow, hx', gpow_eq]
  have h2 : (x ^ n - 1) * (u : ℂ) ^ n =
      ((((gpow a b n).1 - u ^ n : ℤ)) : ℂ) + ((gpow a b n).2 : ℂ) * I := by
    rw [sub_mul, one_mul, h1]
    push_cast; ring
  have hnu : ‖(u : ℂ)‖ = (u : ℝ) := by
    rw [Complex.norm_intCast, abs_of_pos huR]
  have h3 : ‖x ^ n - 1‖ * (u : ℝ) ^ n ≤
      ((((gpow a b n).1 - u ^ n).natAbs + (gpow a b n).2.natAbs : ℕ) : ℝ) := by
    have e : ‖x ^ n - 1‖ * (u : ℝ) ^ n = ‖(x ^ n - 1) * (u : ℂ) ^ n‖ := by
      rw [norm_mul, norm_pow, hnu]
    rw [e, h2]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast,
      Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  have h4 : ((((gpow a b n).1 - u ^ n).natAbs + (gpow a b n).2.natAbs : ℕ) : ℝ) ≤
      C * (u : ℝ) ^ (n - 1) := by
    refine le_trans (Nat.cast_le.mpr h) (le_of_eq ?_)
    rw [Nat.cast_mul]
    congr 1
    rw [Nat.cast_natAbs, abs_of_pos (pow_pos hu _), Int.cast_pow]
  have h5 : (u : ℝ) ^ n = (u : ℝ) ^ (n - 1) * u := by
    rw [← pow_succ, Nat.sub_add_cancel hn0]
  have h6 := h3.trans h4
  rw [h5] at h6
  have h7 : (‖x ^ n - 1‖ * (u : ℝ)) * (u : ℝ) ^ (n - 1) ≤ C * (u : ℝ) ^ (n - 1) := by
    refine le_trans (le_of_eq ?_) h6
    ring
  exact le_of_mul_le_mul_right h7 (by positivity)

lemma mem_refineRoot {n : ℕ} {v : CB} {ζ : ℂ} (hv : v.Mem ζ) (hζ : ζ ^ n = 1)
    (hζ1 : ‖ζ‖ = 1) : (refineRoot n v).Mem ζ := by
  unfold refineRoot
  dsimp only
  split
  swap
  · exact hv
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hn0, hn⟩, her⟩, hclose⟩, hrad⟩ := hc
  set xr := v.re - (v.re * ((gpow v.re v.im n).1 - unit ^ n) - v.im * (gpow v.re v.im n).2) /
    ((n : ℤ) * unit ^ n) with hxr
  set xi := v.im - (v.re * (gpow v.re v.im n).2 + v.im * ((gpow v.re v.im n).1 - unit ^ n)) /
    ((n : ℤ) * unit ^ n) with hxi
  have hU : (0 : ℝ) < 2 ^ 128 := by positivity
  have huZ : (0 : ℤ) < unit := by decide
  have huR : ((unit : ℤ) : ℝ) = 2 ^ 128 := unit_cast
  have huC : ((unit : ℤ) : ℂ) = 2 ^ 128 := by
    have : (unit : ℤ) = 2 ^ 128 := by decide
    rw [this]; push_cast; ring
  set x : ℂ := ((xr : ℂ) + (xi : ℂ) * I) / 2 ^ 128 with hx
  have hx128 : x * 2 ^ 128 = (xr : ℂ) + (xi : ℂ) * I := by
    rw [hx]; field_simp
  -- `x` is close to `ζ`
  have hd : ‖x - ζ‖ * 2 ^ 128 ≤ 2 ^ 41 := by
    have h1 : ‖ζ * 2 ^ 128 - ((v.re : ℂ) + (v.im : ℂ) * I)‖ ≤ v.rad := hv
    have h2 : ‖((xr : ℂ) + (xi : ℂ) * I) - ((v.re : ℂ) + (v.im : ℂ) * I)‖ ≤ 2 ^ 40 := by
      have e : ((xr : ℂ) + (xi : ℂ) * I) - ((v.re : ℂ) + (v.im : ℂ) * I) =
          (((xr - v.re : ℤ)) : ℂ) + (((xi - v.im : ℤ)) : ℂ) * I := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast,
        ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      have h3 : (xr - v.re).natAbs + (xi - v.im).natAbs ≤ 2 ^ 40 := by
        have e40 : (1099511627776 : ℕ) = 2 ^ 40 := by norm_num
        rwa [e40] at hclose
      exact_mod_cast h3
    have h4 : (v.rad : ℝ) ≤ 2 ^ 40 := by
      have e40 : (1099511627776 : ℕ) = 2 ^ 40 := by norm_num
      rw [e40] at hrad
      exact_mod_cast hrad
    have e : (x - ζ) * 2 ^ 128 = (((xr : ℂ) + (xi : ℂ) * I) - ((v.re : ℂ) + (v.im : ℂ) * I)) -
        (ζ * 2 ^ 128 - ((v.re : ℂ) + (v.im : ℂ) * I)) := by rw [sub_mul, hx128]; ring
    have h5 : ‖x - ζ‖ * 2 ^ 128 = ‖(x - ζ) * 2 ^ 128‖ := by
      rw [norm_mul]; congr 1; simp
    rw [h5, e]
    refine (norm_sub_le _ _).trans ?_
    have h6 : (2 : ℝ) ^ 41 = 2 ^ 40 + 2 ^ 40 := by norm_num
    rw [h6]
    exact add_le_add h2 (h1.trans h4)
  have hdd : ‖x - ζ‖ ≤ 1 / 2048 := by
    have : ‖x - ζ‖ ≤ 2 ^ 41 / 2 ^ 128 := (le_div_iff₀ hU).mpr hd
    exact this.trans (by norm_num)
  have hpow : ‖x ^ n - 1‖ ≤ n * (8 / 2 ^ 128) := by
    have her' : ((gpow xr xi n).1 - unit ^ n).natAbs + (gpow xr xi n).2.natAbs ≤
        (8 * n) * (unit ^ (n - 1)).natAbs := her
    have h := gpow_test (a := xr) (b := xi) (u := unit) huZ hn0 her'
    rw [huR, huC, ← hx] at h
    have e : (n : ℝ) * (8 / 2 ^ 128) = ((8 * n : ℕ) : ℝ) / 2 ^ 128 := by push_cast; ring
    rw [e, le_div_iff₀ hU]
    exact h
  have hfin := root_close hn0 hn hζ hζ1 hdd hpow
  show ‖ζ * 2 ^ 128 - ((xr : ℂ) + (xi : ℂ) * I)‖ ≤ ((16 : ℕ) : ℝ)
  have e : ζ * 2 ^ 128 - ((xr : ℂ) + (xi : ℂ) * I) = -((x - ζ) * 2 ^ 128) := by
    rw [sub_mul, hx128]; ring
  rw [e, norm_neg, norm_mul]
  have h2 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_right hfin hU.le
  refine h3.trans (le_of_eq ?_)
  push_cast; field_simp; ring

/-! ### The high precision roots -/

lemma unitH_pos : (0 : ℤ) < unitH := by unfold unitH; positivity
lemma unitH_cast : ((unitH : ℤ) : ℝ) = 2 ^ 320 := by unfold unitH; rw [Int.cast_pow]; norm_num
lemma unitH_castC : ((unitH : ℤ) : ℂ) = 2 ^ 320 := by unfold unitH; rw [Int.cast_pow]; norm_num

/-- the value of a Gaussian integer at scale `unitH` -/
noncomputable def hval (x : ℤ × ℤ) : ℂ := ((x.1 : ℂ) + (x.2 : ℂ) * I) / 2 ^ 320

lemma norm_gauss_le (a b : ℤ) : ‖(a : ℂ) + (b : ℂ) * I‖ ≤ (a.natAbs : ℝ) + (b.natAbs : ℝ) := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast,
    Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

lemma hval_of_ok {n : ℕ} {v : CB} {x : ℤ × ℤ} {ζ : ℂ} (hv : v.Mem ζ) (hζ : ζ ^ n = 1)
    (hζ1 : ‖ζ‖ = 1) (h : rootOkH n v x = true) : ‖hval x - ζ‖ ≤ 16 / 2 ^ 320 := by
  unfold rootOkH at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn0, hn⟩, her⟩, hclose⟩, hrad⟩ := h
  have hA : (0 : ℝ) < 2 ^ 320 := by positivity
  have h1 : ‖hval x - ζ‖ ≤ 1 / 2048 := by
    set y : ℂ := ((v.re : ℂ) + (v.im : ℂ) * I) / 2 ^ 128 with hy
    have ha : ‖y - ζ‖ ≤ 2 ^ 40 / 2 ^ 128 := by
      have h2 : ‖ζ * 2 ^ 128 - ((v.re : ℂ) + (v.im : ℂ) * I)‖ ≤ (v.rad : ℝ) := hv
      have e : (y - ζ) * 2 ^ 128 = -(ζ * 2 ^ 128 - ((v.re : ℂ) + (v.im : ℂ) * I)) := by
        rw [hy]; field_simp; ring
      have h3 : ‖y - ζ‖ * 2 ^ 128 = ‖(y - ζ) * 2 ^ 128‖ := by
        rw [norm_mul]; congr 1; simp
      rw [le_div_iff₀ (by positivity), h3, e, norm_neg]
      exact h2.trans (by exact_mod_cast hrad)
    have hb : ‖hval x - y‖ ≤ 2 ^ 232 / 2 ^ 320 := by
      have e : (hval x - y) * 2 ^ 320 =
          (((x.1 - v.re * 2 ^ 192 : ℤ)) : ℂ) + (((x.2 - v.im * 2 ^ 192 : ℤ)) : ℂ) * I := by
        unfold hval
        rw [hy]
        push_cast
        field_simp
        ring
      have h3 : ‖hval x - y‖ * 2 ^ 320 = ‖(hval x - y) * 2 ^ 320‖ := by
        rw [norm_mul]; congr 1; simp
      rw [le_div_iff₀ hA, h3, e]
      exact (norm_gauss_le _ _).trans (by exact_mod_cast hclose)
    have e : hval x - ζ = (hval x - y) + (y - ζ) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add hb ha).trans ?_)
    norm_num
  have h2 : ‖(hval x) ^ n - 1‖ ≤ n * (8 / 2 ^ 320) := by
    have her' : ((gpow x.1 x.2 n).1 - unitH ^ n).natAbs + (gpow x.1 x.2 n).2.natAbs ≤
        (8 * n) * (unitH ^ (n - 1)).natAbs := her
    have h := gpow_test (a := x.1) (b := x.2) (u := unitH) unitH_pos hn0 her'
    rw [unitH_cast, unitH_castC] at h
    have e : (n : ℝ) * (8 / 2 ^ 320) = ((8 * n : ℕ) : ℝ) / 2 ^ 320 := by push_cast; ring
    rw [e, le_div_iff₀ hA]
    exact h
  have h3 := root_close hn0 hn hζ hζ1 h1 h2
  refine h3.trans (le_of_eq ?_)
  ring

/-! ### The product -/

/-- the coefficients of `∏_{i<j} (-w_i + 2X - w̄_i X²)` -/
noncomputable def cf (w : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => -w j * cf w j n + (if 1 ≤ n then 2 * cf w j (n - 1) else 0) +
      (if 2 ≤ n then -(conj (w j)) * cf w j (n - 2) else 0)

lemma cf_eq_zero (w : ℕ → ℂ) : ∀ j n, 2 * j + 1 ≤ n → cf w j n = 0 := by
  intro j
  induction j with
  | zero => intro n hn; simp [cf, show n ≠ 0 by omega]
  | succ j ih =>
    intro n hn
    rw [cf, ih n (by omega), ih (n - 1) (by omega), ih (n - 2) (by omega)]
    simp

lemma norm_cf_step {w : ℕ → ℂ} {j n : ℕ} {a b : ℝ} (ha : ‖w j‖ ≤ a) (hb : 0 ≤ b)
    (hc : ∀ m, ‖cf w j m‖ ≤ b) : ‖cf w (j + 1) n‖ ≤ (2 * a + 2) * b := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  rw [cf]
  have h1 : ‖-w j * cf w j n‖ ≤ a * b := by
    rw [norm_mul, norm_neg]
    exact mul_le_mul ha (hc n) (norm_nonneg _) ha0
  have h2 : ‖(if 1 ≤ n then 2 * cf w j (n - 1) else 0)‖ ≤ 2 * b := by
    split
    · rw [norm_mul]
      have e : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (hc _) (by norm_num)
    · simpa using hb
  have h3 : ‖(if 2 ≤ n then -(conj (w j)) * cf w j (n - 2) else 0)‖ ≤ a * b := by
    split
    · rw [norm_mul, norm_neg, Complex.norm_conj]
      exact mul_le_mul ha (hc _) (norm_nonneg _) ha0
    · rw [norm_zero]; exact mul_nonneg ha0 hb
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

lemma norm_cf_le {w : ℕ → ℂ} {a : ℝ} {j : ℕ} (ha0 : 0 ≤ a) (ha : ∀ i < j, ‖w i‖ ≤ a) :
    ∀ n, ‖cf w j n‖ ≤ (2 * a + 2) ^ j := by
  induction j with
  | zero => intro n; rw [cf, pow_zero]; split <;> simp
  | succ j ih =>
    intro n
    rw [pow_succ, mul_comm]
    exact norm_cf_step (ha j (by omega)) (by positivity) (ih (fun i hi => ha i (by omega)))

lemma norm_cf_sub_le {w w' : ℕ → ℂ} {ε : ℝ} {j : ℕ} (hε : 0 ≤ ε) (hw : ∀ i < j, ‖w i‖ ≤ 1)
    (hd : ∀ i < j, ‖w' i - w i‖ ≤ ε) :
    ∀ n, ‖cf w' j n - cf w j n‖ ≤ (4 + 2 * ε) ^ j - 4 ^ j := by
  induction j with
  | zero => intro n; simp [cf]
  | succ j ih =>
    have ih' := ih (fun i hi => hw i (by omega)) (fun i hi => hd i (by omega))
    intro n
    have hb : ∀ m, ‖cf w j m‖ ≤ 4 ^ j := by
      have h := norm_cf_le (w := w) (a := 1) (j := j) zero_le_one (fun i hi => hw i (by omega))
      intro m
      exact (h m).trans (le_of_eq (by norm_num))
    set δ : ℝ := (4 + 2 * ε) ^ j - 4 ^ j with hδ
    have hδ0 : 0 ≤ δ := by
      rw [hδ, sub_nonneg]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) j
    have hw1 : ‖w' j‖ ≤ 1 + ε := by
      have h := norm_add_le (w j) (w' j - w j)
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add (hw j (by omega)) (hd j (by omega)))
    have e : cf w' (j + 1) n - cf w (j + 1) n =
        (-(w' j) * (cf w' j n - cf w j n) + -(w' j - w j) * cf w j n) +
        (if 1 ≤ n then 2 * (cf w' j (n - 1) - cf w j (n - 1)) else 0) +
        (if 2 ≤ n then -(conj (w' j)) * (cf w' j (n - 2) - cf w j (n - 2)) +
          -(conj (w' j - w j)) * cf w j (n - 2) else 0) := by
      rw [cf, cf]
      split_ifs <;> (try simp only [map_sub]) <;> ring
    rw [e]
    have hA : ∀ (z c : ℂ) (m : ℕ), ‖z‖ ≤ 1 + ε → ‖c‖ ≤ ε →
        ‖-z * (cf w' j m - cf w j m) + -c * cf w j m‖ ≤ (1 + ε) * δ + ε * 4 ^ j := by
      intro z c m hz hc
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_neg]
      exact add_le_add (mul_le_mul hz (ih' m) (norm_nonneg _) (by linarith))
        (mul_le_mul hc (hb m) (norm_nonneg _) hε)
    have h0 : 0 ≤ (1 + ε) * δ + ε * 4 ^ j := by
      have : (0 : ℝ) ≤ 4 ^ j := by positivity
      positivity
    have h1 := hA (w' j) (w' j - w j) n hw1 (hd j (by omega))
    have h2 : ‖(if 1 ≤ n then 2 * (cf w' j (n - 1) - cf w j (n - 1)) else 0)‖ ≤ 2 * δ := by
      split
      · rw [norm_mul]
        have e : ‖(2 : ℂ)‖ = 2 := by simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (ih' _) (by norm_num)
      · rw [norm_zero]; linarith
    have h3 : ‖(if 2 ≤ n then -(conj (w' j)) * (cf w' j (n - 2) - cf w j (n - 2)) +
        -(conj (w' j - w j)) * cf w j (n - 2) else 0)‖ ≤ (1 + ε) * δ + ε * 4 ^ j := by
      split
      · exact hA (conj (w' j)) (conj (w' j - w j)) (n - 2)
          (by rw [Complex.norm_conj]; exact hw1) (by rw [Complex.norm_conj]; exact hd j (by omega))
      · rw [norm_zero]; exact h0
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
    rw [hδ, pow_succ, pow_succ]
    ring

lemma cf_err_small {k : ℕ} (hk : k ≤ 64) :
    ((4 : ℝ) + 2 * (16 / 2 ^ 320)) ^ k - 4 ^ k ≤ 1 / 2 ^ 128 := by
  set ε : ℝ := 16 / 2 ^ 320 with hε
  have hε0 : 0 ≤ ε := by positivity
  have h2 : 2 * ε = 1 / 2 ^ 315 := by
    rw [hε]; norm_num
  have h3 : 4 + 2 * ε ≤ 5 := by
    have : (1 : ℝ) / 2 ^ 315 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    rw [h2]
    exact (add_le_add le_rfl this).trans (le_of_eq (by norm_num))
  have h := abs_pow_sub_pow_le (4 + 2 * ε) 4 k
  have h4 : (4 : ℝ) ≤ 4 + 2 * ε := by linarith
  have e1 : |4 + 2 * ε - 4| = 2 * ε := by
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have e2 : max |4 + 2 * ε| |(4 : ℝ)| = 4 + 2 * ε := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num), max_eq_left h4]
  rw [e1, e2] at h
  have h5 : (k : ℝ) ≤ 64 := by exact_mod_cast hk
  have h6 : (4 + 2 * ε) ^ (k - 1) ≤ 5 ^ 64 :=
    (pow_le_pow_left₀ (by positivity) h3 _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (le_abs_self _).trans (h.trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h6 (by positivity)
    (by positivity)).trans ?_
  rw [h2]
  norm_num

/-! ### The computed coefficients -/

lemma gmul_val (x y : ℤ × ℤ) :
    (((gmul x y).1 : ℂ) + ((gmul x y).2 : ℂ) * I) =
      ((x.1 : ℂ) + (x.2 : ℂ) * I) * ((y.1 : ℂ) + (y.2 : ℂ) * I) := by
  unfold gmul
  push_cast
  linear_combination (-((x.2 : ℂ) * (y.2 : ℂ))) * Complex.I_mul_I

/-- the Gaussian integer `c` as a complex number -/
noncomputable def gc (c : ℤ × ℤ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * I

lemma gc_add3 (a b c : ℤ × ℤ) :
    gc (a.1 + b.1 + c.1, a.2 + b.2 + c.2) = gc a + gc b + gc c := by
  unfold gc; push_cast; ring

lemma gc_zero : gc (0, 0) = 0 := by unfold gc; simp

lemma gc_gmul (x y : ℤ × ℤ) : gc (gmul x y) = gc x * gc y := gmul_val x y

lemma polyH_spec (x : Array (ℤ × ℤ)) (w : ℕ → ℂ) (j : ℕ)
    (hw : ∀ i < j, w i = hval (x.getD i (0, 0))) :
    (polyH unitH x j).size = 2 * j + 1 ∧
      ∀ n, gc ((polyH unitH x j).getD n (0, 0)) = (2 ^ 320) ^ j * cf w j n := by
  induction j with
  | zero =>
    refine ⟨by simp [polyH], fun n => ?_⟩
    rcases n with _ | n
    · simp [polyH, cf, gc]
    · simp [polyH, cf, gc]
  | succ j ih =>
    obtain ⟨hs, hv⟩ := ih (fun i hi => hw i (by omega))
    set p := polyH unitH x j with hp
    set z := x.getD j (0, 0) with hz
    have hstep : polyH unitH x (j + 1) = polyStepH unitH z p := rfl
    have hsize : (polyStepH unitH z p).size = 2 * (j + 1) + 1 := by
      unfold polyStepH memo; rw [Array.size_ofFn, hs]; omega
    refine ⟨by rw [hstep]; exact hsize, fun n => ?_⟩
    have hwj : gc z = 2 ^ 320 * w j := by
      rw [hw j (by omega)]
      unfold hval gc
      rw [← hz]
      field_simp
    have hA : (0 : ℂ) ≠ 2 ^ 320 := by norm_num
    by_cases hn : n < p.size + 2
    · have e : (polyStepH unitH z p).getD n (0, 0) =
          (let a := if n < p.size then gmul (-z.1, -z.2) (p.getD n (0, 0)) else (0, 0)
           let b := if 1 ≤ n ∧ n - 1 < p.size then
             gmul (2 * unitH, 0) (p.getD (n - 1) (0, 0)) else (0, 0)
           let c := if 2 ≤ n ∧ n - 2 < p.size then
             gmul (-z.1, z.2) (p.getD (n - 2) (0, 0)) else (0, 0)
           (a.1 + b.1 + c.1, a.2 + b.2 + c.2)) := by
        unfold polyStepH memo
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hn, Option.getD_some]
      rw [hstep, e]
      dsimp only
      rw [gc_add3, cf]
      have hz1 : gc (-z.1, -z.2) = -(2 ^ 320 * w j) := by
        rw [← hwj]; unfold gc; push_cast; ring
      have hz2 : gc (-z.1, z.2) = -(2 ^ 320 * conj (w j)) := by
        have h := congrArg conj hwj
        have e2 : conj (gc z) = (z.1 : ℂ) - (z.2 : ℂ) * I := by
          unfold gc
          rw [map_add, map_mul, Complex.conj_I, map_intCast, map_intCast]; ring
        have e3 : conj ((2 : ℂ) ^ 320 * w j) = 2 ^ 320 * conj (w j) := by
          rw [map_mul, map_pow, map_ofNat]
        rw [e2, e3] at h
        rw [← h]; unfold gc; push_cast; ring
      have h2u : gc (2 * unitH, 0) = 2 * 2 ^ 320 := by
        unfold gc
        rw [Int.cast_mul, unitH_castC]; simp
      have h1 : gc (if n < p.size then gmul (-z.1, -z.2) (p.getD n (0, 0)) else (0, 0)) =
          (2 ^ 320) ^ (j + 1) * (-w j * cf w j n) := by
        by_cases h : n < p.size
        · rw [if_pos h, gc_gmul, hz1, hv, pow_succ]; ring
        · rw [if_neg h, cf_eq_zero w j n (by omega), gc_zero]; ring
      have h2 : gc (if 1 ≤ n ∧ n - 1 < p.size then
            gmul (2 * unitH, 0) (p.getD (n - 1) (0, 0)) else (0, 0)) =
          (2 ^ 320) ^ (j + 1) * (if 1 ≤ n then 2 * cf w j (n - 1) else 0) := by
        by_cases h0 : 1 ≤ n
        · rw [if_pos h0]
          by_cases h : 1 ≤ n ∧ n - 1 < p.size
          · rw [if_pos h, gc_gmul, h2u, hv, pow_succ]; ring
          · rw [if_neg h, cf_eq_zero w j (n - 1) (by omega), gc_zero]; ring
        · rw [if_neg h0, if_neg (fun h => h0 h.1), gc_zero, mul_zero]
      have h3 : gc (if 2 ≤ n ∧ n - 2 < p.size then
            gmul (-z.1, z.2) (p.getD (n - 2) (0, 0)) else (0, 0)) =
          (2 ^ 320) ^ (j + 1) * (if 2 ≤ n then -(conj (w j)) * cf w j (n - 2) else 0) := by
        by_cases h0 : 2 ≤ n
        · rw [if_pos h0]
          by_cases h : 2 ≤ n ∧ n - 2 < p.size
          · rw [if_pos h, gc_gmul, hz2, hv, pow_succ]; ring
          · rw [if_neg h, cf_eq_zero w j (n - 2) (by omega), gc_zero]; ring
        · rw [if_neg h0, if_neg (fun h => h0 h.1), gc_zero, mul_zero]
      rw [h1, h2, h3]
      ring
    · have e : (polyStepH unitH z p).getD n (0, 0) = (0, 0) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [hsize]; omega),
          Option.getD_none]
      rw [hstep, e, gc_zero, cf_eq_zero w (j + 1) n (by omega), mul_zero]

/-- the coefficients of `Qr` satisfy the recursion `cf` -/
lemma Qr_coeff_eq_cf (F : Family) (w : ℕ → ℂ)
    (hw : ∀ j (h : j < F.k), w j = Complex.exp (2 * π * I * F.r ⟨j, h⟩ / F.P)) :
    ∀ j ≤ F.k, ∀ n, (F.Qr j).coeff n = cf w j n := by
  intro j
  induction j with
  | zero =>
    intro _ n
    rw [Family.Qr, Polynomial.coeff_one, cf]
  | succ j ih =>
    intro hj n
    have hjk : j < F.k := hj
    have ih' := ih (by omega)
    have hQ : F.Qr (j + 1) = (Polynomial.C (F.fac ⟨j, hjk⟩ 2) + Polynomial.C 2 * Polynomial.X +
        Polynomial.C (F.fac ⟨j, hjk⟩ 1) * Polynomial.X ^ 2) * F.Qr j := by
      rw [Family.Qr, dif_pos hjk]
    have h2 : F.fac ⟨j, hjk⟩ 2 = -w j := by
      rw [hw j hjk]; rfl
    have h1 : F.fac ⟨j, hjk⟩ 1 = -(conj (w j)) := by
      have e : F.fac ⟨j, hjk⟩ 1 = -Complex.exp (-(2 * π * I * F.r ⟨j, hjk⟩ / F.P)) := rfl
      rw [e, hw j hjk, ← Complex.exp_conj]
      congr 2
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
        map_natCast]
      ring
    rw [cf, hQ, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, mul_assoc, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', h1, h2]
    congr 1
    · congr 1
      · rw [ih']
      · rcases n with _ | n
        · rw [if_neg (by omega), Polynomial.coeff_X_mul_zero, mul_zero]
        · rw [if_pos (by omega), Polynomial.coeff_X_mul, Nat.add_sub_cancel, ih']
    · split
      · rw [ih']
      · rw [mul_zero]

lemma mem_round {c : ℤ × ℤ} {d : ℕ} {y z : ℂ} (hc : gc c = y * 2 ^ (d + 128))
    (hz : ‖y - z‖ ≤ 1 / 2 ^ 128) : (⟨c.1 >>> d, c.2 >>> d, 3⟩ : CB).Mem z := by
  have hD : (0 : ℤ) < 2 ^ d := by positivity
  have h1 := ediv_bounds c.1 (2 ^ d) hD
  have h2 := ediv_bounds c.2 (2 ^ d) hD
  have e1 : c.1 >>> d = c.1 / 2 ^ d := by rw [Int.shiftRight_eq_div_pow]; norm_num
  have e2 : c.2 >>> d = c.2 / 2 ^ d := by rw [Int.shiftRight_eq_div_pow]; norm_num
  show ‖z * 2 ^ 128 - (((c.1 >>> d : ℤ) : ℂ) + ((c.2 >>> d : ℤ) : ℂ) * I)‖ ≤ ((3 : ℕ) : ℝ)
  rw [e1, e2]
  set a := c.1 / 2 ^ d
  set b := c.2 / 2 ^ d
  set α : ℝ := (c.1 : ℝ) / 2 ^ d - a with hα
  set β : ℝ := (c.2 : ℝ) / 2 ^ d - b with hβ
  have eD : (((2 : ℤ) ^ d : ℤ) : ℝ) = 2 ^ d := by push_cast; rfl
  rw [eD] at h1 h2
  have hy : y * 2 ^ 128 = gc c / 2 ^ d := by
    rw [hc, pow_add]; field_simp
  have e : z * 2 ^ 128 - ((a : ℂ) + (b : ℂ) * I) =
      -((y - z) * 2 ^ 128) + ((α : ℂ) + (β : ℂ) * I) := by
    rw [sub_mul, hy, hα, hβ]
    unfold gc
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul]
  have h3 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
  have h4 : ‖y - z‖ * 2 ^ 128 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
    rwa [one_div_mul_cancel (by positivity)] at h
  have h5 : ‖(α : ℂ) + (β : ℂ) * I‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h1.1, Real.norm_of_nonneg h2.1]
    linarith [h1.2, h2.2]
  rw [h3]
  push_cast
  linarith

/-- **The coefficients `q_l` of `Π`.** -/
lemma mem_sineCoeffs (F : Family) (om : Array CB) (P k : ℕ) (res : Array ℕ) (hk : F.k = k)
    (hP : F.P = P) (hr : ∀ i : Fin F.k, F.r i = (res.getD i.val 0 : ℝ) / 2)
    (hom : ∀ m, (aget om (m % (2 * P))).Mem (Complex.exp (π * I * (m / P : ℝ)))) (hP0 : 0 < P) :
    ∀ l ≤ k, (aget (sineCoeffs om P k res) l).Mem (F.qc l) := by
  intro l hl
  unfold sineCoeffs
  dsimp only
  rw [aget_memo _ (by omega : l < k + 1)]
  set v := memo k (fun j => aget om (res.getD j 0 % (2 * P))) with hv
  set x := memo k (fun j => rootH (2 * P) (aget v j)) with hx
  split
  swap
  · show ‖F.qc l * 2 ^ 128 - (((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I)‖ ≤ ((2 ^ (2 * k + 130) : ℕ) : ℝ)
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero]
    set w : ℕ → ℂ := fun j => Complex.exp (π * I * (res.getD j 0 / P : ℝ)) with hwdef
    have hw : ∀ j (h : j < F.k), w j = Complex.exp (2 * π * I * F.r ⟨j, h⟩ / F.P) := by
      intro j h
      rw [hr, hP, hwdef]; congr 1; push_cast; ring
    have h1 : ‖F.qc l‖ ≤ 4 ^ k := by
      unfold Family.qc
      rw [Qr_coeff_eq_cf F w hw F.k le_rfl, hk]
      have hw1 : ∀ i < k, ‖w i‖ ≤ 1 := by
        intro i _
        have e : (π : ℂ) * I * ((res.getD i 0 / P : ℝ) : ℂ) =
            ((π * (res.getD i 0 / P) : ℝ) : ℂ) * I := by push_cast; ring
        show ‖Complex.exp (π * I * ((res.getD i 0 / P : ℝ) : ℂ))‖ ≤ 1
        rw [e, Complex.norm_exp_ofReal_mul_I]
      exact (norm_cf_le zero_le_one hw1 _).trans (le_of_eq (by norm_num))
    rw [norm_mul]
    have h2 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have e : (4 : ℝ) ^ k * 2 ^ 128 = 2 ^ (2 * k + 128) := by
      rw [pow_add, pow_mul]; norm_num
    rw [e]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rename_i hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hk0, hk64⟩, hall⟩ := hok
    set w : ℕ → ℂ := fun j => Complex.exp (π * I * (res.getD j 0 / P : ℝ)) with hwdef
    set w' : ℕ → ℂ := fun j => hval (x.getD j (0, 0)) with hw'def
    have hw : ∀ j (h : j < F.k), w j = Complex.exp (2 * π * I * F.r ⟨j, h⟩ / F.P) := by
      intro j h
      rw [hr, hP, hwdef]; congr 1; push_cast; ring
    have hw1 : ∀ i, ‖w i‖ = 1 := by
      intro i
      have e : (π : ℂ) * I * ((res.getD i 0 / P : ℝ) : ℂ) =
          ((π * (res.getD i 0 / P) : ℝ) : ℂ) * I := by push_cast; ring
      show ‖Complex.exp (π * I * ((res.getD i 0 / P : ℝ) : ℂ))‖ = 1
      rw [e, Complex.norm_exp_ofReal_mul_I]
    have hroot : ∀ i < k, ‖w' i - w i‖ ≤ 16 / 2 ^ 320 := by
      intro i hi
      have h := allUpto_spec hall i hi
      have hvi : (aget v i).Mem (w i) := by
        rw [hv, aget_memo _ hi]
        exact hom (res.getD i 0)
      have hpow : (w i) ^ (2 * P) = 1 := by
        show (Complex.exp (π * I * ((res.getD i 0 / P : ℝ) : ℂ))) ^ (2 * P) = 1
        rw [← Complex.exp_nat_mul]
        have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
        have e : ((2 * P : ℕ) : ℂ) * (π * I * ((res.getD i 0 / P : ℝ) : ℂ)) =
            (res.getD i 0 : ℕ) * (2 * π * I) := by
          push_cast; field_simp
        rw [e, Complex.exp_nat_mul_two_pi_mul_I]
      exact hval_of_ok hvi hpow (hw1 i) h
    obtain ⟨-, hp⟩ := polyH_spec x w' k (fun i _ => rfl)
    have hc := hp (k + l)
    have hd : hBits * k - 128 + 128 = 320 * k := by
      unfold hBits; omega
    have hc' : gc ((polyH unitH x k).getD (k + l) (0, 0)) =
        cf w' k (k + l) * 2 ^ (hBits * k - 128 + 128) := by
      rw [hc, hd, pow_mul, mul_comm]
    have hq : F.qc l = cf w k (k + l) := by
      unfold Family.qc
      rw [Qr_coeff_eq_cf F w hw F.k le_rfl, hk]
    refine mem_round hc' ?_
    rw [hq]
    exact (norm_cf_sub_le (by positivity) (fun i _ => (hw1 i).le) hroot _).trans
      (cf_err_small hk64)

end SQC
