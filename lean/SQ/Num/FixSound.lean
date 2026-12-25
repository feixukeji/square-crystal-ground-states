import SQ.Check.Fix
import SQ.Cert.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Soundness of the ball arithmetic of `SQC/Fix.lean`. -/

open Complex
open scoped Real

namespace SQC

/-- `x` lies in the ball `a` (unit `2^-128`). -/
def RB.Mem (a : RB) (x : ℝ) : Prop := |x * 2 ^ 128 - (a.mid : ℝ)| ≤ (a.rad : ℝ)
def CB.Mem (a : CB) (z : ℂ) : Prop := ‖z * 2 ^ 128 - ((a.re : ℂ) + (a.im : ℂ) * I)‖ ≤ (a.rad : ℝ)

lemma unit_cast : ((unit : ℤ) : ℝ) = 2 ^ 128 := by norm_num [unit]

lemma shr_eq (x : ℤ) : shr x = x / 2 ^ 128 := by
  unfold shr; rw [Int.shiftRight_eq_div_pow]; norm_num

lemma ediv_bounds (x k : ℤ) (hk : 0 < k) :
    (0 : ℝ) ≤ (x : ℝ) / k - ((x / k : ℤ) : ℝ) ∧ (x : ℝ) / k - ((x / k : ℤ) : ℝ) ≤ 1 := by
  have h1 := Int.mul_ediv_add_emod x k
  have h2 := Int.emod_nonneg x hk.ne'
  have h3 := Int.emod_lt_of_pos x hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (x : ℝ) = k * ((x / k : ℤ) : ℝ) + ((x % k : ℤ) : ℝ) := by exact_mod_cast h1.symm
  have e2 : (x : ℝ) / k - ((x / k : ℤ) : ℝ) = ((x % k : ℤ) : ℝ) / k := by
    rw [eq_div_iff hk'.ne', sub_mul, div_mul_cancel₀ _ hk'.ne']
    linear_combination e
  rw [e2]
  have h2' : (0 : ℝ) ≤ ((x % k : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % k : ℤ) : ℝ) ≤ k := by exact_mod_cast h3.le
  exact ⟨div_nonneg h2' hk'.le, (div_le_one hk').mpr h3'⟩

lemma abs_shr_sub (x : ℤ) : |(x : ℝ) / 2 ^ 128 - (shr x : ℝ)| ≤ 1 := by
  have h := ediv_bounds x (2 ^ 128) (by positivity)
  rw [shr_eq]
  have e : ((2 ^ 128 : ℤ) : ℝ) = 2 ^ 128 := by norm_num
  rw [e] at h
  rw [abs_of_nonneg h.1]
  exact h.2

lemma natShift_bound (N : ℕ) : (N : ℝ) / 2 ^ 128 ≤ ((N >>> 128 : ℕ) : ℝ) + 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h := Nat.div_add_mod N (2 ^ 128)
  have h2 := Nat.mod_lt N (show 0 < 2 ^ 128 by positivity)
  rw [div_le_iff₀ (by positivity)]
  have : N ≤ (N / 2 ^ 128 + 1) * 2 ^ 128 := by
    rw [Nat.add_mul, one_mul, mul_comm]; omega
  exact_mod_cast this

lemma natDiv_bound (N k : ℕ) (hk : 0 < k) : (N : ℝ) / k ≤ ((N / k : ℕ) : ℝ) + 1 := by
  have h := Nat.div_add_mod N k
  have h2 := Nat.mod_lt N hk
  rw [div_le_iff₀ (by exact_mod_cast hk)]
  have : N ≤ (N / k + 1) * k := by rw [Nat.add_mul, one_mul, mul_comm]; omega
  exact_mod_cast this

namespace RB

lemma mem_iff (a : RB) (x : ℝ) : a.Mem x ↔ |x * 2 ^ 128 - (a.mid : ℝ)| ≤ (a.rad : ℝ) := Iff.rfl

lemma mem_zero : zero.Mem 0 := by simp [Mem, zero]

lemma mem_ofInt (n : ℤ) : (ofInt n).Mem n := by
  simp [Mem, ofInt, unit_cast]

lemma mem_ofFrac (p : ℤ) {q : ℕ} (hq : 0 < q) : (ofFrac p q).Mem ((p : ℝ) / q) := by
  have h := ediv_bounds (p * unit) q (by exact_mod_cast hq)
  have e : ((p * unit : ℤ) : ℝ) / ((q : ℤ) : ℝ) = (p : ℝ) / q * 2 ^ 128 := by
    push_cast [unit_cast]
    ring
  rw [e] at h
  unfold Mem ofFrac
  dsimp only
  rw [abs_of_nonneg h.1]
  exact_mod_cast h.2

lemma mem_add {a b : RB} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (a.add b).Mem (x + y) := by
  unfold Mem add at *
  dsimp only
  have : (x + y) * 2 ^ 128 - ((a.mid + b.mid : ℤ) : ℝ) =
      (x * 2 ^ 128 - a.mid) + (y * 2 ^ 128 - b.mid) := by push_cast; ring
  rw [this]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma mem_neg {a : RB} {x : ℝ} (ha : a.Mem x) : a.neg.Mem (-x) := by
  unfold Mem neg at *
  dsimp only
  have : (-x) * 2 ^ 128 - ((-a.mid : ℤ) : ℝ) = -(x * 2 ^ 128 - a.mid) := by push_cast; ring
  rw [this, abs_neg]; exact ha

lemma mem_sub {a b : RB} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (a.sub b).Mem (x - y) := by
  unfold Mem sub at *
  dsimp only
  have : (x - y) * 2 ^ 128 - ((a.mid - b.mid : ℤ) : ℝ) =
      (x * 2 ^ 128 - a.mid) - (y * 2 ^ 128 - b.mid) := by push_cast; ring
  rw [this]
  push_cast
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma abs_natAbs_cast (m : ℤ) : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma mem_mul {a b : RB} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (a.mul b).Mem (x * y) := by
  unfold Mem at *
  set d1 := x * 2 ^ 128 - (a.mid : ℝ) with h1
  set d2 := y * 2 ^ 128 - (b.mid : ℝ) with h2
  have e : x * y * 2 ^ 128 = ((a.mid * b.mid : ℤ) : ℝ) / 2 ^ 128 +
      ((a.mid : ℝ) * d2 + (b.mid : ℝ) * d1 + d1 * d2) / 2 ^ 128 := by
    have hx : x = ((a.mid : ℝ) + d1) / 2 ^ 128 := by rw [h1]; field_simp; ring
    have hy : y = ((b.mid : ℝ) + d2) / 2 ^ 128 := by rw [h2]; field_simp; ring
    rw [hx, hy]; push_cast; field_simp; ring
  set N := a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad with hN
  have hmid : (a.mul b).mid = shr (a.mid * b.mid) := rfl
  have hrad : (a.mul b).rad = N >>> 128 + 2 := rfl
  have hrest : |((a.mid : ℝ) * d2 + (b.mid : ℝ) * d1 + d1 * d2) / 2 ^ 128| ≤
      ((N >>> 128 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (natShift_bound N)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hr : (N : ℝ) = |(a.mid : ℝ)| * b.rad + |(b.mid : ℝ)| * a.rad + (a.rad : ℝ) * b.rad := by
      rw [hN]; push_cast [abs_natAbs_cast]; ring
    rw [hr]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have ra : (0 : ℝ) ≤ a.rad := Nat.cast_nonneg _
    have p1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (a.mid : ℝ))
    have p2 := mul_le_mul_of_nonneg_left ha (abs_nonneg (b.mid : ℝ))
    have p3 := mul_le_mul ha hb (abs_nonneg _) ra
    linarith
  rw [hmid, hrad, e]
  have h3 := abs_shr_sub (a.mid * b.mid)
  have e2 : ((a.mid * b.mid : ℤ) : ℝ) / 2 ^ 128 +
      ((a.mid : ℝ) * d2 + (b.mid : ℝ) * d1 + d1 * d2) / 2 ^ 128 - (shr (a.mid * b.mid) : ℝ) =
      (((a.mid * b.mid : ℤ) : ℝ) / 2 ^ 128 - (shr (a.mid * b.mid) : ℝ)) +
      ((a.mid : ℝ) * d2 + (b.mid : ℝ) * d1 + d1 * d2) / 2 ^ 128 := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add h3 hrest).trans (le_of_eq ?_))
  push_cast; ring

lemma mem_mulInt (k : ℤ) {a : RB} {x : ℝ} (ha : a.Mem x) : (mulInt k a).Mem (k * x) := by
  unfold Mem mulInt at *
  dsimp only
  have : (k : ℝ) * x * 2 ^ 128 - ((k * a.mid : ℤ) : ℝ) = k * (x * 2 ^ 128 - a.mid) := by
    push_cast; ring
  rw [this, abs_mul]
  push_cast [abs_natAbs_cast]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma mem_divNat {a : RB} {x : ℝ} {k : ℕ} (hk : 0 < k) (ha : a.Mem x) :
    (a.divNat k).Mem (x / k) := by
  unfold Mem divNat at *
  dsimp only
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := ediv_bounds a.mid k (by exact_mod_cast hk)
  have e : x / k * 2 ^ 128 - ((a.mid / (k : ℤ) : ℤ) : ℝ) =
      (x * 2 ^ 128 - a.mid) / k + ((a.mid : ℝ) / ((k : ℤ) : ℝ) - ((a.mid / (k : ℤ) : ℤ) : ℝ)) := by
    push_cast; ring
  rw [e]
  have h1 : |(x * 2 ^ 128 - a.mid) / k| ≤ (a.rad : ℝ) / k := by
    rw [abs_div, abs_of_pos hk']
    exact div_le_div_of_nonneg_right ha hk'.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h.1]
  have h2 := natDiv_bound a.rad k hk
  refine (add_le_add (h1.trans h2) h.2).trans (le_of_eq ?_)
  push_cast; ring

lemma mem_widen {a : RB} {x y : ℝ} (e : ℕ) (ha : a.Mem x) (h : |y - x| * 2 ^ 128 ≤ e) :
    (a.widen e).Mem y := by
  unfold Mem widen at *
  dsimp only
  have e1 : y * 2 ^ 128 - (a.mid : ℝ) = (x * 2 ^ 128 - a.mid) + (y - x) * 2 ^ 128 := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  push_cast
  refine add_le_add ha ?_
  rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]

lemma pos_of_mem {a : RB} {x : ℝ} (ha : a.Mem x) (h : a.pos = true) : 0 < x := by
  unfold pos at h
  rw [decide_eq_true_iff] at h
  have h' : (a.rad : ℝ) < a.mid := by exact_mod_cast h
  unfold Mem at ha
  have := (abs_le.mp ha).1
  have h2 : (0 : ℝ) < x * 2 ^ 128 := by linarith
  exact pos_of_mul_pos_left h2 (by positivity)

lemma mem_inv {a : RB} {x : ℝ} (ha : a.Mem x) (h : a.pos = true) : a.inv.Mem x⁻¹ := by
  have hx := pos_of_mem ha h
  unfold pos at h
  rw [decide_eq_true_iff] at h
  have hlo : (0 : ℤ) < a.mid - a.rad := by omega
  have hhi : (0 : ℤ) < a.mid + a.rad := by omega
  unfold Mem at ha
  obtain ⟨b1, b2⟩ := abs_le.mp ha
  have hlo' : (0 : ℝ) < (a.mid : ℝ) - a.rad := by
    have : (0 : ℝ) < ((a.mid - a.rad : ℤ) : ℝ) := by exact_mod_cast hlo
    push_cast at this; linarith
  have hhi' : (0 : ℝ) < (a.mid : ℝ) + a.rad := by
    have : (0 : ℝ) < ((a.mid + a.rad : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast at this; linarith
  have hu := ediv_bounds (unit * unit) (a.mid + a.rad) hhi
  have hv := ediv_bounds (unit * unit) (a.mid - a.rad) hlo
  set u : ℤ := unit * unit / (a.mid + a.rad) with hud
  set w : ℤ := unit * unit / (a.mid - a.rad) with hwd
  have euu : ((unit * unit : ℤ) : ℝ) = 2 ^ 128 * 2 ^ 128 := by rw [Int.cast_mul, unit_cast]
  rw [euu] at hu hv
  push_cast at hu hv
  have k1 : (u : ℝ) ≤ x⁻¹ * 2 ^ 128 := by
    have : (2 ^ 128 * 2 ^ 128 : ℝ) / ((a.mid : ℝ) + a.rad) ≤ x⁻¹ * 2 ^ 128 := by
      rw [div_le_iff₀ hhi', inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hx]
      have : x * 2 ^ 128 ≤ (a.mid : ℝ) + a.rad := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2^128 by positivity)]
    linarith [hu.1]
  have k2 : x⁻¹ * 2 ^ 128 ≤ (w : ℝ) + 1 := by
    have : x⁻¹ * 2 ^ 128 ≤ (2 ^ 128 * 2 ^ 128 : ℝ) / ((a.mid : ℝ) - a.rad) := by
      rw [le_div_iff₀ hlo', inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hx]
      have : (a.mid : ℝ) - a.rad ≤ x * 2 ^ 128 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2^128 by positivity)]
    linarith [hv.2]
  unfold Mem RB.inv
  dsimp only
  rw [← hud, ← hwd]
  have hn : (0 : ℤ) ≤ w + 1 - u := by
    have : (u : ℝ) ≤ (w : ℝ) + 1 := k1.trans k2
    have : u ≤ w + 1 := by exact_mod_cast this
    omega
  have e : (((w + 1 - u).toNat : ℕ) : ℝ) = (w : ℝ) + 1 - u := by
    have : (((w + 1 - u).toNat : ℕ) : ℤ) = w + 1 - u := Int.toNat_of_nonneg hn
    have h2 : ((((w + 1 - u).toNat : ℕ) : ℤ) : ℝ) = ((w + 1 - u : ℤ) : ℝ) := by rw [this]
    push_cast at h2 ⊢
    exact h2
  rw [e, abs_le]
  constructor <;> linarith

lemma le_hi {a : RB} {x : ℝ} (ha : a.Mem x) : x * 2 ^ 128 ≤ (a.hi : ℝ) := by
  have := (abs_le.mp ha).2
  unfold hi; push_cast; linarith

lemma lo_le {a : RB} {x : ℝ} (ha : a.Mem x) : (a.lo : ℝ) ≤ x * 2 ^ 128 := by
  have := (abs_le.mp ha).1
  unfold lo; push_cast; linarith

lemma abs_le_absHi {a : RB} {x : ℝ} (ha : a.Mem x) : |x| * 2 ^ 128 ≤ (a.absHi : ℝ) := by
  have h : |x * 2 ^ 128| ≤ |x * 2 ^ 128 - a.mid| + |(a.mid : ℝ)| := by
    have h' := abs_add_le (x * 2 ^ 128 - a.mid) (a.mid : ℝ)
    rwa [sub_add_cancel] at h' 
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)] at h
  unfold absHi
  push_cast [abs_natAbs_cast]
  unfold Mem at ha
  linarith

end RB

/-! ### Complex balls -/

namespace CB

lemma norm_mid_le (a : CB) : ‖((a.re : ℂ) + a.im * I)‖ ≤ (a.nrm : ℝ) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  unfold nrm
  push_cast [RB.abs_natAbs_cast]
  rfl

lemma mem_zero : zero.Mem 0 := by simp [Mem, zero]
lemma mem_one : one.Mem 1 := by
  have e : ((unit : ℤ) : ℂ) = 2 ^ 128 := by norm_num [unit]
  simp [Mem, one, e]

lemma mem_ofRB {a : RB} {x : ℝ} (ha : a.Mem x) : (ofRB a).Mem x := by
  unfold Mem ofRB
  dsimp only
  have : (x : ℂ) * 2 ^ 128 - ((a.mid : ℂ) + ((0 : ℤ) : ℂ) * I) = ((x * 2 ^ 128 - a.mid : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  exact ha

lemma mem_mk2 {a b : RB} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (mk2 a b).Mem (x + y * I) := by
  unfold Mem mk2
  dsimp only
  have : ((x : ℂ) + y * I) * 2 ^ 128 - ((a.mid : ℂ) + b.mid * I) =
      ((x * 2 ^ 128 - a.mid : ℝ) : ℂ) + ((y * 2 ^ 128 - b.mid : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  push_cast
  exact add_le_add ha hb

lemma mem_reB {a : CB} {z : ℂ} (ha : a.Mem z) : a.reB.Mem z.re := by
  unfold reB RB.Mem
  dsimp only
  have h := (Complex.abs_re_le_norm (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I))).trans ha
  have e : (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)).re = z.re * 2 ^ 128 - a.re := by
    have e2 : (2 : ℂ) ^ 128 = ((2 ^ 128 : ℝ) : ℂ) := by push_cast; rfl
    rw [e2, Complex.sub_re, Complex.re_mul_ofReal]
    simp
  rwa [e] at h

lemma mem_add {a b : CB} {z w : ℂ} (ha : a.Mem z) (hb : b.Mem w) : (a.add b).Mem (z + w) := by
  unfold Mem add at *
  dsimp only
  have : (z + w) * 2 ^ 128 - (((a.re + b.re : ℤ) : ℂ) + ((a.im + b.im : ℤ) : ℂ) * I) =
      (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) + (w * 2 ^ 128 - ((b.re : ℂ) + b.im * I)) := by
    push_cast; ring
  rw [this]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add ha hb)

lemma mem_sub {a b : CB} {z w : ℂ} (ha : a.Mem z) (hb : b.Mem w) : (a.sub b).Mem (z - w) := by
  unfold Mem sub at *
  dsimp only
  have : (z - w) * 2 ^ 128 - (((a.re - b.re : ℤ) : ℂ) + ((a.im - b.im : ℤ) : ℂ) * I) =
      (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) - (w * 2 ^ 128 - ((b.re : ℂ) + b.im * I)) := by
    push_cast; ring
  rw [this]
  push_cast
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

/-- Two integers approximating `X/2^128` and `Y/2^128` within one unit each. -/
lemma norm_shr_pair (X Y : ℤ) :
    ‖((X : ℂ) + Y * I) / 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I)‖ ≤ 2 := by
  have e : ((X : ℂ) + Y * I) / 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I) =
      (((X : ℝ) / 2 ^ 128 - shr X : ℝ) : ℂ) + (((Y : ℝ) / 2 ^ 128 - shr Y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_shr_sub X
  have h2 := abs_shr_sub Y
  linarith

/-- Error bound of a product: exact product of the midpoints, rounded. -/
lemma mem_mul {a b : CB} {z w : ℂ} (ha : a.Mem z) (hb : b.Mem w) : (a.mul b).Mem (z * w) := by
  unfold Mem at *
  set ca : ℂ := (a.re : ℂ) + a.im * I with hca
  set cb : ℂ := (b.re : ℂ) + b.im * I with hcb
  set d1 := z * 2 ^ 128 - ca with h1
  set d2 := w * 2 ^ 128 - cb with h2
  set X := a.re * b.re - a.im * b.im with hX
  set Y := a.re * b.im + a.im * b.re with hY
  have hprod : ca * cb = (X : ℂ) + Y * I := by
    rw [hca, hcb, hX, hY]; push_cast; linear_combination ((a.im : ℂ) * b.im) * I_sq
  set N := a.nrm * b.rad + b.nrm * a.rad + a.rad * b.rad with hN
  have hmid : (((a.mul b).re : ℂ) + (a.mul b).im * I) = (shr X : ℂ) + (shr Y : ℂ) * I := rfl
  have hrad : (a.mul b).rad = N >>> 128 + 3 := rfl
  have e : z * w * 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I) =
      (((X : ℂ) + Y * I) / 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I)) +
      (ca * d2 + cb * d1 + d1 * d2) / 2 ^ 128 := by
    have hz : z = (ca + d1) / 2 ^ 128 := by rw [h1]; field_simp; ring
    have hw : w = (cb + d2) / 2 ^ 128 := by rw [h2]; field_simp; ring
    rw [← hprod, hz, hw]; field_simp; ring
  have hrest : ‖(ca * d2 + cb * d1 + d1 * d2) / 2 ^ 128‖ ≤ ((N >>> 128 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (natShift_bound N)
    have e80 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [norm_div, e80]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hr : (N : ℝ) = (a.nrm : ℝ) * b.rad + (b.nrm : ℝ) * a.rad + (a.rad : ℝ) * b.rad := by
      rw [hN]; push_cast; ring
    rw [hr]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul (norm_mid_le a) hb (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (norm_mid_le b) ha (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul ha hb (norm_nonneg _) (Nat.cast_nonneg _)
  rw [hmid, hrad, e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_shr_pair X Y) hrest).trans (le_of_eq ?_))
  push_cast; ring

lemma mem_mulRB {c : RB} {a : CB} {x : ℝ} {z : ℂ} (hc : c.Mem x) (ha : a.Mem z) :
    (mulRB c a).Mem (x * z) := by
  unfold Mem at *
  unfold RB.Mem at hc
  set ca : ℂ := (a.re : ℂ) + a.im * I with hca
  set d1 := z * 2 ^ 128 - ca with h1
  set d2 := x * 2 ^ 128 - (c.mid : ℝ) with h2
  set X := c.mid * a.re with hX
  set Y := c.mid * a.im with hY
  have hprod : (c.mid : ℂ) * ca = (X : ℂ) + Y * I := by rw [hca, hX, hY]; push_cast; ring
  set N := c.mid.natAbs * a.rad + a.nrm * c.rad + c.rad * a.rad with hN
  have hmid : (((mulRB c a).re : ℂ) + (mulRB c a).im * I) = (shr X : ℂ) + (shr Y : ℂ) * I := rfl
  have hrad : (mulRB c a).rad = N >>> 128 + 3 := rfl
  have e : (x : ℂ) * z * 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I) =
      (((X : ℂ) + Y * I) / 2 ^ 128 - ((shr X : ℂ) + (shr Y : ℂ) * I)) +
      ((c.mid : ℂ) * d1 + ca * (d2 : ℂ) + (d2 : ℂ) * d1) / 2 ^ 128 := by
    have hz : z = (ca + d1) / 2 ^ 128 := by rw [h1]; field_simp; ring
    have hx : (x : ℂ) = ((c.mid : ℂ) + (d2 : ℂ)) / 2 ^ 128 := by
      rw [h2]; push_cast; field_simp; ring
    rw [← hprod, hz, hx]; field_simp; ring
  have hd2 : ‖(d2 : ℂ)‖ ≤ (c.rad : ℝ) := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc
  have hrest : ‖((c.mid : ℂ) * d1 + ca * (d2 : ℂ) + (d2 : ℂ) * d1) / 2 ^ 128‖ ≤
      ((N >>> 128 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (natShift_bound N)
    have e80 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [norm_div, e80]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hr : (N : ℝ) = (c.mid.natAbs : ℝ) * a.rad + (a.nrm : ℝ) * c.rad + (c.rad : ℝ) * a.rad := by
      rw [hN]; push_cast; ring
    rw [hr]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_intCast, RB.abs_natAbs_cast]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (norm_mid_le a) hd2 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul hd2 ha (norm_nonneg _) (Nat.cast_nonneg _)
  rw [hmid, hrad, e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_shr_pair X Y) hrest).trans (le_of_eq ?_))
  push_cast; ring

lemma mem_mulI {a : CB} {z : ℂ} (ha : a.Mem z) : a.mulI.Mem (I * z) := by
  unfold Mem mulI at *
  dsimp only
  have : I * z * 2 ^ 128 - (((-a.im : ℤ) : ℂ) + (a.re : ℂ) * I) =
      I * (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) := by
    push_cast; linear_combination ((a.im : ℂ)) * I_sq
  rw [this, norm_mul, Complex.norm_I, one_mul]
  exact ha

lemma mem_conj {a : CB} {z : ℂ} (ha : a.Mem z) : a.conj.Mem (starRingEnd ℂ z) := by
  unfold Mem conj at *
  dsimp only
  have : (starRingEnd ℂ) z * 2 ^ 128 - ((a.re : ℂ) + ((-a.im : ℤ) : ℂ) * I) =
      starRingEnd ℂ (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) := by
    rw [map_sub, map_mul, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_intCast,
      Complex.conj_I]
    push_cast; ring
  rw [this, RCLike.norm_conj]
  exact ha

lemma mem_mulInt (k : ℤ) {a : CB} {z : ℂ} (ha : a.Mem z) : (mulInt k a).Mem (k * z) := by
  unfold Mem mulInt at *
  dsimp only
  have : (k : ℂ) * z * 2 ^ 128 - (((k * a.re : ℤ) : ℂ) + ((k * a.im : ℤ) : ℂ) * I) =
      (k : ℂ) * (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) := by push_cast; ring
  rw [this, norm_mul, Complex.norm_intCast]
  push_cast [RB.abs_natAbs_cast]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma mem_divNat {a : CB} {z : ℂ} {k : ℕ} (hk : 0 < k) (ha : a.Mem z) :
    (a.divNat k).Mem (z / k) := by
  unfold Mem divNat at *
  dsimp only
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 := ediv_bounds a.re k (by exact_mod_cast hk)
  have h2 := ediv_bounds a.im k (by exact_mod_cast hk)
  have e : z / k * 2 ^ 128 - (((a.re / (k : ℤ) : ℤ) : ℂ) + ((a.im / (k : ℤ) : ℤ) : ℂ) * I) =
      (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) / k +
      ((((a.re : ℝ) / ((k : ℤ) : ℝ) - ((a.re / (k : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) +
       (((a.im : ℝ) / ((k : ℤ) : ℝ) - ((a.im / (k : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
    push_cast; field_simp; ring
  rw [e]
  have h3 : ‖(z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) / k‖ ≤ (a.rad : ℝ) / k := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ha hk'.le
  refine (norm_add_le _ _).trans ?_
  have h4 := natDiv_bound a.rad k hk
  refine (add_le_add (h3.trans h4) (norm_add_le _ _)).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  push_cast
  push_cast at h1 h2
  linarith [h1.2, h2.2]

lemma mem_widen {a : CB} {x y : ℂ} (e : ℕ) (ha : a.Mem x) (h : ‖y - x‖ * 2 ^ 128 ≤ e) :
    (a.widen e).Mem y := by
  unfold Mem widen at *
  dsimp only
  have e1 : y * 2 ^ 128 - ((a.re : ℂ) + a.im * I) =
      (x * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) + (y - x) * 2 ^ 128 := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  push_cast
  refine add_le_add ha ?_
  have e80 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
  rwa [norm_mul, e80]

end CB

/-! ### Tables, sums -/

lemma aget_memo {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    aget (memo n f) i = f i := by
  simp [aget, memo, Array.getD, hi]

lemma iterArr_size {α : Type} (x0 : α) (f : ℕ → α → α) (n : ℕ) : (iterArr x0 f n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterArr, ih]

lemma iterArr_getD {α : Type} (x0 d : α) (f : ℕ → α → α) (n k : ℕ) (hk : k ≤ n) :
    (iterArr x0 f n).getD k d = iterFn x0 f k := by
  have key : ∀ n, ∀ k, (h : k < (iterArr x0 f n).size) →
      (iterArr x0 f n)[k] = iterFn x0 f k := by
    intro n
    induction n with
    | zero =>
      intro k h
      have : k = 0 := by rw [iterArr_size] at h; omega
      subst this; rfl
    | succ n ih =>
      intro k h
      have hs := iterArr_size x0 f n
      simp only [iterArr, Array.getElem_push]
      split
      · exact ih k _
      · rename_i hlt
        have hk' : k = n + 1 := by rw [iterArr_size] at h; omega
        subst hk'
        rw [iterFn]
        congr 1
        have hn : n < (iterArr x0 f n).size := by omega
        have e : (iterArr x0 f n).getD n x0 = (iterArr x0 f n)[n] := by
          simp [Array.getD, hn]
        rw [e]; exact ih n hn
  have hs : k < (iterArr x0 f n).size := by rw [iterArr_size]; omega
  have e : (iterArr x0 f n).getD k d = (iterArr x0 f n)[k] := by simp [Array.getD, hs]
  rw [e]; exact key n k hs

lemma aget_iterArr {α : Type} [Inhabited α] (x0 : α) (f : ℕ → α → α) {n k : ℕ} (hk : k ≤ n) :
    aget (iterArr x0 f n) k = iterFn x0 f k := iterArr_getD x0 default f n k hk

lemma mem_sumRB {f : ℕ → RB} {g : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, (f i).Mem (g i)) :
    (sumRB f n).Mem (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [sumRB] using RB.mem_zero
  | succ n ih =>
    rw [Finset.sum_range_succ, sumRB]
    exact RB.mem_add (ih fun i hi => h i (by omega)) (h n (by omega))

lemma mem_sumCB {f : ℕ → CB} {g : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, (f i).Mem (g i)) :
    (sumCB f n).Mem (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [sumCB] using CB.mem_zero
  | succ n ih =>
    rw [Finset.sum_range_succ, sumCB]
    exact CB.mem_add (ih fun i hi => h i (by omega)) (h n (by omega))

lemma sumInt_eq (f : ℕ → ℤ) (n : ℕ) : sumInt f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumNat_eq (f : ℕ → ℕ) (n : ℕ) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma le_maxNat (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : f i ≤ maxNat f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxNat]
    rcases Nat.lt_or_ge i n with h' | h'
    · exact (ih h').trans (le_max_left _ _)
    · have : i = n := by omega
      subst this; exact le_max_right _ _

lemma allUpto_spec {f : ℕ → Bool} {n : ℕ} (h : allUpto f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allUpto, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_ge i n with h' | h'
    · exact ih h.2 i h'
    · have : i = n := by omega
      subst this; exact h.1

/-! ### Constants and the exponential -/

lemma mem_expTerms {w : CB} {z : ℂ} (hw : w.Mem z) (n : ℕ) :
    (expTerms w n).1.Mem (z ^ n / (n.factorial : ℂ)) ∧
    (expTerms w n).2.Mem (∑ m ∈ Finset.range (n + 1), z ^ m / (m.factorial : ℂ)) := by
  induction n with
  | zero => simpa [expTerms] using CB.mem_one
  | succ n ih =>
    have ht : ((( expTerms w n).1.mul w).divNat (n + 1)).Mem
        (z ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
      have h := CB.mem_divNat (Nat.succ_pos n) (CB.mem_mul ih.1 hw)
      have e : z ^ (n + 1) / ((n + 1).factorial : ℂ) =
          z ^ n / (n.factorial : ℂ) * z / ((n + 1 : ℕ) : ℂ) := by
        have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        field_simp
      rw [e]; exact h
    refine ⟨ht, ?_⟩
    rw [Finset.sum_range_succ]
    exact CB.mem_add ih.2 ht

lemma mem_cbexpSmall {w : CB} {z : ℂ} (hw : w.Mem z) (hz : ‖z‖ ≤ 1 / 2) :
    (cbexpSmall w).Mem (Complex.exp z) := by
  refine CB.mem_widen 1 (mem_expTerms hw 34).2 ?_
  have h := Complex.exp_bound' (x := z) (n := 35) (by
    refine (div_le_div_of_nonneg_right hz (Nat.cast_nonneg _)).trans ?_
    norm_num)
  have h2 : ‖z‖ ^ 35 / ((35 : ℕ).factorial : ℝ) * 2 ≤
      (1 / 2) ^ 35 / ((35 : ℕ).factorial : ℝ) * 2 := by
    gcongr
  have h3 : (1 / 2 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) * 2 * 2 ^ 128 ≤ 1 := by
    norm_num [Nat.factorial]
  refine le_trans (mul_le_mul_of_nonneg_right (h.trans h2) (by positivity)) ?_
  simpa using h3

lemma mem_sqIter {w : ℂ} {a : CB} (k : ℕ) (ha : a.Mem (Complex.exp w)) :
    (sqIter k a).Mem (Complex.exp (2 ^ k * w)) := by
  induction k generalizing a w with
  | zero => simpa [sqIter] using ha
  | succ k ih =>
    have h : (a.mul a).Mem (Complex.exp (2 * w)) := by
      rw [two_mul, Complex.exp_add]; exact CB.mem_mul ha ha
    have h' := ih h
    rw [sqIter]
    have e : (2 : ℂ) ^ (k + 1) * w = 2 ^ k * (2 * w) := by rw [pow_succ]; ring
    rw [e]; exact h'

lemma mem_cbexp {a : CB} {z : ℂ} (ha : a.Mem z) : (cbexp a).Mem (Complex.exp z) := by
  set N := a.nrm + a.rad with hN
  set k := Nat.log2 N - 126 with hk
  set w : CB := ⟨a.re >>> k, a.im >>> k, a.rad >>> k + 3⟩ with hwdef
  have hkpos : (0 : ℝ) < 2 ^ k := by positivity
  have hzN : ‖z‖ * 2 ^ 128 ≤ (N : ℝ) := by
    have h := norm_le_norm_add_norm_sub' (z * 2 ^ 128) ((a.re : ℂ) + a.im * I)
    have e80 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [norm_mul, e80] at h
    refine h.trans ?_
    rw [hN]; push_cast
    exact add_le_add (CB.norm_mid_le a) ha
  have hsmall : ‖z / 2 ^ k‖ ≤ 1 / 2 := by
    have hlt : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have hle : Nat.log2 N + 1 ≤ k + 127 := by omega
    have hN2 : (N : ℝ) ≤ 2 ^ (k + 127) := by
      have : N ≤ 2 ^ (k + 127) := hlt.le.trans (Nat.pow_le_pow_right (by norm_num) hle)
      exact_mod_cast this
    have e2 : ‖(2 : ℂ) ^ k‖ = 2 ^ k := by simp
    rw [norm_div, e2, div_le_iff₀ hkpos]
    have h := hzN.trans hN2
    rw [pow_add] at h
    have h80 : (2 : ℝ) ^ 128 = 2 ^ 127 * 2 := by norm_num
    rw [h80] at h
    have p : (0 : ℝ) < 2 ^ 127 := by positivity
    have h2 : (‖z‖ * 2) * 2 ^ 127 ≤ 2 ^ k * 2 ^ 127 := by
      refine le_of_eq_of_le ?_ h; ring
    have h3 := le_of_mul_le_mul_right h2 p
    linarith
  have hw : w.Mem (z / 2 ^ k) := by
    unfold CB.Mem
    have eshift : ∀ m : ℤ, m >>> k = m / 2 ^ k := fun m => by
      rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat]
    have b1 := ediv_bounds a.re (2 ^ k) (by positivity)
    have b2 := ediv_bounds a.im (2 ^ k) (by positivity)
    have ek : ((2 ^ k : ℤ) : ℝ) = 2 ^ k := by push_cast; ring
    rw [ek] at b1 b2
    have e : z / 2 ^ k * 2 ^ 128 - ((w.re : ℂ) + w.im * I) =
        (z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) / 2 ^ k +
        ((((a.re : ℝ) / 2 ^ k - ((a.re / 2 ^ k : ℤ) : ℝ) : ℝ) : ℂ) +
         (((a.im : ℝ) / 2 ^ k - ((a.im / 2 ^ k : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
      have h1 : w.re = a.re / 2 ^ k := eshift _
      have h2 : w.im = a.im / 2 ^ k := eshift _
      rw [h1, h2, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_div]
      push_cast
      field_simp
      ring
    rw [e]
    have h3 : ‖(z * 2 ^ 128 - ((a.re : ℂ) + a.im * I)) / 2 ^ k‖ ≤ (a.rad : ℝ) / 2 ^ k := by
      have e2 : ‖(2 : ℂ) ^ k‖ = 2 ^ k := by simp
      rw [norm_div, e2]
      exact div_le_div_of_nonneg_right ha hkpos.le
    have h4 : (a.rad : ℝ) / 2 ^ k ≤ ((a.rad >>> k : ℕ) : ℝ) + 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      have := natDiv_bound a.rad (2 ^ k) (by positivity)
      push_cast at this ⊢; exact this
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (h3.trans h4) (norm_add_le _ _)).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b1.1, abs_of_nonneg b2.1]
    have er : w.rad = a.rad >>> k + 3 := rfl
    rw [er]; push_cast
    linarith [b1.2, b2.2]
  have h := mem_sqIter k (mem_cbexpSmall hw hsmall)
  have e : (2 : ℂ) ^ k * (z / 2 ^ k) = z := by
    field_simp
  rw [e] at h
  exact h

lemma mem_rbexp {a : RB} {x : ℝ} (ha : a.Mem x) : (rbexp a).Mem (Real.exp x) := by
  have h := CB.mem_reB (mem_cbexp (CB.mem_ofRB ha))
  rwa [Complex.exp_ofReal_re] at h

lemma mem_powBits {tab : Array CB} {z : ℂ} {len : ℕ}
    (h : ∀ j < len, (aget tab j).Mem (z ^ (2 ^ j))) :
    ∀ (f i n : ℕ), i + f ≤ len → n < 2 ^ f → (powBits tab f i n).Mem (z ^ (2 ^ i * n)) := by
  intro f
  induction f with
  | zero =>
    intro i n _ hn
    have : n = 0 := by simpa using hn
    subst this
    simpa [powBits] using CB.mem_one
  | succ f ih =>
    intro i n hi hn
    rw [powBits]
    split
    · rename_i h0; subst h0; simpa using CB.mem_one
    · have hn2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
      have hr := ih (i + 1) (n / 2) (by omega) hn2
      split
      · rename_i h1
        have e : z ^ (2 ^ i * n) = z ^ (2 ^ i) * z ^ (2 ^ (i + 1) * (n / 2)) := by
          rw [← pow_add]; congr 1
          have : n = 2 * (n / 2) + 1 := by omega
          calc 2 ^ i * n = 2 ^ i * (2 * (n / 2) + 1) := by rw [← this]
            _ = 2 ^ i + 2 ^ (i + 1) * (n / 2) := by ring
        rw [e]
        exact CB.mem_mul (h i (by omega)) hr
      · rename_i h1
        have e : 2 ^ i * n = 2 ^ (i + 1) * (n / 2) := by
          have : n = 2 * (n / 2) := by omega
          calc 2 ^ i * n = 2 ^ i * (2 * (n / 2)) := by rw [← this]
            _ = 2 ^ (i + 1) * (n / 2) := by ring
        rw [e]; exact hr

lemma mem_sqTab {b : CB} {z : ℂ} (hb : b.Mem z) {len j : ℕ} (hj : j ≤ len) :
    (aget (sqTab b len) j).Mem (z ^ (2 ^ j)) := by
  unfold sqTab
  rw [aget_iterArr _ _ hj]
  clear hj
  induction j with
  | zero => simpa [iterFn] using hb
  | succ j ih =>
    have e : z ^ (2 ^ (j + 1)) = z ^ (2 ^ j) * z ^ (2 ^ j) := by
      rw [← pow_add]; congr 1; rw [pow_succ]; ring
    rw [iterFn, e]
    exact CB.mem_mul ih ih

lemma mem_piR : piR.Mem π := by
  have h := SQCert.checkPi_ok
  unfold checkPi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, h3⟩, h4⟩ := h
  set p : ℝ := (piR.mid : ℝ) / 2 ^ 128 with hp
  have hmid : (piR.mid : ℝ) = p * 2 ^ 128 := by rw [hp]; field_simp
  have h0 : (⟨0, piR.mid, 0⟩ : CB).Mem ((p : ℂ) * I) := by
    unfold CB.Mem
    have : (p : ℂ) * I * 2 ^ 128 - (((0 : ℤ) : ℂ) + (piR.mid : ℂ) * I) = 0 := by
      have e : (piR.mid : ℂ) = (p : ℂ) * 2 ^ 128 := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hmid
        push_cast at this; exact this
      rw [e]; push_cast; ring
    rw [this]; simp
  have h1 := CB.mem_add (mem_cbexp h0) CB.mem_one
  set w := (cbexp ⟨0, piR.mid, 0⟩).add CB.one with hwdef
  have h2 : ‖Complex.exp ((p : ℂ) * I) + 1‖ * 2 ^ 128 ≤ (4096 : ℝ) := by
    have h5 := norm_le_norm_add_norm_sub' ((Complex.exp ((p : ℂ) * I) + 1) * 2 ^ 128)
      ((w.re : ℂ) + w.im * I)
    have e2 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [norm_mul, e2] at h5
    refine h5.trans ((add_le_add (CB.norm_mid_le w) h1).trans ?_)
    exact_mod_cast hw
  have hp3 : (3 : ℝ) ≤ p := by
    have : ((3 * unit : ℤ) : ℝ) ≤ (piR.mid : ℝ) := by exact_mod_cast h3
    push_cast [unit_cast] at this
    rw [hp, le_div_iff₀ (by positivity)]; exact this
  have hp4 : p ≤ 4 := by
    have : (piR.mid : ℝ) ≤ ((4 * unit : ℤ) : ℝ) := by exact_mod_cast h4
    push_cast [unit_cast] at this
    rw [hp, div_le_iff₀ (by positivity)]; exact this
  set θ := p - π with hθ
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]
  have e : Complex.exp ((p : ℂ) * I) + 1 = -(Complex.exp (I * (θ : ℂ)) - 1) := by
    have : (p : ℂ) * I = π * I + I * θ := by rw [hθ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [e, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs] at h2
  have hsin : |θ| / 2 ≤ |2 * Real.sin (θ / 2)| := by
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x / 2 ≤ 2 * Real.sin (x / 2) := by
      intro x hx hx1
      have hj := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith [Real.pi_gt_three])
      have hpi : (1 : ℝ) / 2 ≤ 2 / π := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      have h7 := mul_le_mul_of_nonneg_right hpi (show (0 : ℝ) ≤ x / 2 by linarith)
      linarith
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
      exact (key θ h (by rwa [abs_of_nonneg h] at hθ1)).trans (le_abs_self _)
    · rw [abs_of_nonpos h]
      have := key (-θ) (by linarith) (by rwa [abs_of_nonpos h] at hθ1)
      rw [neg_div, Real.sin_neg] at this
      have h7 := neg_le_abs (2 * Real.sin (θ / 2))
      linarith
  have h6 : |θ| * 2 ^ 128 ≤ 8192 := by
    have h7 := mul_le_mul_of_nonneg_right hsin (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
    have h8 := h7.trans h2
    linarith
  unfold RB.Mem
  have e3 : π * 2 ^ 128 - (piR.mid : ℝ) = -(θ * 2 ^ 128) := by rw [hmid, hθ]; ring
  rw [e3, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
  refine h6.trans ?_
  have : piR.rad = 8192 := rfl
  rw [this]; norm_num

lemma mem_exact (m : ℤ) : (RB.exact m).Mem ((m : ℝ) / 2 ^ 128) := by
  unfold RB.Mem RB.exact
  dsimp only
  rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 128 ≠ 0), sub_self, abs_zero]
  simp

end SQC
