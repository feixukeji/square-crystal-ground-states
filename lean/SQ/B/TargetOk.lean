import SQ.B.Target

/-!
# The targets of theorem B satisfy the interface of the sign checker
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ

lemma fin4_cases : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

/-! ### A shift expansion -/

lemma Iint_shift (m : ℤ) (J : ℕ) {y h w : ℝ} (hy : 0 < y) (hyh : 0 < y + h) (hw : |h| ≤ w) :
    |Iint m (y + h) 0 - ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Iint (m + j) y 0| ≤
      (π * w) ^ J / J.factorial * Iint (m + J) (min y (y + h)) 0 := by
  have hπ := Real.pi_pos
  have hmin : 0 < min y (y + h) := lt_min hy hyh
  have hint : ∀ j : ℕ, IntegrableOn (fun u => (-(π * h)) ^ j / j.factorial * Ig (m + j) y 0 u)
      (Ioi 1) := fun j => (integrable_Ig _ hy le_rfl).const_mul _
  have hsum : ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Iint (m + j) y 0 =
      ∫ u in Ioi (1 : ℝ), ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Ig (m + j) y 0 u := by
    rw [integral_finsetSum _ (fun j _ => hint j)]
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul]; rfl)
  rw [hsum]
  unfold Iint
  rw [← integral_sub (integrable_Ig _ hyh le_rfl) (integrable_finsetSum _ (fun j _ => hint j)),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_Ig _ hmin le_rfl).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  set x : ℝ := -(π * h) * u with hx
  have hpow : ∀ j : ℕ, u ^ (((m + j : ℤ) : ℝ) - 1 / 2) = u ^ ((m : ℝ) - 1 / 2) * u ^ j := by
    intro j
    rw [show (((m + j : ℤ) : ℝ) - 1 / 2) = ((m : ℝ) - 1 / 2) + (j : ℝ) by push_cast; ring,
      Real.rpow_add hu0, Real.rpow_natCast]
  have e0 : ∀ (k : ℤ) (z : ℝ), Ig k z 0 u = u ^ ((k : ℝ) - 1 / 2) * Real.exp (-π * z * u) := by
    intro k z; unfold Ig; rw [mul_zero, zero_div, sub_zero]
  set A : ℝ := u ^ ((m : ℝ) - 1 / 2) * Real.exp (-π * y * u) with hA
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
  have e1 : Ig m (y + h) 0 u = A * Real.exp x := by
    rw [e0, hA, mul_assoc (u ^ ((m : ℝ) - 1 / 2)), ← Real.exp_add, hx]
    congr 2; ring
  have e2 : ∑ j ∈ Finset.range J, (-(π * h)) ^ j / j.factorial * Ig (m + j) y 0 u =
      A * ∑ j ∈ Finset.range J, x ^ j / j.factorial := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [e0, hpow, hA, hx, mul_pow]
    ring
  rw [e1, e2, ← mul_sub, norm_mul, Real.norm_of_nonneg hA0, Real.norm_eq_abs]
  have h3 := abs_exp_sub_sum J x
  have h4 : |x| ≤ π * w * u := by
    rw [hx, abs_mul, abs_neg, abs_mul, abs_of_pos hπ, abs_of_pos hu0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hπ.le) hu0.le
  have h5 : max 1 (Real.exp x) = Real.exp (π * y * u - π * min y (y + h) * u) := by
    have e : π * y * u - π * min y (y + h) * u = max 0 x := by
      rcases le_total 0 h with h0 | h0
      · have hx0 : x ≤ 0 := by
          rw [hx]
          exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hu0.le
        rw [min_eq_left (by linarith), max_eq_left hx0, sub_self]
      · have hx0 : 0 ≤ x := by
          rw [hx]
          exact mul_nonneg (by nlinarith) hu0.le
        rw [min_eq_right (by linarith), max_eq_right hx0, hx]
        ring
    rw [e, Real.exp_monotone.map_max, Real.exp_zero]
  have e3 : (π * w) ^ J / J.factorial * Ig (m + J) (min y (y + h)) 0 u =
      A * ((π * w * u) ^ J / J.factorial * Real.exp (π * y * u - π * min y (y + h) * u)) := by
    have e : Real.exp (-π * min y (y + h) * u) =
        Real.exp (-π * y * u) * Real.exp (π * y * u - π * min y (y + h) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e0, hpow, hA, e, mul_pow (π * w)]
    ring
  rw [e3]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) hA0
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h4 _) (Nat.cast_nonneg _)

/-! ### The data -/

section Data

variable (D : DataB)

noncomputable def dminR : ℝ := (D.an : ℝ) / D.ad
noncomputable def dmaxR : ℝ := (D.bn : ℝ) / D.bd
noncomputable def dcR : ℝ := (dminR D ^ 2 + dmaxR D ^ 2) / 2
noncomputable def wR : ℝ := (dmaxR D ^ 2 - dminR D ^ 2) / 2
noncomputable def thB (a : Fin 4) : ℝ := ((D.th a).1 : ℝ) / (D.th a).2

/-- the conditions on the parameters -/
structure DataOk : Prop where
  txd : 0 < D.txd
  txn : 0 < D.txn
  tx : D.txn < D.txd
  tyd : 0 < D.tyd
  tyn : 0 < D.tyn
  ty : D.tyn < D.tyd
  an : 0 < D.an
  ad : 0 < D.ad
  bd : 0 < D.bd
  lt : D.an * D.bd < D.bn * D.ad
  quarter : D.ad ≤ 4 * D.an
  one : D.bn ≤ D.bd
  M2 : 100 ≤ D.M2
  M2' : D.M2 ≤ 250

variable {D}

lemma DataOk.ofCheck (h : checkFreesB D = true) : DataOk D := by
  unfold checkFreesB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, a⟩, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩, l⟩, n⟩, m⟩, o⟩ := h
  exact ⟨a, c, b, d, f, e, g, i, j, k, l, n, m, o⟩

lemma DataOk.th_pos (h : DataOk D) (a : Fin 4) :
    0 < (D.th a).2 ∧ 0 < (D.th a).1 ∧ (D.th a).1 < (D.th a).2 := by
  unfold DataB.th
  split
  · exact ⟨h.txd, h.txn, h.tx⟩
  · exact ⟨h.tyd, h.tyn, h.ty⟩

lemma DataOk.thB_mem (h : DataOk D) (a : Fin 4) : 0 < thB D a ∧ thB D a < 1 := by
  obtain ⟨h1, h2, h3⟩ := h.th_pos a
  have e1 : (0 : ℝ) < (D.th a).2 := by exact_mod_cast h1
  unfold thB
  refine ⟨div_pos (by exact_mod_cast h2) e1, ?_⟩
  rw [div_lt_one e1]; exact_mod_cast h3

lemma DataOk.dmin_ge (h : DataOk D) : 1 / 4 ≤ dminR D := by
  unfold dminR
  have h1 : (0 : ℝ) < D.ad := by exact_mod_cast h.ad
  have h2 : (D.ad : ℝ) ≤ 4 * D.an := by exact_mod_cast h.quarter
  rw [div_le_div_iff₀ (by norm_num) h1]; linarith

lemma DataOk.d_lt (h : DataOk D) : dminR D < dmaxR D := by
  unfold dminR dmaxR
  have h1 : (0 : ℝ) < D.ad := by exact_mod_cast h.ad
  have h2 : (0 : ℝ) < D.bd := by exact_mod_cast h.bd
  rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast h.lt

lemma DataOk.w_pos (h : DataOk D) : 0 < wR D := by
  unfold wR
  have h1 := h.dmin_ge
  have h2 := h.d_lt
  nlinarith

lemma DataOk.dc_mem (h : DataOk D) : D.dc.Mem (dcR D) := by
  have h1 : (D.ad : ℝ) ≠ 0 := by have := h.ad; positivity
  have h2 : (D.bd : ℝ) ≠ 0 := by have := h.bd; positivity
  have q : 0 < 2 * D.ad ^ 2 * D.bd ^ 2 := by
    have := h.ad; have := h.bd; positivity
  refine cast (congrArg _ ?_) (RB.mem_ofFrac _ q)
  unfold dcR dminR dmaxR; push_cast; field_simp

lemma DataOk.wd_mem (h : DataOk D) : D.wd.Mem (wR D) := by
  have h1 : (D.ad : ℝ) ≠ 0 := by have := h.ad; positivity
  have h2 : (D.bd : ℝ) ≠ 0 := by have := h.bd; positivity
  have q : 0 < 2 * D.ad ^ 2 * D.bd ^ 2 := by
    have := h.ad; have := h.bd; positivity
  refine cast (congrArg _ ?_) (RB.mem_ofFrac _ q)
  unfold wR dminR dmaxR; push_cast; field_simp

lemma DataOk.dlo_mem (h : DataOk D) : D.dlo.Mem (dminR D ^ 2) := by
  have q : 0 < D.ad ^ 2 := by have := h.ad; positivity
  refine cast (congrArg _ ?_) (RB.mem_ofFrac _ q)
  unfold dminR; push_cast; rw [div_pow]

lemma DataOk.dmax_le (h : DataOk D) : dmaxR D ≤ 1 := by
  unfold dmaxR
  have h2 : (0 : ℝ) < D.bd := by exact_mod_cast h.bd
  rw [div_le_one h2]; exact_mod_cast h.one

lemma DataOk.dc_bounds (h : DataOk D) : dminR D ^ 2 ≤ dcR D ∧ dcR D ≤ 1 ∧ dcR D - wR D = dminR D ^ 2 ∧
    1 / 16 ≤ dminR D ^ 2 ∧ wR D ≤ 1 := by
  have h1 := h.dmin_ge
  have h2 := h.d_lt
  have h3 := h.dmax_le
  have h4 : dminR D ^ 2 ≤ dmaxR D ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
  have h5 : dmaxR D ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h3
  have h6 : 1 / 16 ≤ dminR D ^ 2 := by nlinarith
  unfold dcR wR
  refine ⟨by linarith, by linarith, by ring, h6, by linarith⟩

/-! ### Cell quantities -/

lemma mem_frac4096 (n : ℕ) : (RB.ofFrac n 4096).Mem ((n : ℝ) / 4096) := by
  simpa using RB.mem_ofFrac (n : ℤ) (q := 4096) (by norm_num)

lemma DataOk.pr_mem (rn : ℕ) : (piR * RB.ofFrac rn 4096).Mem (π * ((rn : ℝ) / 4096)) :=
  RB.mem_mul mem_piR (mem_frac4096 rn)

lemma DataOk.ex_mem (h : DataOk D) (a : Fin 4) (rn K i : ℕ) (hi : i ≤ K) :
    (aget (cellB D a rn K).ex i).Mem
      ((π * thB D a * ((rn : ℝ) / 4096)) ^ i / i.factorial) := by
  obtain ⟨h1, -, -⟩ := h.th_pos a
  unfold cellB
  dsimp only
  refine mem_powDiv ?_ K i hi
  have h2 := RB.mem_divNat h1 (RB.mem_mulInt ((D.th a).1 : ℤ) (DataOk.pr_mem rn))
  refine cast (congrArg _ ?_) h2
  unfold thB; push_cast; ring

lemma DataOk.t_mem (a : Fin 4) (rn K i : ℕ) (hi : i ≤ K + 1) :
    (aget (cellB D a rn K).t i).Mem ((π * ((rn : ℝ) / 4096)) ^ i / i.factorial) := by
  unfold cellB
  dsimp only
  exact mem_powDiv (DataOk.pr_mem rn) (K + 1) i hi

lemma DataOk.expB_mem (h : DataOk D) (a : Fin 4) (yn : ℕ) :
    (expB D a yn).Mem (Real.exp (-(π * (1 - thB D a) * ((yn : ℝ) / 4096)))) := by
  obtain ⟨h1, -, -⟩ := h.th_pos a
  have h1R : ((D.th a).2 : ℝ) ≠ 0 := by positivity
  unfold expB
  dsimp only
  refine mem_rbexp (RB.mem_neg ?_)
  have q : 0 < (D.th a).2 * 4096 := by positivity
  have h2 := RB.mem_mul mem_piR
    (RB.mem_ofFrac ((((D.th a).2 : ℤ) - (D.th a).1) * yn) q)
  refine cast (congrArg _ ?_) h2
  unfold thB; push_cast; field_simp

/-- balls around numbers `≥ 1/4096` with a small radius are positive -/
lemma pos_of_small {y : RB} {η : ℝ} (hy : y.Mem η) (hη : 1 / 4096 ≤ η) (hr : y.rad < 2 ^ 100) :
    y.pos = true := by
  unfold RB.pos
  rw [decide_eq_true_eq]
  unfold RB.Mem at hy
  have h1 := (abs_le.mp hy).2
  have h2 : (2 : ℝ) ^ 116 ≤ η * 2 ^ 128 := by
    have h3 : (2 : ℝ) ^ 116 = 1 / 4096 * 2 ^ 128 := by norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right hη (by positivity)
  have h4 : (y.rad : ℝ) < 2 ^ 100 := by exact_mod_cast hr
  have h5 : (y.rad : ℝ) < (y.mid : ℝ) := by
    have : (2 : ℝ) * 2 ^ 100 ≤ 2 ^ 116 := by norm_num
    linarith
  exact_mod_cast h5

lemma rad_piR_mul {y : RB} {η : ℝ} (hy : y.Mem η) (h0 : 0 ≤ η) (h2 : η ≤ 2 ^ 20) (hr : y.rad ≤ 16) :
    (piR * y).rad < 2 ^ 100 := by
  have hm : y.mid.natAbs ≤ 2 ^ 149 := by
    unfold RB.Mem at hy
    have h1 := abs_le.mp hy
    have h3 : (y.rad : ℝ) ≤ 16 := by exact_mod_cast hr
    have h4 : η * 2 ^ 128 ≤ 2 ^ 148 := by
      have : (2 : ℝ) ^ 148 = 2 ^ 20 * 2 ^ 128 := by rw [← pow_add]
      rw [this]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h5 : 0 ≤ η * 2 ^ 128 := by positivity
    have h6 : (2 : ℝ) ^ 148 + 16 ≤ 2 ^ 149 := by norm_num
    have h7 : |(y.mid : ℝ)| ≤ 2 ^ 149 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at h7
    exact_mod_cast h7
  show (piR.mid.natAbs * y.rad + y.mid.natAbs * piR.rad + piR.rad * y.rad) >>> (128 : ℕ) + 2 < 2 ^ 100
  have e1 : piR.mid.natAbs ≤ 2 ^ 130 := by decide
  have e2 : piR.rad ≤ 2 ^ 22 := by decide
  have h : piR.mid.natAbs * y.rad + y.mid.natAbs * piR.rad + piR.rad * y.rad ≤
      2 ^ 130 * 16 + 2 ^ 149 * 2 ^ 22 + 2 ^ 22 * 16 :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul e1 hr) (Nat.mul_le_mul hm e2))
      (Nat.mul_le_mul e2 hr)
  rw [Nat.shiftRight_eq_div_pow]
  have h2 := Nat.div_le_div_right (c := 2 ^ 128) h
  have h3 : (2 ^ 130 * 16 + 2 ^ 149 * 2 ^ 22 + 2 ^ 22 * 16) / 2 ^ 128 + 2 < 2 ^ 100 := by norm_num
  omega

lemma pos_piR_mul {y : RB} {η : ℝ} (hy : y.Mem η) (h1 : 1 / 4096 ≤ η) (h2 : η ≤ 2 ^ 20)
    (hr : y.rad ≤ 16) : (piR * y).pos = true := by
  have h0 : (0 : ℝ) ≤ η := le_trans (by norm_num) h1
  refine pos_of_small (RB.mem_mul mem_piR hy) ?_ (rad_piR_mul hy h0 h2 hr)
  exact h1.trans (le_mul_of_one_le_left h0 (by linarith [Real.pi_gt_three]))

/-- the hypotheses on a centre `y` -/
structure YOk (y : RB) (η : ℝ) : Prop where
  mem : y.Mem η
  lo : 1 / 4096 ≤ η
  rad : y.rad ≤ 16

lemma YOk.pos {y : RB} {η : ℝ} (h : YOk y η) : y.pos = true :=
  pos_of_small h.mem h.lo (lt_of_le_of_lt h.rad (by norm_num))

lemma YOk.eta_pos {y : RB} {η : ℝ} (h : YOk y η) : 0 < η := lt_of_lt_of_le (by norm_num) h.lo

lemma ratio_mem {rn : ℕ} {y : RB} {η : ℝ} (h : YOk y η) :
    (ratioB rn y).Mem (((rn : ℝ) / 4096) / η) := by
  unfold ratioB
  rw [div_eq_mul_inv]
  exact RB.mem_mul (mem_frac4096 rn) (RB.mem_inv h.mem h.pos)

lemma YOk.g0 {y : RB} {η : ℝ} (h : YOk y η) : (g0B y).Mem (gm 0 η 0) := by
  have e := gm_neg_nat 0 η
  rw [Nat.cast_zero, neg_zero] at e
  rw [e]
  exact mem_g0B h.lo h.mem

lemma iterFn_zero' {α : Type} (x : α) (f : ℕ → α → α) : iterFn x f 0 = x := rfl
lemma iterFn_succ' {α : Type} (x : α) (f : ℕ → α → α) (n : ℕ) :
    iterFn x f (n + 1) = f n (iterFn x f n) := rfl

lemma YOk.gUp {y : RB} {η : ℝ} (h : YOk y η) (hhi : η ≤ 2 ^ 20) (j : ℕ) :
    (gUp y j).Mem (gm j η 0) := by
  unfold SQC.gUp
  induction j with
  | zero =>
    rw [iterFn_zero']
    exact h.g0
  | succ j ih =>
    rw [iterFn_succ']
    have hz := RB.mem_mul mem_piR h.mem
    have hinv := RB.mem_inv hz (pos_piR_mul h.mem h.lo hhi h.rad)
    have h2 := RB.mem_mul (RB.mem_add
      (RB.mem_divNat two_pos (RB.mem_mulInt (2 * j + 1) ih)) mem_ofInt_one) hinv
    refine cast (congrArg _ ?_) h2
    have hη := h.eta_pos.ne'
    have hπ := Real.pi_pos.ne'
    rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring,
      gm_succ _ h.eta_pos le_rfl]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, Real.exp_zero]
    push_cast
    field_simp
    try ring

/-- the integrals at the centre `y`, `c = 0`, with the powers of `πρ` -/
lemma YOk.h0B {D : DataB} {a : Fin 4} {rn K K' : ℕ} {y : RB} {η : ℝ} (h : YOk y η) (hK : K ≤ K' + 2)
    (m : ℕ) (hm : m < K) :
    (aget (h0B (cellB D a rn K') y (ratioB rn y) K) m).Mem
      (gm m η 0 * ((π * ((rn : ℝ) / 4096)) ^ m / m.factorial)) := by
  have e := mem_eUp (j := 0) (K := K) h.eta_pos h.g0 (ratio_mem (rn := rn) h)
    (fun k hk => DataOk.t_mem (D := D) a rn K' k (by omega)) m hm
  rw [Nat.cast_zero, add_zero] at e
  show (aget (eUp 0 (g0B y) (ratioB rn y) (cellB D a rn K').t K) m).Mem _
  exact e

end Data

end SQC

namespace SQC

open SQ

/-! ### The exact coefficients -/

section Coeff

variable (D : DataB)

noncomputable def exR (a : Fin 4) (ρ : ℝ) (i : ℕ) : ℝ := (π * thB D a * ρ) ^ i / i.factorial

noncomputable def hR (y ρ : ℝ) (m : ℕ) : ℝ := gm m y 0 * ((π * ρ) ^ m / m.factorial)

/-- `(πw)^j/j!` -/
noncomputable def wjR (j : ℕ) : ℝ := (π * wR D) ^ j / j.factorial

noncomputable def fR (a : Fin 4) (j m : ℕ) (y ρ : ℝ) : ℝ :=
  if a = 0 then (if j = 0 then (-1) ^ m * hR y ρ m else 0)
  else if a = 1 then
    (-1) ^ (m + j) * (gm ((m + j : ℕ) : ℤ) (y + dcR D) 0 * ((π * ρ) ^ m / m.factorial) *
      wjR D j * Real.exp (-(π * dcR D)))
  else
    let v := if j = 0 then (-1) ^ m * hR y ρ m else 0
    let w := (-1) ^ (m + j) * (gm ((m : ℤ) - j) y (dcR D) * ((π * ρ) ^ m / m.factorial) * wjR D j)
    if a = 2 then -(v + w) else -(v - w)

noncomputable def E0 (a : Fin 4) (y : ℝ) : ℝ := Real.exp (-(π * (1 - thB D a) * y))

noncomputable def βR (a : Fin 4) (j k : ℕ) (y ρ : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1), exR D a ρ i * fR D a j (k - i) y ρ) * E0 D a y

variable {D}

lemma yok_y0 {cn : ℕ} (h : 0 < cn) : YOk (RB.ofFrac cn 4096) ((cn : ℝ) / 4096) := by
  refine ⟨mem_frac4096 cn, ?_, (by show (1 : ℕ) ≤ 16; norm_num)⟩
  have : (1 : ℝ) ≤ cn := by exact_mod_cast h
  exact div_le_div_of_nonneg_right this (by norm_num)

lemma yok_add {y s : RB} {η σ : ℝ} (h : YOk y η) (hr : y.rad ≤ 1) (hs : s.Mem σ) (hsr : s.rad ≤ 1)
    (h0 : 0 ≤ σ) : YOk (y + s) (η + σ) := by
  refine ⟨RB.mem_add h.mem hs, le_add_of_le_of_nonneg h.lo h0, ?_⟩
  show y.rad + s.rad ≤ 16
  omega

lemma y0_le {cn : ℕ} (h : cn < 2 ^ 20) : (cn : ℝ) / 4096 ≤ 2 ^ 19 := by
  have : (cn : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h.le
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
  exact this.trans (by norm_num)

lemma DataOk.wj_mem (h : DataOk D) (n j : ℕ) (hj : j ≤ n) :
    (aget (powDiv (piR * D.wd) n) j).Mem (wjR D j) :=
  mem_powDiv (RB.mem_mul mem_piR h.wd_mem) n j hj

lemma DataOk.yok_dc (h : DataOk D) {cn : ℕ} (h0 : 0 < cn) :
    YOk (RB.ofFrac cn 4096 + D.dc) ((cn : ℝ) / 4096 + dcR D) := by
  obtain ⟨a, b, -, d, -⟩ := h.dc_bounds
  exact yok_add (yok_y0 h0) le_rfl h.dc_mem le_rfl (le_trans (by norm_num) (d.trans a))

lemma DataOk.yok_dlo (h : DataOk D) {cn : ℕ} (h0 : 0 < cn) :
    YOk (RB.ofFrac cn 4096 + D.dlo) ((cn : ℝ) / 4096 + dminR D ^ 2) := by
  obtain ⟨a, b, -, d, -⟩ := h.dc_bounds
  exact yok_add (yok_y0 h0) le_rfl h.dlo_mem le_rfl (le_trans (by norm_num) d)

lemma mem_jetB (h : DataOk D) (a : Fin 4) {j cn rn K : ℕ} (hj : j ≤ D.J) (h0 : 0 < cn)
    (h2 : cn < 2 ^ 20) (i : ℕ) (hi : i < K) :
    (aget (jetB D j a cn rn K) i).Mem (βR D a j i ((cn : ℝ) / 4096) ((rn : ℝ) / 4096)) := by
  set y : ℝ := (cn : ℝ) / 4096 with hy
  set ρ : ℝ := (rn : ℝ) / 4096 with hρ
  have hy0 := yok_y0 h0
  rw [← hy] at hy0
  have hex : ∀ i < K, (aget (cellB D a rn K).ex i).Mem (exR D a ρ i) := fun i hi =>
    h.ex_mem a rn K i hi.le
  have ht : ∀ k ≤ K + 1, (aget (cellB D a rn K).t k).Mem ((π * ρ) ^ k / k.factorial) :=
    fun k hk => DataOk.t_mem a rn K k hk
  have hh : ∀ m < K, (aget (h0B (cellB D a rn K) (RB.ofFrac cn 4096)
      (ratioB rn (RB.ofFrac cn 4096)) K) m).Mem (hR y ρ m) := fun m hm =>
    hy0.h0B (D := D) (a := a) (rn := rn) (K' := K) (by omega) m hm
  have he0 : (expB D a cn).Mem (E0 D a y) := h.expB_mem a cn
  have hwj : (aget (powDiv (piR * D.wd) (D.J + 1)) j).Mem (wjR D j) := h.wj_mem _ j (by omega)
  have hmain : ∀ (f : Array RB), (∀ m < K, (aget f m).Mem (fR D a j m y ρ)) →
      (aget (memo K (fun k => aget (cauchyEx (cellB D a rn K).ex f K) k * expB D a cn)) i).Mem
        (βR D a j i y ρ) := by
    intro f hf
    rw [aget_memo _ hi]
    exact RB.mem_mul (mem_cauchyEx hex hf i hi) he0
  unfold jetB
  dsimp only
  refine hmain _ (fun m hm => ?_)
  unfold fR
  rcases (fin4_cases a) with ha | ha | ha | ha
  · rw [if_pos (show (a : ℕ) = 0 by rw [ha]; rfl), if_pos ha]
    by_cases hj0 : j = 0
    · rw [if_pos hj0, if_pos hj0, aget_memo _ hm]
      exact mem_sgnPow _ (hh m hm)
    · rw [if_neg hj0, if_neg hj0, aget_memo _ hm]
      exact RB.mem_zero
  · have hn0 : ¬ (a : ℕ) = 0 := by rw [ha]; decide
    have hn1 : (a : ℕ) = 1 := by rw [ha]; rfl
    have ha0 : a ≠ 0 := by rw [ha]; decide
    rw [if_neg hn0, if_pos hn1, if_neg ha0, if_pos ha, aget_memo _ hm]
    have hy1 := h.yok_dc h0
    rw [← hy] at hy1
    have hhi : y + dcR D ≤ 2 ^ 20 := by
      have h3 : y ≤ 2 ^ 19 := y0_le h2
      have h4 := h.dc_bounds.2.1
      have : (2 : ℝ) ^ 19 + 1 ≤ 2 ^ 20 := by norm_num
      linarith
    have he := mem_eUp (j := j) (K := K) hy1.eta_pos (hy1.gUp hhi j) (ratio_mem (rn := rn) hy1)
      (fun k hk => ht k (by omega)) m hm
    have heb : (rbexp (-(piR * D.dc))).Mem (Real.exp (-(π * dcR D))) :=
      mem_rbexp (RB.mem_neg (RB.mem_mul mem_piR h.dc_mem))
    refine mem_sgnPow _ (RB.mem_mul (RB.mem_mul ?_ hwj) heb)
    rw [Nat.cast_add]
    exact he
  all_goals
    have hn0 : ¬ (a : ℕ) = 0 := by rw [ha]; decide
    have hn1 : ¬ (a : ℕ) = 1 := by rw [ha]; decide
    have ha0 : a ≠ 0 := by rw [ha]; decide
    have ha1 : a ≠ 1 := by rw [ha]; decide
    rw [if_neg hn0, if_neg hn1, if_neg ha0, if_neg ha1, aget_memo _ hm]
    have hpc : (piR * D.dc).Mem (π * dcR D) := RB.mem_mul mem_piR h.dc_mem
    have hκ : 0 ≤ dcR D := by
      obtain ⟨a', -, -, d', -⟩ := h.dc_bounds
      exact le_trans (by norm_num) (d'.trans a')
    have hgs : ∀ n ≤ nS + D.J + 2, (aget (gSeq (piR * RB.ofFrac cn 4096) (g0B (RB.ofFrac cn 4096))
        (nS + D.J + 3)) n).Mem (Gh n (π * y)) := fun n hn =>
      mem_gSeq (mul_pos Real.pi_pos hy0.eta_pos) (RB.mem_mul mem_piR hy0.mem)
        (mem_g0B hy0.lo hy0.mem) _ n (by omega)
    have hgneg : ∀ p < D.J + 2, (aget (memo (D.J + 2) (fun p => gNegC (piR * D.dc)
        (gSeq (piR * RB.ofFrac cn 4096) (g0B (RB.ofFrac cn 4096)) (nS + D.J + 3)) p)) p).Mem
        (gm (-(p : ℤ)) y (dcR D)) := by
      intro p hp
      rw [aget_memo _ hp]
      exact mem_gNegC hy0.eta_pos hκ hpc (fun n hn => hgs n (by omega))
    have g00 := hgneg 0 (by omega)
    have g01 := hgneg 1 (by omega)
    rw [Nat.cast_zero, neg_zero] at g00
    rw [Nat.cast_one] at g01
    have hec : (rbexp (-(piR * D.dc))).Mem (Real.exp (-(π * dcR D))) :=
      mem_rbexp (RB.mem_neg hpc)
    have hpr : (cellB D a rn K).pr.Mem (π * ρ) := DataOk.pr_mem rn
    have hhc := fun m hm => mem_hUp (K := K) hy0.eta_pos hκ g00 g01 hpc hec
      (ratio_mem (rn := rn) hy0) hpr (fun k hk => ht k (by omega)) m hm
    have hw := mem_wCo (c := cellB D a rn K) (j := j) (k := m) (K := K)
      (ht := fun n hn => ht n (by omega)) hhc (fun p hp => hgneg p (by omega)) hwj hm
    have hv : (aget (if j = 0 then
          memo K (fun k => sgnPow k (aget (h0B (cellB D a rn K) (RB.ofFrac cn 4096)
            (ratioB rn (RB.ofFrac cn 4096)) K) k))
        else memo K (fun _ => RB.zero)) m).Mem (if j = 0 then (-1) ^ m * hR y ρ m else 0) := by
      by_cases hj0 : j = 0
      · rw [if_pos hj0, if_pos hj0, aget_memo _ hm]
        exact mem_sgnPow _ (hh m hm)
      · rw [if_neg hj0, if_neg hj0, aget_memo _ hm]
        exact RB.mem_zero
    dsimp only
  · rw [if_pos (show (a : ℕ) = 2 by rw [ha]; rfl), if_pos ha]
    exact RB.mem_neg (RB.mem_add hv hw)
  · rw [if_neg (show ¬ (a : ℕ) = 2 by rw [ha]; decide), if_neg (show a ≠ 2 by rw [ha]; decide)]
    exact RB.mem_neg (RB.mem_sub hv hw)

/-! ### The parameter remainder -/

lemma inJ_eq (δ : ℝ) (a : Fin 4) (m : ℕ) (x : ℝ) :
    inJ δ a m x = if a = 0 then Ic 0 0 m x else if a = 1 then Ic 0 0 m x
      else if a = 2 then Ic 0 0 m x + Ic 0 δ m x else Ic 0 0 m x - Ic 0 δ m x := by
  fin_cases a <;> rfl

lemma Ic_mul_pow (δ y ρ : ℝ) (m : ℕ) :
    Ic 0 δ m y * ρ ^ m = (-1) ^ m * ((π * ρ) ^ m / m.factorial) * Iint m y δ := by
  unfold Ic
  rw [zero_add, neg_pow π, mul_pow]
  ring

/-- the `j`-th parameter coefficients sum to the value up to the remainder -/
noncomputable def HR (a : Fin 4) (m : ℕ) (y ρ : ℝ) : ℝ :=
  if a = 0 then 0
  else if a = 1 then
    gm ((m + (D.J + 1) : ℕ) : ℤ) (y + dminR D ^ 2) 0 * ((π * ρ) ^ m / m.factorial) *
      Real.exp (-(π * dminR D ^ 2))
  else hR y ρ m

lemma param_bound (h : DataOk D) (a : Fin 4) (m : ℕ) {y ρ d : ℝ} (hy : 0 < y) (hρ : 0 ≤ ρ)
    (hd : dminR D ^ 2 ≤ d ^ 2) (hd' : d ^ 2 ≤ dmaxR D ^ 2) :
    |sgT a * (inJ (d ^ 2) a m (y + shT (d ^ 2) a) * ρ ^ m) -
        Real.exp (-(π * y)) * ∑ j ∈ Finset.range (D.J + 1),
          ((d ^ 2 - dcR D) / wR D) ^ j * fR D a j m y ρ| ≤
      Real.exp (-(π * y)) * (wjR D (D.J + 1) * HR (D := D) a m y ρ) := by
  have hπ := Real.pi_pos
  have hw0 := h.w_pos
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.dc_bounds
  set δ : ℝ := d ^ 2 with hδ
  set u : ℝ := (δ - dcR D) / wR D with hu
  set t : ℝ := wR D * u with ht
  have htd : t = δ - dcR D := by
    rw [ht, hu]; field_simp
  have htw : |t| ≤ wR D := by
    have e1 : dcR D + wR D = dmaxR D ^ 2 := by unfold dcR wR; ring
    rw [htd, abs_le]; constructor <;> linarith
  set T : ℝ := (π * ρ) ^ m / m.factorial with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h1m : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have habs1 : ∀ x : ℝ, |(-1 : ℝ) ^ m * x| = |x| := fun x => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- the order zero term `v`
  have hv : ∑ j ∈ Finset.range (D.J + 1), u ^ j *
        (if j = 0 then (-1 : ℝ) ^ m * hR y ρ m else 0) = (-1) ^ m * hR y ρ m := by
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl, pow_zero, one_mul]
    · intro j _ hj; rw [if_neg hj, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  have hh : Real.exp (-(π * y)) * hR y ρ m = T * Iint m y 0 := by
    unfold hR
    rw [Iint_eq_gm (m : ℤ) y 0, ← hT]; ring
  -- the sum of the `W` terms
  have hW : Real.exp (-(π * y)) * ∑ j ∈ Finset.range (D.J + 1), u ^ j *
        ((-1) ^ (m + j) * (gm ((m : ℤ) - j) y (dcR D) * T * wjR D j)) =
      (-1) ^ m * T * ∑ j ∈ Finset.range (D.J + 1),
        (-(π * t)) ^ j / j.factorial * Iint ((m : ℤ) - j) y (dcR D) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Iint_eq_gm ((m : ℤ) - j) y (dcR D)]
    unfold wjR
    rw [ht, pow_add, neg_pow (π * (wR D * u)), show π * (wR D * u) = (π * wR D) * u by ring,
      mul_pow (π * wR D)]
    ring
  have hdc : 0 ≤ dcR D := le_trans (by norm_num) (b4.trans b1)
  have hδ0 : 0 ≤ δ := by positivity
  have hexpand := Iint_expand (m : ℤ) (D.J + 1) (c := dcR D) (h := t) (w := wR D) hy hdc
    (by rw [htd]; linarith) htw
  rw [show dcR D + t = δ by rw [htd]; ring] at hexpand
  have hmono : Iint ((m : ℤ) - (D.J + 1 : ℕ)) y (min (dcR D) δ) ≤ Iint m y 0 :=
    Iint_mono (by omega) hy le_rfl le_rfl (le_min hdc hδ0)
  set S := ∑ j ∈ Finset.range (D.J + 1),
    (-(π * t)) ^ j / j.factorial * Iint ((m : ℤ) - j) y (dcR D) with hS
  have hRb : |Iint m y δ - S| ≤ wjR D (D.J + 1) * Iint m y 0 := by
    refine hexpand.trans ?_
    unfold wjR
    exact mul_le_mul_of_nonneg_left hmono
      (div_nonneg (pow_nonneg (mul_nonneg hπ.le hw0.le) _) (Nat.cast_nonneg _))
  have key : ∀ (σ : ℝ), |σ| = 1 → |σ * ((-1) ^ m * T * (Iint m y δ - S))| ≤
      Real.exp (-(π * y)) * (wjR D (D.J + 1) * hR y ρ m) := by
    intro σ hσ
    rw [abs_mul, hσ, one_mul, mul_assoc, habs1, abs_mul, abs_of_nonneg hT0]
    refine (mul_le_mul_of_nonneg_left hRb hT0).trans (le_of_eq ?_)
    rw [mul_left_comm (Real.exp _), hh]; ring
  rcases (fin4_cases a) with ha | ha | ha | ha <;>
    subst ha
  · -- `a = 0`: exact
    have e : ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 0 j m y ρ = (-1) ^ m * hR y ρ m := by
      rw [← hv]
      exact Finset.sum_congr rfl (fun j _ => by rw [fR, if_pos rfl])
    have e2 : sgT 0 * (inJ δ 0 m (y + shT δ 0) * ρ ^ m) =
        Real.exp (-(π * y)) * ((-1) ^ m * hR y ρ m) := by
      have s0 : sgT 0 = 1 := rfl
      have s1 : shT δ 0 = 0 := rfl
      rw [s0, s1, add_zero, one_mul, inJ_eq, if_pos rfl, Ic_mul_pow,
        mul_left_comm (Real.exp _), hh, ← hT]; ring
    rw [e, e2, sub_self, abs_zero]
    have : HR (D := D) 0 m y ρ = 0 := by rw [HR, if_pos rfl]
    rw [this, mul_zero, mul_zero]
  · -- `a = 1`: expansion in the shift
    have s0 : sgT 1 = 1 := rfl
    have s1 : shT δ 1 = δ := rfl
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have hy1 : 0 < y + dcR D := by linarith
    have hyd : 0 < y + δ := by linarith
    have hsh := Iint_shift (m : ℤ) (D.J + 1) (y := y + dcR D) (h := t) (w := wR D) hy1
      (by rw [htd]; linarith) htw
    rw [show y + dcR D + t = y + δ by rw [htd]; ring] at hsh
    have hmin : y + dminR D ^ 2 ≤ min (y + dcR D) (y + δ) :=
      le_min (by linarith) (by linarith)
    have hmono' : Iint ((m : ℤ) + (D.J + 1 : ℕ)) (min (y + dcR D) (y + δ)) 0 ≤
        Iint ((m + (D.J + 1) : ℕ) : ℤ) (y + dminR D ^ 2) 0 :=
      Iint_mono (by push_cast; omega) (by linarith) hmin le_rfl le_rfl
    set S1 := ∑ j ∈ Finset.range (D.J + 1),
      (-(π * t)) ^ j / j.factorial * Iint ((m : ℤ) + j) (y + dcR D) 0 with hS1
    have hsum1 : Real.exp (-(π * y)) * ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 1 j m y ρ =
        (-1) ^ m * T * S1 := by
      rw [hS1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fR, if_neg h10, if_pos rfl,
        show ((m + j : ℕ) : ℤ) = (m : ℤ) + j by push_cast; ring,
        Iint_eq_gm ((m : ℤ) + j) (y + dcR D) 0]
      have e : Real.exp (-(π * (y + dcR D))) =
          Real.exp (-(π * y)) * Real.exp (-(π * dcR D)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e, ← hT]
      unfold wjR
      rw [ht, pow_add, neg_pow (π * (wR D * u)), show π * (wR D * u) = (π * wR D) * u by ring,
        mul_pow (π * wR D)]
      ring
    have hval : inJ δ 1 m (y + δ) * ρ ^ m = (-1) ^ m * T * Iint m (y + δ) 0 := by
      rw [inJ_eq, if_neg h10, if_pos rfl, Ic_mul_pow, ← hT]
    rw [s0, s1, one_mul, hval, hsum1, ← mul_sub, mul_assoc, habs1, abs_mul, abs_of_nonneg hT0]
    refine (mul_le_mul_of_nonneg_left (hsh.trans (mul_le_mul_of_nonneg_left hmono'
      (div_nonneg (pow_nonneg (mul_nonneg hπ.le hw0.le) _) (Nat.cast_nonneg _))))
      hT0).trans (le_of_eq ?_)
    rw [HR, if_neg h10, if_pos rfl, Iint_eq_gm ((m + (D.J + 1) : ℕ) : ℤ) (y + dminR D ^ 2) 0, ← hT]
    have e : Real.exp (-(π * (y + dminR D ^ 2))) =
        Real.exp (-(π * y)) * Real.exp (-(π * dminR D ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; unfold wjR; ring
  · have s0 : sgT 2 = -1 := rfl
    have s1 : shT δ 2 = 0 := rfl
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have hsum2 : ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 2 j m y ρ =
        -((-1) ^ m * hR y ρ m + ∑ j ∈ Finset.range (D.J + 1), u ^ j *
          ((-1) ^ (m + j) * (gm ((m : ℤ) - j) y (dcR D) * T * wjR D j))) := by
      rw [← hv, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fR, if_neg h20, if_neg h21]
      dsimp only
      rw [if_pos rfl, ← hT]; ring
    have hval : sgT 2 * (inJ δ 2 m (y + shT δ 2) * ρ ^ m) -
          Real.exp (-(π * y)) * ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 2 j m y ρ =
        (-1) * ((-1) ^ m * T * (Iint m y δ - S)) := by
      rw [s0, s1, add_zero, hsum2, inJ_eq, if_neg h20, if_neg h21, if_pos rfl, add_mul,
        Ic_mul_pow, Ic_mul_pow, ← hT, mul_neg, mul_add (Real.exp (-(π * y))),
        mul_left_comm (Real.exp (-(π * y))) ((-1) ^ m), hh, hW]
      ring
    rw [hval]
    refine (key (-1) (by norm_num)).trans (le_of_eq ?_)
    rw [HR, if_neg h20, if_neg h21]
  · have s0 : sgT 3 = -1 := rfl
    have s1 : shT δ 3 = 0 := rfl
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    have hsum3 : ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 3 j m y ρ =
        -((-1) ^ m * hR y ρ m - ∑ j ∈ Finset.range (D.J + 1), u ^ j *
          ((-1) ^ (m + j) * (gm ((m : ℤ) - j) y (dcR D) * T * wjR D j))) := by
      rw [← hv, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [fR, if_neg h30, if_neg h31]
      dsimp only
      rw [if_neg h32, ← hT]; ring
    have hval : sgT 3 * (inJ δ 3 m (y + shT δ 3) * ρ ^ m) -
          Real.exp (-(π * y)) * ∑ j ∈ Finset.range (D.J + 1), u ^ j * fR D 3 j m y ρ =
        1 * ((-1) ^ m * T * (Iint m y δ - S)) := by
      rw [s0, s1, add_zero, hsum3, inJ_eq, if_neg h30, if_neg h31, if_neg h32, sub_mul,
        Ic_mul_pow, Ic_mul_pow, ← hT, mul_neg, mul_sub (Real.exp (-(π * y))),
        mul_left_comm (Real.exp (-(π * y))) ((-1) ^ m), hh, hW]
      ring
    rw [hval]
    refine (key 1 (by norm_num)).trans (le_of_eq ?_)
    rw [HR, if_neg h30, if_neg h31]

/-! ### The Taylor remainder, the second derivative and the tail -/

lemma abs_inJ_le {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) (m : ℕ) {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    |inJ δ a m x| ≤ 2 * (π ^ m / m.factorial * Iint m y 0) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h1 : ∀ c : ℝ, 0 ≤ c → |Ic 0 c m x| ≤ π ^ m / m.factorial * Iint m y 0 := by
    intro c hc
    unfold Ic
    rw [zero_add, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos Real.pi_pos, Nat.abs_cast,
      abs_of_nonneg (Iint_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (Iint_mono le_rfl hy hxy le_rfl hc) (by positivity)
  have h0 : 0 ≤ π ^ m / m.factorial * Iint m y 0 :=
    mul_nonneg (by positivity) (Iint_nonneg _ _ _)
  rw [inJ_eq]
  split
  · exact (h1 0 le_rfl).trans (by linarith)
  · split
    · exact (h1 0 le_rfl).trans (by linarith)
    · split
      · exact (abs_add_le _ _).trans (by have := h1 0 le_rfl; have := h1 δ hδ; linarith)
      · exact (abs_sub _ _).trans (by have := h1 0 le_rfl; have := h1 δ hδ; linarith)

lemma abs_rawJ_le {δ : ℝ} (hδ : 0 ≤ δ) (a : Fin 4) (K : ℕ) {y z y' : ℝ} (hz : 0 < z)
    (h1 : z ≤ y + shT δ a) (h2 : y ≤ y') (ρ : ℝ) (hρ : 0 ≤ ρ) :
    |rawJ (thB D) δ a K (y + shT δ a)| * ρ ^ K ≤
      2 * (Real.exp (π * thB D a * y') * ∑ i ∈ Finset.range (K + 1),
        (π * thB D a * ρ) ^ i / i.factorial *
          ((π * ρ) ^ (K - i) / (K - i).factorial * Iint ((K - i : ℕ) : ℤ) z 0))
      ∨ thB D a < 0 := by
  rcases lt_or_ge (thB D a) 0 with hθ | hθ
  · exact Or.inr hθ
  refine Or.inl ?_
  have hπ := Real.pi_pos
  have hsg : |sgT a| = 1 := by
    rcases (fin4_cases a) with ha | ha | ha | ha <;>
      subst ha <;> simp [sgT]
  unfold rawJ jmul
  rw [abs_mul, hsg, one_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ K)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
  have hex : |exJ (thB D a) (shT δ a) i (y + shT δ a)| ≤
      (π * thB D a) ^ i / i.factorial * Real.exp (π * thB D a * y') := by
    unfold exJ
    rw [add_sub_cancel_right, abs_of_nonneg (mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg hπ.le hθ) _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hπ.le hθ)))
      (div_nonneg (pow_nonneg (mul_nonneg hπ.le hθ) _) (Nat.cast_nonneg _))
  have hin := abs_inJ_le hδ a (K - i) hz h1
  rw [abs_mul]
  have e : ρ ^ K = ρ ^ i * ρ ^ (K - i) := by rw [← pow_add, Nat.add_sub_cancel' hiK]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hex hin (abs_nonneg _)
    (mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hπ.le hθ) _) (Nat.cast_nonneg _))
      (Real.exp_pos _).le)) (pow_nonneg hρ K)).trans (le_of_eq ?_)
  rw [e, mul_pow (π * thB D a), mul_pow π ρ]
  ring

lemma mem_cauchy_iter {ex f : Array RB} {K : ℕ} {E F : ℕ → ℝ} (he : ∀ i ≤ K, (aget ex i).Mem (E i))
    (hf : ∀ i ≤ K, (aget f i).Mem (F i)) :
    (iterFn RB.zero (fun i s => s + aget ex i * aget f (K - i)) (K + 1)).Mem
      (∑ i ∈ Finset.range (K + 1), E i * F (K - i)) := by
  have key : ∀ n ≤ K + 1, (iterFn RB.zero (fun i s => s + aget ex i * aget f (K - i)) n).Mem
      (∑ i ∈ Finset.range n, E i * F (K - i)) := by
    intro n
    induction n with
    | zero => intro _; rw [Finset.sum_range_zero]; exact RB.mem_zero
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      exact RB.mem_add (ih (by omega)) (RB.mem_mul (he n (by omega)) (hf (K - n) (by omega)))
  exact key (K + 1) le_rfl

lemma rem_bound (h : DataOk D) (a : Fin 4) {cn rn K : ℕ} (hr : 0 < rn) (hrc : rn ≤ cn)
    (hlo : a ≠ 1 → 17 ≤ cn - rn) {d : ℝ} (hd : dminR D ^ 2 ≤ d ^ 2) {y : ℝ}
    (hy : y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096)) :
    |tjB (thB D) (d ^ 2) a K y| * ((rn : ℝ) / 4096) ^ K * 2 ^ 128 ≤ (remB D a cn rn K : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.dc_bounds
  have hδ0 : 0 ≤ d ^ 2 := sq_nonneg d
  set ρ : ℝ := (rn : ℝ) / 4096 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set w : ℝ := (((cn - rn : ℕ)) : ℝ) / 4096 with hw
  have hwc : w = (cn : ℝ) / 4096 - ρ := by rw [hw, hρ, Nat.cast_sub hrc]; ring
  set sl : ℝ := if a = 1 then dminR D ^ 2 else 0 with hsl
  set η : ℝ := w + sl with hη
  have hwy : w ≤ y := by rw [hwc]; exact hy.1
  have hw0 : 0 ≤ w := by positivity
  have hsh : w + sl ≤ y + shT (d ^ 2) a := by
    rw [hsl]
    split
    · rename_i ha
      subst ha
      have s1 : shT (d ^ 2) 1 = d ^ 2 := rfl
      rw [s1]; linarith
    · rename_i ha
      have : shT (d ^ 2) a = 0 := by
        rcases (fin4_cases a) with h | h | h | h
        · subst h; rfl
        · exact absurd h ha
        · subst h; rfl
        · subst h; rfl
      rw [this]; linarith
  have hηlo : 1 / 256 < η := by
    rw [hη, hsl]
    split
    · have : 1 / 16 ≤ dminR D ^ 2 := b4
      linarith
    · rename_i ha
      have h17 : (17 : ℝ) ≤ ((cn - rn : ℕ) : ℝ) := by exact_mod_cast hlo ha
      rw [add_zero, hw]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]
      linarith
  have hη0 : 0 < η := lt_trans (by norm_num) hηlo
  set yl : RB := RB.ofFrac ((cn - rn : ℕ) : ℤ) 4096 + (if (a : ℕ) = 1 then D.dlo else RB.zero)
    with hyl
  have hylm : YOk yl η := by
    have hm : (RB.ofFrac ((cn - rn : ℕ) : ℤ) 4096).Mem w := mem_frac4096 (cn - rn)
    refine ⟨?_, ?_, ?_⟩
    · rw [hyl, hη, hsl]
      refine RB.mem_add hm ?_
      by_cases ha : a = 1
      · rw [if_pos (show (a : ℕ) = 1 by rw [ha]; rfl), if_pos ha]; exact h.dlo_mem
      · rw [if_neg (show ¬ (a : ℕ) = 1 from fun e => ha (Fin.ext e)), if_neg ha]
        exact RB.mem_zero
    · exact le_trans (by norm_num) hηlo.le
    · rw [hyl]
      show 1 + (if (a : ℕ) = 1 then D.dlo else RB.zero).rad ≤ 16
      split
      · show 1 + 1 ≤ 16
        norm_num
      · show 1 + 0 ≤ 16
        norm_num
  have htj : tjB (thB D) (d ^ 2) a K y = rawJ (thB D) (d ^ 2) a K (y + shT (d ^ 2) a) :=
    tjB_eq _ hδ0 a K (lt_of_lt_of_le hηlo hsh)
  have hθ := h.thB_mem a
  have hraw := (abs_rawJ_le (D := D) hδ0 a K hη0 hsh hy.2 ρ hρ0).resolve_right
    (not_lt.mpr hθ.1.le)
  rw [htj]
  -- the ball
  set c := cellB D a rn (K + 1) with hc
  set hh := h0B c yl (ratioB rn yl) (K + 1) with hhh
  have hhm : ∀ m ≤ K, (aget hh m).Mem (gm m η 0 * ((π * ρ) ^ m / m.factorial)) := fun m hm =>
    hylm.h0B (D := D) (a := a) (rn := rn) (K' := K + 1) (by omega) m (by omega)
  have hex : ∀ i ≤ K, (aget c.ex i).Mem (exR D a ρ i) := fun i hi =>
    h.ex_mem a rn (K + 1) i (by omega)
  have hs := mem_cauchy_iter hex hhm
  set E : ℝ := π * thB D a * ((cn : ℝ) / 4096 + ρ) - π * η with hE
  have he : (rbexp (piR * RB.ofFrac (((D.th a).1 : ℤ) * (cn + rn : ℕ)) ((D.th a).2 * 4096) -
      piR * yl)).Mem (Real.exp E) := by
    obtain ⟨t1, -, -⟩ := h.th_pos a
    have q : 0 < (D.th a).2 * 4096 := by positivity
    refine mem_rbexp ?_
    have h1 := RB.mem_mul mem_piR (RB.mem_ofFrac (((D.th a).1 : ℤ) * (cn + rn : ℕ)) q)
    refine cast (congrArg _ ?_) (RB.mem_sub h1 (RB.mem_mul mem_piR hylm.mem))
    have t2 : ((D.th a).2 : ℝ) ≠ 0 := by positivity
    rw [hE, hρ]; unfold thB; push_cast; field_simp
  have hball := RB.mem_mul hs he
  have habs := abs_le_absHi_nat hball
  have hval : 2 * (Real.exp (π * thB D a * ((cn : ℝ) / 4096 + ρ)) * ∑ i ∈ Finset.range (K + 1),
        (π * thB D a * ρ) ^ i / i.factorial *
          ((π * ρ) ^ (K - i) / (K - i).factorial * Iint ((K - i : ℕ) : ℤ) η 0)) =
      2 * ((∑ i ∈ Finset.range (K + 1), exR D a ρ i *
          (gm ((K - i : ℕ) : ℤ) η 0 * ((π * ρ) ^ (K - i) / (K - i).factorial))) * Real.exp E) := by
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Iint_eq_gm ((K - i : ℕ) : ℤ) η 0, hE, sub_eq_add_neg, Real.exp_add]
    unfold exR; ring
  rw [hval] at hraw
  have e : (remB D a cn rn K : ℝ) =
      (((iterFn RB.zero (fun i s => s + aget c.ex i * aget hh (K - i)) (K + 1)) *
        rbexp (piR * RB.ofFrac (((D.th a).1 : ℤ) * (cn + rn : ℕ)) ((D.th a).2 * 4096) -
          piR * yl)).absHi : ℝ) * 2 := by
    rw [hc, hhh, hyl, hc]
    unfold remB
    dsimp only
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [e]
  have hb := mul_le_mul_of_nonneg_right hraw (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
  refine hb.trans ?_
  rw [mul_comm (2 : ℝ), mul_assoc, mul_comm (2 : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (by positivity)) habs) (by norm_num)

lemma sup2_bound (h : DataOk D) (a : Fin 4) {yn : ℕ} (hyn : 4096 ≤ yn) {d : ℝ} {y : ℝ}
    (hy : (yn : ℝ) / 4096 ≤ y) :
    |2 * tjB (thB D) (d ^ 2) a 2 y| * 2 ^ 128 ≤ (sup2B D a yn : ℝ) := by
  have hπ := Real.pi_pos
  have hδ0 : 0 ≤ d ^ 2 := sq_nonneg d
  set Y : ℝ := (yn : ℝ) / 4096 with hY
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ (by norm_num : (0 : ℝ) < 4096), one_mul]; exact_mod_cast hyn
  have hY0 : 0 < Y := by linarith
  have hsh0 : 0 ≤ shT (d ^ 2) a := by
    rcases (fin4_cases a) with h | h | h | h <;> subst h
    · exact le_of_eq rfl
    · exact hδ0
    · exact le_of_eq rfl
    · exact le_of_eq rfl
  have htj : tjB (thB D) (d ^ 2) a 2 y = rawJ (thB D) (d ^ 2) a 2 (y + shT (d ^ 2) a) :=
    tjB_eq _ hδ0 a 2 (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 256 < 1) (by linarith))
  have hθ := h.thB_mem a
  have hy0 : 0 < y := lt_of_lt_of_le hY0 hy
  have hraw := (abs_rawJ_le (D := D) hδ0 a 2 (z := y) (y' := y) hy0 (by linarith) le_rfl 1
    zero_le_one).resolve_right (not_lt.mpr hθ.1.le)
  rw [one_pow, mul_one] at hraw
  set c := cellB D a 4096 3 with hc
  set hh := h0B c (RB.ofFrac yn 4096) (ratioB 4096 (RB.ofFrac yn 4096)) 3 with hhh
  have hyok : YOk (RB.ofFrac yn 4096) Y := yok_y0 (by omega)
  have h1 : ((4096 : ℕ) : ℝ) / 4096 = 1 := by norm_num
  have hhm : ∀ m ≤ 2, (aget hh m).Mem (gm m Y 0 * ((π * 1) ^ m / m.factorial)) := by
    intro m hm
    have e := hyok.h0B (D := D) (a := a) (rn := 4096) (K := 3) (K' := 3) (by omega) m (by omega)
    rwa [h1] at e
  have hex : ∀ i ≤ 2, (aget c.ex i).Mem (exR D a 1 i) := by
    intro i hi
    have e := h.ex_mem a 4096 3 i (by omega)
    rwa [h1] at e
  have hs := mem_cauchy_iter hex hhm
  have he := h.expB_mem a yn
  rw [← hY] at he
  have habs := abs_le_absHi_nat (RB.mem_mul hs he)
  have hbound : Real.exp (π * thB D a * y) * ∑ i ∈ Finset.range (2 + 1),
        (π * thB D a * 1) ^ i / i.factorial *
          ((π * 1) ^ (2 - i) / (2 - i).factorial * Iint ((2 - i : ℕ) : ℤ) y 0) ≤
      (∑ i ∈ Finset.range (2 + 1), exR D a 1 i *
          (gm ((2 - i : ℕ) : ℤ) Y 0 * ((π * 1) ^ (2 - i) / (2 - i).factorial))) *
        Real.exp (-(π * (1 - thB D a) * Y)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hg : gm ((2 - i : ℕ) : ℤ) y 0 ≤ gm ((2 - i : ℕ) : ℤ) Y 0 := gm_anti _ hY0 hy le_rfl
    have hexp : Real.exp (π * thB D a * y) * Real.exp (-(π * y)) ≤
        Real.exp (-(π * (1 - thB D a) * Y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hy
        (mul_nonneg hπ.le (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - thB D a))
      linarith
    rw [Iint_eq_gm ((2 - i : ℕ) : ℤ) y 0]
    unfold exR
    have h0 : 0 ≤ (π * thB D a * 1) ^ i / i.factorial *
        ((π * 1) ^ (2 - i) / (2 - i).factorial) := by
      have := hθ.1.le; positivity
    refine le_trans (le_of_eq (show _ = ((π * thB D a * 1) ^ i / i.factorial *
      ((π * 1) ^ (2 - i) / (2 - i).factorial)) *
        ((Real.exp (π * thB D a * y) * Real.exp (-(π * y))) * gm ((2 - i : ℕ) : ℤ) y 0) by ring)) ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hexp hg (gm_nonneg _ _ _) (Real.exp_pos _).le)
      h0).trans (le_of_eq (by ring))
  have e : (sup2B D a yn : ℝ) = (((iterFn RB.zero (fun i s => s + aget c.ex i * aget hh (2 - i)) 3) *
      expB D a yn).absHi : ℝ) * 4 := by
    rw [hc, hhh, hc]
    unfold sup2B
    dsimp only
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [e, htj, abs_mul, abs_two]
  have k := hraw.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2))
  set V := (∑ i ∈ Finset.range (2 + 1), exR D a 1 i *
      (gm ((2 - i : ℕ) : ℤ) Y 0 * ((π * 1) ^ (2 - i) / (2 - i).factorial))) *
    Real.exp (-(π * (1 - thB D a) * Y)) with hV
  have hVb : V * 2 ^ 128 ≤ (((iterFn RB.zero (fun i s => s + aget c.ex i * aget hh (2 - i)) 3) *
      expB D a yn).absHi : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self V) (by positivity)) habs
  have k2 := mul_le_mul_of_nonneg_right k (show (0 : ℝ) ≤ 2 * 2 ^ 128 by positivity)
  refine le_trans (le_of_eq (by ring)) (k2.trans (le_trans (le_of_eq (show _ = (V * 2 ^ 128) * 4
    by ring)) (mul_le_mul_of_nonneg_right hVb (by norm_num))))

end Coeff

end SQC
