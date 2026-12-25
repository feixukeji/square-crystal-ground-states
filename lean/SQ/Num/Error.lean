import SQ.Num.Mass

/-!
# Error bounds: quadrature, correction of the solution, and Taylor remainder
-/

open MeasureTheory Set Complex intervalIntegral Metric
open scoped Real ComplexConjugate

namespace SQC

open SQ SQ.Family

variable {F : Family} {B : Blk} {q : Quad} {S : Spec}

/-! ### Splitting the frequency pieces -/

lemma sum_split_sub (f : ℕ → ℝ → ℂ) (hf : ∀ j, Continuous (f j)) (sub : ℕ) (hsub : 0 < sub)
    (x : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ t in x (j * sub)..x ((j + 1) * sub), f j t =
      ∑ s ∈ Finset.range (k * sub), ∫ t in x s..x (s + 1), f (s / sub) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) * sub = k * sub + sub := by ring
    rw [Finset.sum_range_succ, ih, e, Finset.sum_range_add]
    congr 1
    have h : ∑ i ∈ Finset.range sub, ∫ t in x (k * sub + i)..x (k * sub + i + 1),
        f ((k * sub + i) / sub) t =
        ∑ i ∈ Finset.range sub, ∫ t in x (k * sub + i)..x (k * sub + (i + 1)), f k t := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have : (k * sub + i) / sub = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hsub, Nat.div_eq_of_lt hi', add_zero]
      rw [this]; rfl
    rw [h]
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f k)
      (a := fun i => x (k * sub + i)) (n := sub)
      (fun _ _ => (hf k).intervalIntegrable _ _)
    rw [this, add_zero]

lemma sum_range_mul (g : ℕ → ℂ) (a n : ℕ) :
    ∑ r ∈ Finset.range (a * n), g r = ∑ s ∈ Finset.range a, ∑ i ∈ Finset.range n, g (s * n + i) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-! ### Exponentials of bounded arguments -/

lemma norm_cexp_piI (z : ℂ) (c : ℝ) :
    ‖Complex.exp (π * I * z * c)‖ = Real.exp (-(π * c * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma norm_cexp_neg_piI (t : ℂ) (m : ℝ) :
    ‖Complex.exp (-(π * I * t * m))‖ = Real.exp (π * m * t.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma norm_pow_div_factorial_le (z : ℂ) {x : ℝ} (h : ‖z‖ ≤ x) (i : ℕ) :
    ‖z ^ i / (i.factorial : ℂ)‖ ≤ x ^ i / i.factorial := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h i) (Nat.cast_nonneg _)

lemma unimodal_bound {A u u1 u2 m : ℝ} (hm : 0 ≤ m) (h1 : u1 ≤ u) (h2 : u ≤ u2)
    (e1 : m * (A ^ 2 + u1 ^ 2) ≤ u1) (e2 : m * (A ^ 2 + u2 ^ 2) ≤ u2) :
    m * (A ^ 2 + u ^ 2) ≤ u := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have e : u = u1 := le_antisymm (h ▸ h2) h1
    rw [e]; exact e1
  -- the difference is a convex quadratic
  have key : (u2 - u1) * (m * (A ^ 2 + u ^ 2) - u) =
      (u2 - u) * (m * (A ^ 2 + u1 ^ 2) - u1) + (u - u1) * (m * (A ^ 2 + u2 ^ 2) - u2)
        - m * (u2 - u1) * ((u - u1) * (u2 - u)) := by ring
  have k1 : (u2 - u) * (m * (A ^ 2 + u1 ^ 2) - u1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have k2 : (u - u1) * (m * (A ^ 2 + u2 ^ 2) - u2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have k3 : 0 ≤ m * (u2 - u1) * ((u - u1) * (u2 - u)) :=
    mul_nonneg (mul_nonneg hm (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have : (u2 - u1) * (m * (A ^ 2 + u ^ 2) - u) ≤ 0 := by rw [key]; linarith
  have := nonpos_of_mul_nonpos_right this (by linarith : 0 < u2 - u1)
  linarith

/-! ### Kernel bounds on the discs -/

noncomputable def midS (B : Blk) (s : ℕ) : ℝ := (2 * s + 1 : ℝ) / ((B.P : ℝ) * B.sub)

lemma midS_eq (B : Blk) (s : ℕ) : midS B s = (2 * s + 1) * hw B := by
  unfold midS hw; ring

lemma nat_ceil_bound (f d : ℕ) (hd : 0 < d) : f ≤ (f + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (f + d - 1) d
  have h2 := Nat.mod_lt (f + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

noncomputable def discR (B : Blk) : ℝ := 1 / (8 * (B.fine : ℝ))

lemma fine_cases (B : Blk) : B.fine = 1 ∨ B.fine = 2 ∨ B.fine = 4 := by
  unfold Blk.fine
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

lemma fine_pos (B : Blk) : 0 < B.fine := by rcases fine_cases B with h | h | h <;> omega

lemma discR_pos (B : Blk) : 0 < discR B := by
  unfold discR
  have : (0 : ℝ) < B.fine := by exact_mod_cast fine_pos B
  positivity

lemma discR_le (B : Blk) : discR B ≤ 1 / 8 := by
  unfold discR
  have : (1 : ℝ) ≤ B.fine := by exact_mod_cast fine_pos B
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma hw_le_discR (hB : BlkOk B) : hw B ≤ discR B / 8 := by
  have h64 : 64 * B.fine ≤ B.P * B.sub := by
    have h1 : 64 ≤ B.P * B.sub := hB.fine
    unfold Blk.fine
    split_ifs <;> omega
  have h2 : (64 * B.fine : ℝ) ≤ (B.P : ℝ) * B.sub := by exact_mod_cast h64
  have h3 : (0 : ℝ) < B.fine := by exact_mod_cast fine_pos B
  have e : discR B / 8 = 1 / (64 * B.fine) := by unfold discR; field_simp; ring
  rw [e]
  unfold hw
  exact one_div_le_one_div_of_le (by positivity) h2

lemma negOf_bound (hB : BlkOk B) (s : ℕ) {t : ℂ}
    (ht : t ∈ closedBall (midS B s : ℂ) (discR B)) :
    -((negOf B s : ℝ) / 1024) ≤ (fk true (thR B) (thR' B) t).im := by
  have hθ := thR_gt hB
  have hR := discR_le B
  have hR0 := discR_pos B
  have hf0 : (0 : ℝ) < B.fine := by exact_mod_cast fine_pos B
  have hf1 : 1 ≤ B.fine := fine_pos B
  set R := discR B with hRd
  have hdist : ‖t - (midS B s : ℂ)‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at ht
  have him : |t.im| ≤ R := by
    have := Complex.abs_im_le_norm (t - (midS B s : ℂ))
    simp at this
    linarith
  have hre : |t.re| ≤ midS B s + R := by
    have h1 := Complex.abs_re_le_norm (t - (midS B s : ℂ))
    simp at h1
    have h2 := abs_sub_abs_le_abs_sub t.re (midS B s)
    have h3 : |midS B s| = midS B s := abs_of_nonneg (by unfold midS; positivity)
    linarith
  set u := thR B + t.im with hu
  set a := t.re with ha
  set A := midS B s + R with hA
  have hu0 : 0 < u := by have := (abs_le.mp him).1; linarith
  have hfim : (fk true (thR B) (thR' B) t).im = u / (a ^ 2 + u ^ 2) - thR' B := by
    have e : (fk true (thR B) (thR' B) t) = -((t + (thR B : ℂ) * I)⁻¹) - (thR' B : ℂ) * I := rfl
    rw [e, Complex.sub_im, Complex.neg_im, Complex.inv_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.normSq_apply, Complex.add_re,
      Complex.mul_re, sub_self]
    rw [hu, ha]; ring
  rw [hfim]
  have hA2 : a ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg a) hre 2
    rwa [sq_abs] at this
  -- the value at the end points of the range of `u`
  set D := 8 * B.fine * B.td * (B.P * B.sub) with hD
  set an := (8 * B.fine * (2 * s + 1) + B.P * B.sub) * B.td with han
  set u1 := (8 * B.fine * B.tn - B.td) * (B.P * B.sub) with hu1
  set u2 := (8 * B.fine * B.tn + B.td) * (B.P * B.sub) with hu2
  set g : ℕ → ℕ := fun u => ((B.sn * (an * an + u * u) - B.sd * (u * D)) * 1024 +
    B.sd * (an * an + u * u) - 1) / (B.sd * (an * an + u * u)) with hg
  have hneg : negOf B s = max (g u1) (g u2) := rfl
  have hD0 : (0 : ℝ) < D := by
    have h1 := hB.td_pos
    have h2 := hB.P_pos
    have h3 := hB.sub_pos
    have : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (fine_pos B)) h1)
      (Nat.mul_pos h2 h3)
    exact_mod_cast this
  have htd : (B.td : ℝ) ≠ 0 := by exact_mod_cast hB.td_pos.ne'
  have hPs : (B.P : ℝ) * B.sub ≠ 0 := by
    have h1 : (0 : ℝ) < B.P := by exact_mod_cast hB.P_pos
    have h2 : (0 : ℝ) < B.sub := by exact_mod_cast hB.sub_pos
    positivity
  have hDr : (D : ℝ) = 8 * B.fine * B.td * (B.P * B.sub) := by rw [hD]; push_cast; ring
  have hRr : R = 1 / (8 * (B.fine : ℝ)) := rfl
  have hAe : (an : ℝ) / D = A := by
    rw [hDr, han, hA, hRr]
    unfold midS
    push_cast
    have h1 : (B.P : ℝ) ≠ 0 := left_ne_zero_of_mul hPs
    have h2 : (B.sub : ℝ) ≠ 0 := right_ne_zero_of_mul hPs
    field_simp
  have htn : B.td ≤ 8 * B.fine * B.tn := by
    have h1 := hB.th_gt
    have h2 : 8 * 1 * B.tn ≤ 8 * B.fine * B.tn :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf1)
    omega
  have hu1e : (u1 : ℝ) / D = thR B - R := by
    rw [hDr, hu1, hRr]; unfold thR
    rw [Nat.cast_mul, Nat.cast_sub htn]; push_cast
    have h1 : (B.P : ℝ) ≠ 0 := left_ne_zero_of_mul hPs
    have h2 : (B.sub : ℝ) ≠ 0 := right_ne_zero_of_mul hPs
    field_simp
  have hu2e : (u2 : ℝ) / D = thR B + R := by
    rw [hDr, hu2, hRr]; unfold thR
    push_cast
    have h1 : (B.P : ℝ) ≠ 0 := left_ne_zero_of_mul hPs
    have h2 : (B.sub : ℝ) ≠ 0 := right_ne_zero_of_mul hPs
    field_simp
  clear_value an D
  set mm : ℝ := thR' B - (negOf B s : ℝ) / 1024 with hmm
  have hpt : ∀ ui : ℕ, 0 < ui → g ui ≤ negOf B s →
      mm * (A ^ 2 + ((ui : ℝ) / D) ^ 2) ≤ (ui : ℝ) / D := by
    intro ui hui hle
    have hden : 0 < B.sd * (an * an + ui * ui) :=
      Nat.mul_pos hB.sd_pos (Nat.add_pos_right _ (Nat.mul_pos hui hui))
    have h1 := nat_ceil_bound ((B.sn * (an * an + ui * ui) - B.sd * (ui * D)) * 1024)
      (B.sd * (an * an + ui * ui)) hden
    have h2 : (B.sn * (an * an + ui * ui) - B.sd * (ui * D)) * 1024 ≤
        negOf B s * (B.sd * (an * an + ui * ui)) := h1.trans (Nat.mul_le_mul_right _ hle)
    have h3 : B.sn * (an * an + ui * ui) * 1024 ≤
        negOf B s * (B.sd * (an * an + ui * ui)) + B.sd * (ui * D) * 1024 := by
      rw [Nat.sub_mul] at h2
      exact Nat.sub_le_iff_le_add.mp h2
    have h4 : (B.sn : ℝ) * ((an : ℝ) * an + ui * ui) * 1024 ≤
        (negOf B s : ℝ) * ((B.sd : ℝ) * ((an : ℝ) * an + ui * ui)) +
          (B.sd : ℝ) * ((ui : ℝ) * D) * 1024 := by
      have h5 := (Nat.cast_le (α := ℝ)).mpr h3
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h5
      exact h5
    have hsd : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
    have e1 : mm * (A ^ 2 + ((ui : ℝ) / D) ^ 2) - (ui : ℝ) / D =
        ((B.sn : ℝ) * ((an : ℝ) * an + ui * ui) * 1024 -
          ((negOf B s : ℝ) * ((B.sd : ℝ) * ((an : ℝ) * an + ui * ui)) +
            (B.sd : ℝ) * ((ui : ℝ) * D) * 1024)) / ((B.sd : ℝ) * 1024 * (D : ℝ) ^ 2) := by
      rw [← hAe, hmm]
      unfold thR'
      have := hD0.ne'
      field_simp
      ring
    have : mm * (A ^ 2 + ((ui : ℝ) / D) ^ 2) - (ui : ℝ) / D ≤ 0 := by
      rw [e1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hmain : mm ≤ u / (a ^ 2 + u ^ 2) := by
    rcases le_total mm 0 with h | h
    · exact h.trans (div_nonneg hu0.le (by positivity))
    have hPs0 : 0 < B.P * B.sub := Nat.mul_pos hB.P_pos hB.sub_pos
    have hu1p : 0 < u1 := Nat.mul_pos (by
      have h1 := hB.th_gt
      have h2 : 8 * 1 * B.tn ≤ 8 * B.fine * B.tn :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf1)
      omega) hPs0
    have hu2p : 0 < u2 := Nat.mul_pos (by have := hB.td_pos; omega) hPs0
    have b1 := hpt u1 hu1p (hneg ▸ le_max_left _ _)
    have b2 := hpt u2 hu2p (hneg ▸ le_max_right _ _)
    rw [hu1e] at b1
    rw [hu2e] at b2
    have hb := unimodal_bound (A := A) (u := u) h (by have := (abs_le.mp him).1; linarith)
      (by have := (abs_le.mp him).2; linarith) b1 b2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h) hb
    linarith
  rw [hmm] at hmain
  linarith

lemma norm_wk_le (hB : BlkOk B) (d : Bool) {t : ℂ} (ht : |t.im| ≤ 1 / 8) :
    ‖wk d (thR B) t‖ ≤ B.wsup d ∧ (d = true → ‖(t + (thR B : ℂ) * I)⁻¹‖ ≤ B.wsup true) := by
  have hθ := thR_gt hB
  have him := abs_le.mp ht
  have hbound : (thR B - 1 / 8)⁻¹ ≤ (B.wsup true : ℝ) := by
    have h1 : (0 : ℝ) < B.td := by exact_mod_cast hB.td_pos
    have h2 : 0 < 8 * B.tn - B.td := by have := hB.th_gt; omega
    have h3 := le_div_succ (8 * B.td) (8 * B.tn - B.td) h2
    have e : (thR B - 1 / 8)⁻¹ = ((8 * B.td : ℕ) : ℝ) / ((8 * B.tn - B.td : ℕ) : ℝ) := by
      rw [Nat.cast_sub hB.th_gt.le]
      unfold thR
      push_cast
      have h4 : (8 : ℝ) * B.tn - B.td ≠ 0 := by
        have : (B.td : ℝ) < 8 * B.tn := by exact_mod_cast hB.th_gt
        linarith
      field_simp
    rw [e]
    unfold Blk.wsup
    rw [if_pos rfl, Nat.cast_add, Nat.cast_one]
    exact h3
  have hpos : 0 < thR B - 1 / 8 := by linarith
  have h1 : thR B - 1 / 8 ≤ ‖(thR B : ℂ) - t * I‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((thR B : ℂ) - t * I).re = thR B + t.im := by simp
    rw [this, abs_of_pos (by linarith)]; linarith
  have h2 : thR B - 1 / 8 ≤ ‖t + (thR B : ℂ) * I‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : (t + (thR B : ℂ) * I).im = t.im + thR B := by simp
    rw [this, abs_of_pos (by linarith)]; linarith
  refine ⟨?_, fun _ => ?_⟩
  · cases d
    · simp [wk, Blk.wsup]
    · simp only [wk, if_true]
      rw [norm_inv]
      exact (inv_anti₀ hpos h1).trans hbound
  · rw [norm_inv]
    exact (inv_anti₀ hpos h2).trans hbound

lemma norm_fk_le (hB : BlkOk B) (d : Bool) {t : ℂ} (ht : |t.im| ≤ 1 / 8) (ht2 : ‖t‖ ≤ 2) :
    ‖fk d (thR B) (thR' B) t‖ ≤ B.zsup d := by
  cases d
  · simpa [fk, Blk.zsup] using ht2
  · have h1 := (norm_wk_le hB true ht).2 rfl
    have h2 : ‖(thR' B : ℂ) * I‖ ≤ ((B.sn / B.sd : ℕ) : ℝ) + 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (thR'_pos hB).le]
      exact le_div_succ B.sn B.sd hB.sd_pos
    have e : fk true (thR B) (thR' B) t = -((t + (thR B : ℂ) * I)⁻¹) - (thR' B : ℂ) * I := rfl
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    unfold Blk.wsup Blk.zsup
    rw [if_pos rfl, if_pos rfl]
    push_cast
    ring

/-! ### The densities on the discs -/

noncomputable def gBound (R : ℝ) (sl : List SEnt) (S0 : ℝ) : ℝ :=
  (sl.map (fun s => (|s.2.1| * (30 * S0) + |s.2.2| * (4 * S0)) *
    Real.exp (π * |(s.1 : ℝ) / 2| * R))).sum

lemma norm_Bm_Am {j : ℕ} {m S0 : ℝ} (hF : F.band ≤ 1)
    (hS : ∑ l ∈ Finset.Ico (j + 1) (F.k + 1), ‖F.qc l‖ ≤ S0) :
    ‖F.Bm j m‖ ≤ S0 ∧ ‖F.Am j m‖ ≤ S0 := by
  refine ⟨le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun l _ => ?_)) hS),
    le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun l hl => ?_)) hS)⟩
  · rw [norm_mul, Family.norm_phase, mul_one]
  · rw [norm_mul, norm_mul, Family.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (norm_nonneg _) (le_trans ?_ hF)
    have hl' := Finset.mem_Ico.mp hl
    have hlk : l ≤ F.k := by omega
    unfold Family.tq Family.band
    have hP := F.hP
    rw [abs_of_nonneg (by push_cast; positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hP.le
    push_cast
    exact_mod_cast hlk

lemma norm_gden_le {j : ℕ} {S0 R : ℝ} (hF : F.band ≤ 1)
    (hS : ∑ l ∈ Finset.Ico (j + 1) (F.k + 1), ‖F.qc l‖ ≤ S0) (sl : List SEnt) {t : ℂ}
    (ht : |t.im| ≤ R) (hR : R ≤ 1 / 8) (ht2 : ‖t‖ ≤ 2) :
    ‖gden F sl j t‖ ≤ gBound R sl S0 := by
  have hS0 : 0 ≤ S0 := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hS
  induction sl with
  | nil => simp [gden, gBound]
  | cons a l ih =>
    have e1 : gden F (a :: l) j t = ((a.2.1 : ℂ) * F.g2 j ((a.1 : ℝ) / 2) t
        + (a.2.2 : ℂ) * F.g1 j ((a.1 : ℝ) / 2) t) + gden F l j t := by simp [gden]
    have e2 : gBound R (a :: l) S0 = (|a.2.1| * (30 * S0) + |a.2.2| * (4 * S0)) *
        Real.exp (π * |(a.1 : ℝ) / 2| * R) + gBound R l S0 := by simp [gBound]
    rw [e1, e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    set m : ℝ := (a.1 : ℝ) / 2 with hm
    obtain ⟨hBm, hAm⟩ := norm_Bm_Am (m := m) hF hS
    have hph : ‖Complex.exp (-(π * I * t * m))‖ ≤ Real.exp (π * |m| * R) := by
      rw [norm_cexp_neg_piI, Real.exp_le_exp]
      have h1 : m * t.im ≤ |m| * R :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
      have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      linarith
    have hpi : π ^ 2 ≤ 10 := by
      have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
      nlinarith
    have hg2 : ‖F.g2 j m t‖ ≤ 30 * S0 * Real.exp (π * |m| * R) := by
      unfold Family.g2
      rw [norm_mul, mul_comm]
      refine mul_le_mul ?_ hph (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h3 : ‖F.Am j m - t * F.Bm j m‖ ≤ 3 * S0 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have := mul_le_mul ht2 hBm (norm_nonneg _) zero_le_two
        linarith
      exact (mul_le_mul hpi h3 (norm_nonneg _) (by norm_num)).trans (by linarith)
    have hg1 : ‖F.g1 j m t‖ ≤ 4 * S0 * Real.exp (π * |m| * R) := by
      unfold Family.g1
      rw [norm_mul, mul_comm]
      refine mul_le_mul ?_ hph (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul (by linarith [Real.pi_lt_d2]) hBm (norm_nonneg _) (by norm_num)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have k1 := mul_le_mul_of_nonneg_left hg2 (abs_nonneg a.2.1)
    have k2 := mul_le_mul_of_nonneg_left hg1 (abs_nonneg a.2.2)
    linarith [k1, k2]

lemma foldl_add_nat {β : Type} (g : β → ℕ) (l : List β) (a : ℕ) :
    l.foldl (fun acc b => acc + g b) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- a sum over the entries of a semantic list is bounded through the enclosing balls -/
lemma sum_le_of_forall₂ {β γ : Type} (f : γ → ℝ) (g : β → ℕ) (R : β → γ → Prop)
    (hR : ∀ b c, R b c → f c ≤ g b) {l : List β} {m : List γ} (h : List.Forall₂ R l m) :
    (m.map f).sum ≤ ((l.map g).sum : ℕ) := by
  induction h with
  | nil => simp
  | cons hbc _ ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (hR _ _ hbc) ih

lemma abs_le_absHi_nat {a : RB} {x : ℝ} (h : a.Mem x) : |x| * 2 ^ 128 ≤ (a.absHi : ℝ) :=
  RB.abs_le_absHi h

lemma aget_gOf {L : CList} {s : ℕ} (hs : s < S.blk.k * S.blk.sub) :
    aget (gOf S L) s = (L.ent.toList.map (fun e =>
      (e.c.absHi * (60 * aget S.s0 (s / S.blk.sub)) +
        e.d.absHi * (8 * aget S.s0 (s / S.blk.sub))) <<<
          ((5 * e.m2.natAbs + 16 * S.blk.fine - 1) / (16 * S.blk.fine)))).sum := by
  unfold gOf
  rw [aget_memo _ hs]
  dsimp only
  rw [← Array.foldl_toList, foldl_add_nat, zero_add]

lemma gBound_le_gOf {L : CList} {C : ℝ} {sl : List SEnt} (hL : ListOk F L C sl) {s : ℕ}
    (hs : s < S.blk.k * S.blk.sub) {S0 : ℝ} (hS0 : 0 ≤ S0)
    (hS : S0 ≤ ((aget S.s0 (s / S.blk.sub) : ℕ) : ℝ)) :
    2 * gBound (discR S.blk) sl S0 * 2 ^ 128 ≤ ((aget (gOf S L) s : ℕ) : ℝ) := by
  rw [aget_gOf hs]
  set n := aget S.s0 (s / S.blk.sub) with hn
  set f := S.blk.fine with hf
  have hf0 : 0 < f := fine_pos S.blk
  have hR : discR S.blk = 1 / (8 * (f : ℝ)) := rfl
  rw [hR]
  have e : 2 * gBound (1 / (8 * (f : ℝ))) sl S0 * 2 ^ 128 = (sl.map (fun s => 2 * 2 ^ 128 *
      ((|s.2.1| * (30 * S0) + |s.2.2| * (4 * S0)) *
        Real.exp (π * |(s.1 : ℝ) / 2| * (1 / (8 * (f : ℝ))))))).sum := by
    unfold gBound
    rw [List.sum_map_mul_left]; ring
  rw [e]
  refine sum_le_of_forall₂ _ _ (EntOk F) (fun b c h => ?_) hL.ent
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hexp : Real.exp (π * |(c.1 : ℝ) / 2| * (1 / (8 * (f : ℝ)))) ≤
      2 ^ ((5 * b.m2.natAbs + 16 * f - 1) / (16 * f)) := by
    have h1 : π * |(c.1 : ℝ) / 2| * (1 / (8 * (f : ℝ))) =
        π * (|(c.1 : ℝ) / 2| * (1 / (8 * (f : ℝ)))) := by ring
    rw [h1]
    refine exp_pi_le ?_
    have h2 : |(c.1 : ℝ) / 2| = (b.m2.natAbs : ℝ) / 2 := by
      rw [h.m2, abs_div, abs_two, Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    set N := (5 * b.m2.natAbs + 16 * f - 1) / (16 * f) with hN
    have h3 : 5 * b.m2.natAbs ≤ 16 * f * N := by
      have hd := Nat.div_add_mod (5 * b.m2.natAbs + 16 * f - 1) (16 * f)
      have hm := Nat.mod_lt (5 * b.m2.natAbs + 16 * f - 1) (show 0 < 16 * f by omega)
      rw [← hN] at hd
      omega
    have h4 : (5 : ℝ) * b.m2.natAbs ≤ 16 * (f : ℝ) * N := by exact_mod_cast h3
    have hfr : (0 : ℝ) < f := by exact_mod_cast hf0
    have e2 : 5 * ((b.m2.natAbs : ℝ) / 2 * (1 / (8 * (f : ℝ)))) =
        (5 * b.m2.natAbs) / (16 * f) := by field_simp; ring
    rw [e2, div_le_iff₀ (by positivity)]
    linarith
  have hc := abs_le_absHi_nat h.c
  have hd := abs_le_absHi_nat h.d
  have key : 2 * 2 ^ 128 * (|c.2.1| * (30 * S0) + |c.2.2| * (4 * S0)) ≤
      ((b.c.absHi * (60 * n) + b.d.absHi * (8 * n) : ℕ) : ℝ) := by
    have k1 := mul_le_mul hc (mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 60 by norm_num))
      (by positivity) (Nat.cast_nonneg _)
    have k2 := mul_le_mul hd (mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 8 by norm_num))
      (by positivity) (Nat.cast_nonneg _)
    push_cast
    nlinarith [k1, k2]
  calc 2 * 2 ^ 128 * ((|c.2.1| * (30 * S0) + |c.2.2| * (4 * S0)) *
        Real.exp (π * |(c.1 : ℝ) / 2| * (1 / (8 * (f : ℝ)))))
      = (2 * 2 ^ 128 * (|c.2.1| * (30 * S0) + |c.2.2| * (4 * S0))) *
        Real.exp (π * |(c.1 : ℝ) / 2| * (1 / (8 * (f : ℝ)))) := by ring
    _ ≤ _ := mul_le_mul key hexp (Real.exp_pos _).le (Nat.cast_nonneg _)

/-! ### The quadrature error -/

lemma quad_err (hF : FamOk F B) (hB : BlkOk B) (hQ : QuadOk q) (hS : SpecOk F B q S)
    {L : CList} {C : ℝ} {sl : List SEnt} (hL : ListOk F L C sl) (d : Bool) (i cn rn : ℕ) :
    |(∑ r ∈ Finset.range S.ntot,
        muS F B q C sl r * phi d (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re
      - (sval F C sl (phi d (thR B) (thR' B) i (cn / 4096 : ℝ))).re| *
      (rn / 4096 : ℝ) ^ i * 2 ^ 128 ≤ (qErr S (gOf S L) d cn rn : ℝ) := by
  set c : ℝ := cn / 4096 with hc
  set ρ : ℝ := rn / 4096 with hρ
  set θ := thR B with hθ
  set θ' := thR' B with hθ'
  set Φ := phi d θ θ' i c with hΦ
  have hθ0 : 0 < θ := thR_pos hB
  have hΦc : Continuous Φ := continuous_phi d hθ0 θ' i c
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hk : F.k = B.k := hF.k_eq
  set h := hw B with hh
  have hh0 : 0 < h := hw_pos hB
  set x : ℕ → ℝ := fun s => 2 * s * h with hx
  set f : ℕ → ℝ → ℂ := fun j t => 2 * gden F sl j t * Φ t with hf
  have hfc : ∀ j, Continuous (f j) := fun j =>
    (continuous_const.mul ((continuous_gden F sl j).comp Complex.continuous_ofReal)).mul hΦc
  have hx_t : ∀ j : ℕ, F.tq (j : ℤ) = x (j * B.sub) := by
    intro j
    have h1 : (B.P : ℝ) ≠ 0 := by exact_mod_cast hB.P_pos.ne'
    have h2 : (B.sub : ℝ) ≠ 0 := by exact_mod_cast hB.sub_pos.ne'
    simp only [hx, hh, hw, Family.tq, hF.P_eq]
    push_cast
    field_simp
  -- the exact value
  have hexact : (sval F C sl Φ).re =
      (∑ l ∈ Finset.range (B.k + 1), atomMu F C l * Φ (F.tq l)).re +
      (∑ s ∈ Finset.range (B.k * B.sub), ∫ t in x s..x (s + 1), f (s / B.sub) t).re := by
    rw [sval_re F C sl hΦc (sym_phi d θ θ' i c), hk]
    congr 2
    have := sum_split_sub f hfc B.sub hB.sub_pos x B.k
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx_t j, hx_t (j + 1)]
  -- the computed value
  have hcomp : ∑ r ∈ Finset.range S.ntot, muS F B q C sl r * Φ (qc0 B q r) =
      (∑ s ∈ Finset.range (B.k * B.sub), ∑ a ∈ Finset.range 40,
        ((h * qw q a : ℝ) : ℂ) * f (s / B.sub) (midS B s + h * qx q a)) +
      ∑ l ∈ Finset.range (B.k + 1), atomMu F C l * Φ (F.tq l) := by
    rw [hS.ntot, add_assoc, Finset.sum_range_add]
    congr 1
    · rw [sum_range_mul]
      refine Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun a ha => ?_))
      have ha' : a < nQ := Finset.mem_range.mp ha
      have hs' := Finset.mem_range.mp hs
      have hr : s * nQ + a < B.k * B.sub * nQ :=
        calc s * nQ + a < (s + 1) * nQ := by rw [add_mul, one_mul]; omega
          _ ≤ B.k * B.sub * nQ := Nat.mul_le_mul_right _ hs'
      have hdiv : (s * nQ + a) / nQ = s := by
        rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < nQ), Nat.div_eq_of_lt ha', add_zero]
      have hmod : (s * nQ + a) % nQ = a := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
      have ht : qc0 B q (s * nQ + a) = midS B s + h * qx q a := by
        unfold qc0
        rw [if_pos hr, hdiv, hmod, midS_eq, hh]
        unfold hw
        push_cast
        ring
      unfold muS
      rw [if_pos hr, hdiv, hmod, ht]
      simp only [hf, hh]
      push_cast
      ring
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      have hr : ¬ B.k * B.sub * nQ + l < B.k * B.sub * nQ := by omega
      have ht : qc0 B q (B.k * B.sub * nQ + l) = F.tq l := by
        unfold qc0
        rw [if_neg hr, Nat.add_sub_cancel_left]
        unfold Family.tq
        rw [hF.P_eq]; push_cast; ring
      unfold muS
      rw [if_neg hr, Nat.add_sub_cancel_left, ht]
  -- the error of one subinterval
  set e : ℕ → ℕ := fun s => if d then
      (5 * cn * aget S.neg s) / 4194304 + (5 * rn * S.blk.zsup true) / 4096 + 2
    else (5 * (cn + 16 * rn)) / 32768 + 1 with he
  have hsub : ∀ s < B.k * B.sub,
      ‖(∫ t in x s..x (s + 1), f (s / B.sub) t) - ∑ a ∈ Finset.range 40,
        ((h * qw q a : ℝ) : ℂ) * f (s / B.sub) (midS B s + h * qx q a)‖ * ρ ^ i * 2 ^ 128 ≤
      (((((aget (gOf S L) s) <<< e s) * S.blk.wsup d) >>> (215 : ℕ) + 1 : ℕ)) := by
    intro s hs
    have hj : s / B.sub < B.k := by rw [Nat.div_lt_iff_lt_mul hB.sub_pos]; exact hs
    set j := s / B.sub with hjd
    set fc : ℂ → ℂ := fun z => 2 * gden F sl j z * phiC d θ θ' i c z * ((ρ : ℂ) ^ i) with hfcd
    set G : ℝ := ((aget (gOf S L) s : ℕ) : ℝ) / 2 ^ 128 with hG
    set M : ℝ := G * 2 ^ e s * S.blk.wsup d with hM
    have hblk : S.blk = B := hS.blk
    have hmid2 : midS B s ≤ F.band := by
      rw [midS_eq, band_eq hF]
      have h1 : (2 * s + 1 : ℝ) ≤ 2 * (B.k * B.sub : ℕ) := by
        have : 2 * s + 1 ≤ 2 * (B.k * B.sub) := by omega
        exact_mod_cast this
      refine le_trans (mul_le_mul_of_nonneg_right h1 hh0.le) (le_of_eq ?_)
      have h2 : (B.P : ℝ) ≠ 0 := by exact_mod_cast hB.P_pos.ne'
      have h3 : (B.sub : ℝ) ≠ 0 := by exact_mod_cast hB.sub_pos.ne'
      unfold hw
      push_cast
      field_simp
    have hmid1 : midS B s ≤ 1 := hmid2.trans (band_lt_one hF hB).le
    have hmid0 : 0 ≤ midS B s := by unfold midS; positivity
    have hdisc : ∀ t ∈ closedBall (midS B s : ℂ) (discR B), |t.im| ≤ 1 / 8 ∧ ‖t‖ ≤ 2 := by
      intro t ht
      have h1 : ‖t - (midS B s : ℂ)‖ ≤ 1 / 8 := by
        rw [mem_closedBall, dist_eq_norm] at ht
        exact ht.trans (discR_le B)
      constructor
      · have := Complex.abs_im_le_norm (t - (midS B s : ℂ))
        simp at this
        linarith
      · have h2 := norm_le_norm_add_norm_sub' t (midS B s : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hmid0] at h2
        linarith
    have hdiff : ∀ t ∈ closedBall (midS B s : ℂ) (discR B), DifferentiableAt ℂ fc t := by
      intro t ht
      have hti := (hdisc t ht).1
      have hne : t + (θ : ℂ) * I ≠ 0 ∧ (θ : ℂ) - t * I ≠ 0 := by
        have hθ8 := thR_gt hB
        rw [← hθ] at hθ8
        have him := (abs_le.mp hti).1
        constructor
        · intro h0
          have := congrArg Complex.im h0
          simp at this
          linarith
        · intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith
      have hgd : Differentiable ℂ (fun z => gden F sl j z) := by
        have key : ∀ l : List SEnt, Differentiable ℂ (fun z => gden F l j z) := by
          intro l
          induction l with
          | nil =>
            have : (fun z => gden F [] j z) = fun _ => 0 := by funext z; simp [gden]
            rw [this]; exact differentiable_const _
          | cons a l ih =>
            have : (fun z => gden F (a :: l) j z) = fun z =>
                ((a.2.1 : ℂ) * F.g2 j ((a.1 : ℝ) / 2) z
                  + (a.2.2 : ℂ) * F.g1 j ((a.1 : ℝ) / 2) z) + gden F l j z := by
              funext z; simp [gden]
            rw [this]
            refine ((Differentiable.const_mul ?_ _).add (Differentiable.const_mul ?_ _)).add ih
            · unfold Family.g2; fun_prop
            · unfold Family.g1; fun_prop
        exact key sl
      have hwk : DifferentiableAt ℂ (fun z => wk d θ z) t := by
        cases d
        · simp only [wk, Bool.false_eq_true, if_false]; exact differentiableAt_const _
        · simp only [wk, if_true]
          have h1 : DifferentiableAt ℂ (fun z : ℂ => (θ : ℂ) - z * I) t :=
            (differentiableAt_const _).sub (differentiableAt_id.mul_const _)
          exact h1.inv hne.2
      have hfk : DifferentiableAt ℂ (fun z => fk d θ θ' z) t := by
        cases d
        · simp only [fk, Bool.false_eq_true, if_false]; exact differentiableAt_id
        · simp only [fk, if_true]
          have h1 : DifferentiableAt ℂ (fun z : ℂ => z + (θ : ℂ) * I) t :=
            differentiableAt_id.add (differentiableAt_const _)
          exact ((h1.inv hne.1).neg).sub (differentiableAt_const _)
      have hphi : DifferentiableAt ℂ (fun z => phiC d θ θ' i c z) t := by
        unfold phiC
        exact (hwk.mul (((hfk.const_mul _).pow i).div_const _)).mul
          (((hfk.const_mul _).mul_const _).cexp)
      exact (((hgd t).const_mul 2).mul hphi).mul_const _
    have hdiscR : ∀ t ∈ closedBall (midS B s : ℂ) (discR B), |t.im| ≤ discR B := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm] at ht
      have := Complex.abs_im_le_norm (t - (midS B s : ℂ))
      simp at this
      exact this.trans ht
    have hnorm : ∀ t ∈ closedBall (midS B s : ℂ) (discR B), ‖fc t‖ ≤ M := by
      intro t ht
      obtain ⟨hti, ht2⟩ := hdisc t ht
      have hS0 := hS.s0 j hj
      rw [← hk] at hS0
      set S0 := ∑ l ∈ Finset.Ico (j + 1) (F.k + 1), ‖F.qc l‖ with hS0d
      have hS00 : 0 ≤ S0 := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hgb := norm_gden_le (band_lt_one hF hB).le (le_refl S0) sl (hdiscR t ht) (discR_le B) ht2
      have hsb : s < S.blk.k * S.blk.sub := by rw [hblk]; exact hs
      have hjs : s / S.blk.sub = j := by rw [hblk]
      have hgo := gBound_le_gOf (S := S) hL hsb hS00 (by rw [hjs]; exact hS0)
      rw [show discR S.blk = discR B by rw [hblk]] at hgo
      have h2g : 2 * gBound (discR B) sl S0 ≤ G := by
        rw [hG, le_div_iff₀ (by positivity)]; exact hgo
      have hwkb : ‖wk d θ t‖ ≤ S.blk.wsup d := by rw [hblk]; exact (norm_wk_le hB d hti).1
      have hfkb : ‖fk d θ θ' t‖ ≤ (S.blk.zsup d : ℝ) := by
        rw [hblk]; exact norm_fk_le hB d hti ht2
      have hpow : ‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ * ρ ^ i ≤
          Real.exp (π * (S.blk.zsup d * ρ)) := by
        have h1 : ‖(π : ℂ) * I * fk d θ θ' t‖ ≤ π * S.blk.zsup d := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
          exact mul_le_mul_of_nonneg_left hfkb Real.pi_pos.le
        have h2 := norm_pow_div_factorial_le _ h1 i
        refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0 i)).trans ?_
        have h3 := Real.pow_div_factorial_le_exp (π * (S.blk.zsup d * ρ))
          (by have := Real.pi_pos; positivity) i
        refine le_trans (le_of_eq ?_) h3
        rw [show π * (S.blk.zsup d * ρ) = (π * S.blk.zsup d) * ρ by ring, mul_pow (π * S.blk.zsup d)]
        ring
      have hexp : Real.exp (π * (S.blk.zsup d * ρ)) *
          ‖Complex.exp (π * I * fk d θ θ' t * c)‖ ≤ 2 ^ e s := by
        rw [norm_cexp_piI, ← Real.exp_add]
        cases d
        · have h1 : -(π * c * (fk false θ θ' t).im) ≤ π * (c / 8) := by
            simp only [fk, Bool.false_eq_true, if_false]
            have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hti).1
              (mul_nonneg Real.pi_pos.le hc0)
            nlinarith
          have hz : (S.blk.zsup false : ℝ) = 2 := by simp [Blk.zsup]
          refine (Real.exp_le_exp.mpr (add_le_add le_rfl h1)).trans ?_
          rw [hz, show π * (2 * ρ) + π * (c / 8) = π * (2 * ρ + c / 8) by ring]
          refine exp_pi_le ?_
          have e1 : e s = (5 * (cn + 16 * rn)) / 32768 + 1 := by simp [he]
          rw [e1]
          have h3 : 5 * (cn + 16 * rn) ≤ 32768 * ((5 * (cn + 16 * rn)) / 32768 + 1) := by omega
          have h4 : (5 : ℝ) * (cn + 16 * rn) ≤
              32768 * (((5 * (cn + 16 * rn)) / 32768 + 1 : ℕ) : ℝ) := by exact_mod_cast h3
          rw [hρ, hc]
          linarith
        · have h0 := negOf_bound hB s ht
          rw [← hθ, ← hθ', ← hS.neg s hs] at h0
          have h1 : -(π * c * (fk true θ θ' t).im) ≤ π * (c * (aget S.neg s / 1024)) := by
            have h2 := mul_le_mul_of_nonneg_left h0 (mul_nonneg Real.pi_pos.le hc0)
            nlinarith
          refine (Real.exp_le_exp.mpr (add_le_add le_rfl h1)).trans ?_
          rw [← mul_add]
          refine exp_pi_le ?_
          have e1 : e s = (5 * cn * aget S.neg s) / 4194304 +
              (5 * rn * S.blk.zsup true) / 4096 + 2 := by simp [he]
          rw [e1]
          set n1 := aget S.neg s with hn1
          set Z := S.blk.zsup true with hZ
          have h3 : 5 * cn * n1 ≤ 4194304 * ((5 * cn * n1) / 4194304 + 1) := by omega
          have h4 : 5 * rn * Z ≤ 4096 * ((5 * rn * Z) / 4096 + 1) := by omega
          have h5 : (5 : ℝ) * cn * n1 ≤
              4194304 * ((((5 * cn * n1) / 4194304 : ℕ) : ℝ) + 1) := by exact_mod_cast h3
          have h6 : (5 : ℝ) * rn * Z ≤ 4096 * ((((5 * rn * Z) / 4096 : ℕ) : ℝ) + 1) := by
            exact_mod_cast h4
          rw [hρ, hc]
          push_cast
          linarith
      have e1 : ‖fc t‖ = (2 * ‖gden F sl j t‖) * ‖wk d θ t‖ *
          (‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ * ρ ^ i) *
          ‖Complex.exp (π * I * fk d θ θ' t * c)‖ := by
        have e2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [hfcd]
        unfold phiC
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, e2, norm_pow (ρ : ℂ),
          Complex.norm_real, Real.norm_of_nonneg hρ0]
        ring
      rw [e1, hM]
      have hG0 : 0 ≤ G := by rw [hG]; positivity
      calc (2 * ‖gden F sl j t‖) * ‖wk d θ t‖ *
              (‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ * ρ ^ i) *
              ‖Complex.exp (π * I * fk d θ θ' t * c)‖
          ≤ G * S.blk.wsup d * (Real.exp (π * (S.blk.zsup d * ρ))) *
              ‖Complex.exp (π * I * fk d θ θ' t * c)‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
              ((mul_le_mul_of_nonneg_left hgb zero_le_two).trans h2g) hwkb (norm_nonneg _) hG0)
              hpow (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 i))
              (mul_nonneg hG0 (Nat.cast_nonneg _))) (norm_nonneg _)
        _ = G * S.blk.wsup d * (Real.exp (π * (S.blk.zsup d * ρ)) *
              ‖Complex.exp (π * I * fk d θ θ' t * c)‖) := by ring
        _ ≤ G * S.blk.wsup d * 2 ^ e s :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hG0 (Nat.cast_nonneg _))
        _ = _ := by ring
    have hq := quad_piece hQ (f := fc) (c := midS B s) (r := h) (M := M) hh0 (hw_le_discR hB) (discR_le B)
      hdiff hnorm
    have hlo : midS B s - h = x s := by rw [midS_eq]; simp only [hx, ← hh]; ring
    have hhi : midS B s + h = x (s + 1) := by
      rw [midS_eq]; simp only [hx, ← hh]; push_cast; ring
    rw [hlo, hhi] at hq
    have hfr : ∀ t : ℝ, fc (t : ℂ) = f j t * (ρ : ℂ) ^ i := fun t => rfl
    have e1 : (∫ t in x s..x (s + 1), fc (t : ℂ)) =
        (∫ t in x s..x (s + 1), f j t) * (ρ : ℂ) ^ i := by
      simp_rw [hfr]
      exact intervalIntegral.integral_mul_const _ _
    have e2 : ∑ a ∈ Finset.range 40, ((h * qw q a : ℝ) : ℂ) *
          fc ((midS B s + h * qx q a : ℝ) : ℂ) =
        (∑ a ∈ Finset.range 40, ((h * qw q a : ℝ) : ℂ) * f j (midS B s + h * qx q a)) *
          (ρ : ℂ) ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hfr]; ring
    rw [e1, e2, ← sub_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0] at hq
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
    set N := ((aget (gOf S L) s) <<< e s) * S.blk.wsup d with hN
    have e3 : M * (2 ^ 215)⁻¹ * 2 ^ 128 = (N : ℝ) / 2 ^ 215 := by
      rw [hM, hG, hN, Nat.shiftLeft_eq]
      push_cast
      field_simp
    rw [e3, Nat.cast_add, Nat.cast_one, Nat.shiftRight_eq_div_pow]
    have := natDiv_bound N (2 ^ 215) (by positivity)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  -- assemble
  have htot : (qErr S (gOf S L) d cn rn : ℝ) = ∑ s ∈ Finset.range (B.k * B.sub),
      (((((aget (gOf S L) s) <<< e s) * S.blk.wsup d) >>> (215 : ℕ) + 1 : ℕ) : ℝ) := by
    have hbk : S.blk.k * S.blk.sub = B.k * B.sub := by rw [hS.blk]
    unfold qErr
    dsimp only
    rw [hbk]
    cases d
    · simp only [Bool.false_eq_true, if_false, he]
      rw [sumNat_eq, Nat.cast_sum]
    · simp only [if_true, he]
      rw [sumNat_eq, Nat.cast_sum]
  rw [htot, hcomp, hexact]
  have ed : ∀ a b m : ℂ, (a + b).re - (b.re + m.re) = (a - m).re := by
    intro a b m
    rw [Complex.add_re, Complex.sub_re]; ring
  rw [ed]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (le_of_eq (norm_sub_rev _ _))) (pow_nonneg hρ0 i))
    (by positivity)) ?_
  rw [← Finset.sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (pow_nonneg hρ0 i)) (by positivity)) ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum (fun s hs => hsub s (Finset.mem_range.mp hs))

end SQC
