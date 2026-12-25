import SQ.Num.Block

/-!
# Invertibility of the interpolation system and distance of the reference from the solution
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-! ### Sums over node coefficients -/

lemma lp_finite_mem {F : Family} {f : F.Node × Bool → ℝ} (s : Finset (F.Node × Bool))
    (h : ∀ p ∉ s, f p = 0) : Memℓp f 1 := by
  apply memℓp_gen
  refine summable_of_ne_finset_zero (s := s) (fun p hp => ?_)
  simp [h p hp]

lemma sum_exp_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, c ≤ t) : ∑ t ∈ T, r ^ t ≤ r ^ c * (1 - r)⁻¹ := by
  have h1 : ∑ t ∈ T, r ^ t = r ^ c * ∑ k ∈ T.image (fun t => t - c), r ^ k := by
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [← pow_add, Nat.add_sub_cancel' (hT t ht)]
    · intro a ha b hb e
      have h2 := hT a ha
      have h3 := hT b hb
      simp only at e
      omega
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)

/-! ### Decay of one block -/

variable {F : Family} {B : Blk}

lemma norm_phi_exp (hF : FamOk F B) (hB : BlkOk B) (i : ℕ) {y : ℝ} (hy : 0 ≤ y) {t : ℝ}
    (ht : |t| ≤ F.band) :
    ‖phi true (thR B) (thR' B) i y t‖ ≤
      B.wr true * ((π * B.zr true) ^ i / i.factorial) *
        Real.exp (-(π * gap (thR B) (thR' B) F.band * y)) := by
  have h := norm_phi_le hF hB true i 0 4096 (y := y) (by rw [Nat.cast_zero, zero_div]; exact hy) ht
  have hdec : decayExp B true 0 = 0 := by simp [decayExp]
  have hρ : ((4096 : ℕ) : ℝ) / 4096 = 1 := by norm_num
  unfold supB at h
  rw [hdec, hρ, one_pow, mul_one, pow_zero, inv_one, mul_one, mul_one] at h
  have hθ := thR_pos hB
  unfold phi phiC at h ⊢
  rw [norm_mul, norm_mul] at h ⊢
  have e1 : wk true (thR B) (t : ℂ) = lam (thR B) t := rfl
  have e2 : fk true (thR B) (thR' B) (t : ℂ) = zz (thR B) (thR' B) t := rfl
  have h1 : ‖wk true (thR B) (t : ℂ)‖ ≤ B.wr true := by
    rw [e1]
    refine (norm_lam_le hθ t).trans ?_
    have htn : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
    have e : (thR B)⁻¹ = (B.td : ℝ) / B.tn := by unfold thR; rw [inv_div]
    rw [e]
    unfold Blk.wr
    rw [if_pos rfl, Nat.cast_add, Nat.cast_one]
    exact le_div_succ B.td B.tn htn
  have h2 : ‖(π * I * fk true (thR B) (thR' B) t) ^ i / (i.factorial : ℂ)‖ ≤
      (π * B.zr true) ^ i / i.factorial := by
    refine norm_pow_div_factorial_le _ ?_ i
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, e2]
    refine mul_le_mul_of_nonneg_left ((norm_zz_le hθ _ t).trans ?_) Real.pi_pos.le
    rw [abs_of_pos (thR'_pos hB)]
    have htn : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
    have e : (thR B)⁻¹ = (B.td : ℝ) / B.tn := by unfold thR; rw [inv_div]
    have a1 := le_div_succ B.td B.tn htn
    have a2 := le_div_succ B.sn B.sd hB.sd_pos
    unfold Blk.zr
    rw [if_pos rfl, e]
    unfold thR'
    push_cast
    push_cast at a1 a2
    linarith
  have h3 : ‖Complex.exp (π * I * fk true (thR B) (thR' B) t * y)‖ ≤
      Real.exp (-(π * gap (thR B) (thR' B) F.band * y)) := by
    rw [e2]
    exact norm_wave_le hθ ht hy
  have hw0 : (0 : ℝ) ≤ B.wr true := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (π * B.zr true) ^ i / i.factorial := by
    have := Real.pi_pos
    positivity
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hw0) h3 (norm_nonneg _) (mul_nonneg hw0 hp0)

lemma tsum_bound (hF : FamOk F B) (hB : BlkOk B) :
    (1 - Real.exp (-(π * gap (thR B) (thR' B) F.band / 2)))⁻¹ ≤ B.tsum := by
  have hg := gap_pos' hF hB
  set g := gap (thR B) (thR' B) F.band with hgd
  set x := π * g / 2 with hx
  have hx0 : 0 < x := by rw [hx]; have := Real.pi_pos; positivity
  have h1 : 1 - Real.exp (-x) ≥ x / (1 + x) := by
    have h2 := Real.add_one_le_exp x
    have h3 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith)
    have e : x / (1 + x) = 1 - (1 + x)⁻¹ := by
      have : (1 : ℝ) + x ≠ 0 := by linarith
      field_simp
      ring
    rw [e]; linarith
  have h4 : (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
    have h5 : 0 < x / (1 + x) := div_pos hx0 (by linarith)
    refine (inv_anti₀ h5 h1).trans (le_of_eq ?_)
    rw [inv_div]
    field_simp
    ring
  have h6 : 1 + x⁻¹ ≤ 1 + 2 / (3 * g) := by
    have h7 : x⁻¹ = 2 / (π * g) := by rw [hx, inv_div]
    rw [h7]
    refine add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_two (by positivity) ?_)
    exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le hg.le
  have e : -(π * g / 2) = -x := by rw [hx]
  rw [e]
  refine (h4.trans h6).trans ?_
  set N : ℕ := B.sd * (B.tn * B.td * (B.P * B.P)) -
    B.sn * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td)) with hN
  set D : ℕ := B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td) with hD
  have hgq : g = (N : ℝ) / ((B.sd : ℝ) * D) := by
    rw [hgd, gap_eq hF hB, hN, Nat.cast_sub hB.gap.le]
  have hN0 : 0 < N := by rw [hN]; exact Nat.sub_pos_of_lt hB.gap
  have hts : B.tsum = 4 * ((2 * B.sd * D) / (9 * N) + 1) + 4 := rfl
  have h8 : ((2 * B.sd * D : ℕ) : ℝ) / ((9 * N : ℕ) : ℝ) ≤
      (((2 * B.sd * D) / (9 * N) : ℕ) : ℝ) + 1 := le_div_succ _ _ (by omega)
  have hD0 : 0 < D := by
    have h1 : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos h1 h1) (Nat.mul_pos hB.P_pos hB.P_pos)) _
  have e9 : ((2 * B.sd * D : ℕ) : ℝ) / ((9 * N : ℕ) : ℝ) = 2 / (9 * g) := by
    have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    have h2 : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
    have h3 : (B.sd : ℝ) ≠ 0 := by exact_mod_cast hB.sd_pos.ne'
    rw [hgq]; push_cast; field_simp
  rw [e9] at h8
  rw [hts, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h10 : 2 / (3 * g) = 3 * (2 / (9 * g)) := by field_simp; ring
  have h11 : 0 ≤ 2 / (9 * g) := by positivity
  rw [h10]
  linarith

lemma exp_le_decay (hF : FamOk F B) (hB : BlkOk B) (c : ℕ) :
    Real.exp (-(π * gap (thR B) (thR' B) F.band * c)) ≤ (2 ^ decayExp B true (4096 * c))⁻¹ := by
  have hg := gap_pos' hF hB
  set g := gap (thR B) (thR' B) F.band with hgd
  set N : ℕ := B.sd * (B.tn * B.td * (B.P * B.P)) -
    B.sn * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td)) with hN
  set D : ℕ := B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td) with hD
  have hgq : g = (N : ℝ) / ((B.sd : ℝ) * D) := by
    rw [hgd, gap_eq hF hB, hN, Nat.cast_sub hB.gap.le]
  have hdec : decayExp B true (4096 * c) = (9 * N * (4096 * c)) / (2 * B.sd * D * 4096) := rfl
  have hD0 : 0 < D := by
    have h1 : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos h1 h1) (Nat.mul_pos hB.P_pos hB.P_pos)) _
  set k : ℕ := decayExp B true (4096 * c) with hk
  have h1 : k * (2 * B.sd * D * 4096) ≤ 9 * N * (4096 * c) := by
    rw [hdec]; exact Nat.div_mul_le_self _ _
  have h2 : (k : ℝ) * (2 * B.sd * D * 4096) ≤ 9 * N * (4096 * c) := by exact_mod_cast h1
  have hsd : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have h3 : (k : ℝ) ≤ 9 / 2 * g * c := by
    have e : 9 / 2 * ((N : ℝ) / ((B.sd : ℝ) * D)) * c =
        (9 * N * (4096 * c)) / (2 * B.sd * D * 4096) := by field_simp
    rw [hgq, e, le_div_iff₀ (by positivity)]
    exact h2
  refine exp_neg_le_two_pow ?_
  have h4 : 3.14 * (g * c) ≤ π * (g * c) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (mul_nonneg hg.le (Nat.cast_nonneg _))
  have h5 : 0 ≤ g * c := mul_nonneg hg.le (Nat.cast_nonneg _)
  nlinarith

/-- a sum over the nodes `> c` of a quantity decaying like the dual kernel -/
lemma node_sum_le (hF : FamOk F B) (hB : BlkOk B) (c : ℕ) (s : Finset F.Node)
    (hs : ∀ n ∈ s, (c : ℝ) ≤ Family.nval n) (f : F.Node → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n ∈ s, f n ≤ A * Real.exp (-(π * gap (thR B) (thR' B) F.band * Family.nval n))) :
    ∑ n ∈ s, f n ≤ A * B.tsum * (2 ^ decayExp B true (4096 * c))⁻¹ := by
  have hg := gap_pos' hF hB
  set g := gap (thR B) (thR' B) F.band with hgd
  set r := Real.exp (-(π * g / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have := Real.pi_pos
    exact neg_neg_of_pos (by positivity)
  have h2n : ∀ n : F.Node, ∃ t : ℕ, Family.nval n = (t : ℝ) / 2 := by
    intro n
    obtain ⟨t, -, h⟩ := node_mem hF hB ⌈Family.nval n⌉₊ n (Nat.le_ceil _)
    exact ⟨t, h⟩
  choose t ht using h2n
  have hexp : ∀ n : F.Node, Real.exp (-(π * g * Family.nval n)) = r ^ t n := by
    intro n
    rw [hr, ← Real.exp_nat_mul, ht n]
    congr 1; ring
  have hinj : Set.InjOn t s := by
    intro a _ b _ h
    refine Family.nval_injective ?_
    rw [ht a, ht b, h]
  have h1 : ∑ n ∈ s, f n ≤ A * ∑ k ∈ s.image t, r ^ k := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    exact Finset.sum_le_sum (fun n hn => by rw [← hexp]; exact hf n hn)
  have h2 := sum_exp_half hr0 hr1 (2 * c) (s.image t) (fun k hk => by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have h := hs n hn
    rw [ht n] at h
    have : ((2 * c : ℕ) : ℝ) ≤ (t n : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have h3 : r ^ (2 * c) = Real.exp (-(π * g * c)) := by
    rw [hr, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h4 := tsum_bound hF hB
  rw [← hgd, ← hr] at h4
  have h5 := exp_le_decay hF hB c
  rw [← hgd] at h5
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) hA
  rw [h3, mul_comm]
  exact mul_le_mul h4 h5 (Real.exp_pos _).le (Nat.cast_nonneg _)

/-- the jet normalised at the nodes, bounded through the values -/
lemma jet_le {W : ℝ} {o g u0 u1 : ℝ} (ho : 0 < o) (hW : (1 + |g|) / o ≤ W) :
    |u0 / o| + |(u1 - g * u0) / o| ≤ W * (|u0| + |u1|) := by
  have h1 : |u0 / o| + |(u1 - g * u0) / o| ≤ (1 + |g|) / o * (|u0| + |u1|) := by
    rw [abs_div, abs_div, abs_of_pos ho, ← add_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ho.le
    have h2 := abs_sub u1 (g * u0)
    rw [abs_mul] at h2
    have h3 := abs_nonneg g
    have h4 := abs_nonneg u0
    have h5 := abs_nonneg u1
    nlinarith [mul_nonneg h3 h5]
  exact h1.trans (mul_le_mul_of_nonneg_right hW (by positivity))

end SQC
