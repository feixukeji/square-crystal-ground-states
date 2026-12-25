import SQ.Num.Error

/-!
# Exact jets of the interpolation functions and soundness of `fJet`, `fRem`
-/

open MeasureTheory Set Complex intervalIntegral Metric
open scoped Real ComplexConjugate

namespace SQC

open SQ SQ.Family

/-! ### Exact jets -/

/-- `F k` is the `k`-th normalised derivative of `F 0` -/
def IsJet (F : ℕ → ℝ → ℝ) : Prop := ∀ k x, HasDerivAt (F k) ((k + 1) * F (k + 1) x) x

namespace IsJet
variable {F G : ℕ → ℝ → ℝ}
lemma add (hF : IsJet F) (hG : IsJet G) : IsJet (fun k x => F k x + G k x) := fun k x =>
  ((hF k x).add (hG k x)).congr_deriv (by ring)
lemma sub (hF : IsJet F) (hG : IsJet G) : IsJet (fun k x => F k x - G k x) := fun k x =>
  ((hF k x).sub (hG k x)).congr_deriv (by ring)
lemma const_mul (a : ℝ) (hF : IsJet F) : IsJet (fun k x => a * F k x) := fun k x =>
  ((hF k x).const_mul a).congr_deriv (by ring)
lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ → ℝ} (hF : ∀ i ∈ s, IsJet (F i)) :
    IsJet (fun k x => ∑ i ∈ s, F i k x) := fun k x => by
  have h := HasDerivAt.fun_sum (fun i hi => hF i hi k x)
  exact h.congr_deriv (by rw [Finset.mul_sum])
lemma shift (hF : IsJet F) : IsJet (fun k x => (k + 1) * F (k + 1) x) := fun k x =>
  ((hF (k + 1) x).const_mul ((k : ℝ) + 1)).congr_deriv (by push_cast; ring)
end IsJet

variable {F : Family}

lemma continuous_phi2 (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (i : ℕ) :
    Continuous (fun p : ℝ × ℝ => phi d θ θ' i p.1 p.2) := by
  unfold phi phiC
  have h1 : Continuous (fun p : ℝ × ℝ => fk d θ θ' ((p.2 : ℝ) : ℂ)) :=
    (continuous_fk d hθ θ').comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ => wk d θ ((p.2 : ℝ) : ℂ)) :=
    (continuous_wk d hθ).comp continuous_snd
  exact (h2.mul (((continuous_const.mul h1).pow i).div_const _)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul h1).mul
      (Complex.continuous_ofReal.comp continuous_fst)))

lemma hasDerivAt_spec {I : Type*} [Countable I] (S : F.Spec I) (d : Bool) {θ : ℝ} (hθ : 0 < θ)
    (θ' : ℝ) (i : ℕ) (s : ℝ) :
    HasDerivAt (fun s => (S.app (phi d θ θ' i s)).re)
      ((i + 1) * (S.app (phi d θ θ' (i + 1) s)).re) s := by
  have hcont : Continuous (fun p : ℝ × ℝ => ((i : ℂ) + 1) * phi d θ θ' (i + 1) p.1 p.2) :=
    continuous_const.mul (continuous_phi2 d hθ θ' (i + 1))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 2) (b := s + 2)).prod
    (isCompact_Icc (a := -F.band) (b := F.band))).exists_bound_of_continuousOn
    hcont.continuousOn
  have h := S.hasDerivAt_app (fun s => phi d θ θ' i s)
    (fun s t => ((i : ℂ) + 1) * phi d θ θ' (i + 1) s t)
    (fun s => continuous_phi d hθ θ' i s)
    (fun s => continuous_const.mul (continuous_phi d hθ θ' (i + 1) s))
    (fun s t => hasDerivAt_phi d θ θ' i s t) s C (fun s' hs' t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      exact hC (s', t) ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩)
  have e : S.app (fun t => ((i : ℂ) + 1) * phi d θ θ' (i + 1) s t) =
      ((i : ℂ) + 1) * S.app (phi d θ θ' (i + 1) s) := by
    unfold Family.Spec.app
    rw [← tsum_mul_left]
    refine tsum_congr (fun p => ?_)
    have : (S.A p).app (fun t => ((i : ℂ) + 1) * phi d θ θ' (i + 1) s t) =
        ((i : ℂ) + 1) * (S.A p).app (phi d θ θ' (i + 1) s) := by
      unfold Family.Atom.app
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    rw [this]; ring
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  refine h'.congr_deriv ?_
  rw [Complex.reCLM_apply, e]
  have : ((i : ℂ) + 1) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]

lemma isJet_val (D : F.FreeData) (x : F.Xsp) (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) :
    IsJet (fun i s => val D x (phi d θ θ' i s)) := by
  intro i s
  unfold val
  refine ((hasDerivAt_spec (fixSpec D) d hθ θ' i s).add
    (hasDerivAt_spec (serSpec x) d hθ θ' i s)).congr_deriv ?_
  ring

/-! ### Linearity and bounds -/

lemma serSpec_add (x y : F.Xsp) {Φ : ℝ → ℂ} (hΦ : Continuous Φ) :
    (serSpec (x + y)).app Φ = (serSpec x).app Φ + (serSpec y).app Φ := by
  unfold Family.Spec.app
  rw [← ((serSpec x).summable_app hΦ).tsum_add ((serSpec y).summable_app hΦ)]
  refine tsum_congr (fun p => ?_)
  show (((x + y) p : ℝ) : ℂ) * ((serSpec x).A p).app Φ =
    (x p : ℂ) * ((serSpec x).A p).app Φ + (y p : ℂ) * ((serSpec x).A p).app Φ
  rw [lp.coeFn_add, Pi.add_apply]
  push_cast; ring

lemma val_split (D : F.FreeData) (x xr : F.Xsp) {Φ : ℝ → ℂ} (hΦ : Continuous Φ) :
    val D x Φ = val D xr Φ + ((serSpec (x - xr)).app Φ).re := by
  unfold val
  have h := serSpec_add xr (x - xr) hΦ
  rw [add_sub_cancel] at h
  rw [h, Complex.add_re]
  ring

lemma norm_serSpec_le (e : F.Xsp) {Φ : ℝ → ℂ} {S Q : ℝ} (hS : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ S)
    (hb : F.band ≤ 1) (hQ : F.qsum ≤ Q) : ‖(serSpec e).app Φ‖ ≤ 20 * Q * S * ‖e‖ := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by rw [abs_zero]; exact F.band_nonneg))
  have hq0 : 0 ≤ F.qsum := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hQ0 : 0 ≤ Q := hq0.trans hQ
  have hb0 := F.band_nonneg
  have hπ := Real.pi_pos
  have h4 : π * F.band ≤ 3.15 :=
    (mul_le_mul Real.pi_lt_d2.le hb hb0 (by norm_num)).trans (by norm_num)
  have hA : ∀ p : F.Node × Bool, ‖((serSpec e).A p).app Φ‖ ≤ 20 * Q * S := by
    rintro ⟨n, b⟩
    have hqq : 2 * F.qsum ≤ 2 * Q := by linarith
    cases b
    · show ‖(F.A2 (nval n)).app Φ‖ ≤ _
      refine (F.norm_app_A2_le (nval n) hS).trans ?_
      have h5 : (π * F.band) ^ 2 ≤ 10 :=
        (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)
      refine (mul_le_mul hqq (mul_le_mul_of_nonneg_right h5 hS0) (by positivity)
        (by positivity)).trans (le_of_eq ?_)
      ring
    · show ‖(F.A1 (nval n)).app Φ‖ ≤ _
      refine (F.norm_app_A1_le (nval n) hS).trans ?_
      refine (mul_le_mul hqq (mul_le_mul_of_nonneg_right h4 hS0) (by positivity)
        (by positivity)).trans ?_
      have : 0 ≤ Q * S := mul_nonneg hQ0 hS0
      nlinarith
  have hsum := Xsp_summable e
  have h1 : ∀ p, ‖((e p : ℝ) : ℂ) * ((serSpec e).A p).app Φ‖ ≤ |e p| * (20 * Q * S) := by
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hA p) (abs_nonneg _)
  have h2 : Summable (fun p => ‖((e p : ℝ) : ℂ) * ((serSpec e).A p).app Φ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 (hsum.mul_right _)
  unfold Family.Spec.app
  refine (norm_tsum_le_tsum_norm h2).trans ((h2.tsum_le_tsum h1 (hsum.mul_right _)).trans
    (le_of_eq ?_))
  rw [tsum_mul_right, ← Xsp_norm]
  ring

/-- bound for `ρ^i` times the kernel on the real segment at `s ≥ yn/4096` -/
noncomputable def supB (B : Blk) (d : Bool) (i yn rn : ℕ) : ℝ :=
  B.wr d * ((π * B.zr d * (rn / 4096)) ^ i / i.factorial) * (2 ^ decayExp B d yn)⁻¹

variable {B : Blk}

lemma norm_phi_le (hF : FamOk F B) (hB : BlkOk B) (d : Bool) (i yn rn : ℕ) {y : ℝ}
    (hy : (yn : ℝ) / 4096 ≤ y) {t : ℝ} (ht : |t| ≤ F.band) :
    ‖phi d (thR B) (thR' B) i y t‖ * (rn / 4096 : ℝ) ^ i ≤ supB B d i yn rn := by
  set θ := thR B with hθ
  set θ' := thR' B with hθ'
  set ρ : ℝ := rn / 4096 with hρ
  have hθ0 : 0 < θ := thR_pos hB
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hb := band_lt_one hF hB
  have htdiv : (1 : ℝ) / θ ≤ ((B.td / B.tn : ℕ) : ℝ) + 1 := by
    have htn : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
    have e : (1 : ℝ) / θ = (B.td : ℝ) / B.tn := by rw [hθ]; unfold thR; rw [one_div_div]
    rw [e]
    exact le_div_succ B.td B.tn htn
  have hinv : θ⁻¹ ≤ ((B.td / B.tn : ℕ) : ℝ) + 1 := by rw [← one_div]; exact htdiv
  have hsn : θ' ≤ ((B.sn / B.sd : ℕ) : ℝ) + 1 := le_div_succ B.sn B.sd hB.sd_pos
  have hw : ‖wk d θ t‖ ≤ B.wr d := by
    cases d
    · simp [wk, Blk.wr]
    · show ‖lam θ t‖ ≤ _
      refine (norm_lam_le hθ0 t).trans (hinv.trans (le_of_eq ?_))
      simp [Blk.wr]
  have hf : ‖fk d θ θ' t‖ ≤ B.zr d := by
    cases d
    · simp only [fk, Bool.false_eq_true, if_false, Blk.zr, Nat.cast_one]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans hb.le
    · show ‖zz θ θ' t‖ ≤ _
      refine (norm_zz_le hθ0 θ' t).trans ?_
      rw [abs_of_pos (thR'_pos hB)]
      refine (add_le_add hinv hsn).trans (le_of_eq ?_)
      simp [Blk.zr]; ring
  have hexp : ‖Complex.exp (π * I * fk d θ θ' t * y)‖ ≤ (2 ^ decayExp B d yn)⁻¹ := by
    cases d
    · rw [norm_cexp_piI]
      have : (fk false θ θ' (t : ℂ)).im = 0 := by simp [fk]
      rw [this, mul_zero, neg_zero, Real.exp_zero]
      simp [decayExp]
    · rw [norm_cexp_piI]
      have hgap := gap_pos' hF hB
      rw [← hθ, ← hθ'] at hgap
      have him : gap θ θ' F.band ≤ (fk true θ θ' (t : ℂ)).im := gap_le_im hθ0 ht
      set N : ℕ := B.sd * (B.tn * B.td * (B.P * B.P)) -
        B.sn * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td)) with hN
      set Dn : ℕ := B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td) with hDn
      have hgq : gap θ θ' F.band = (N : ℝ) / ((B.sd : ℝ) * Dn) := by
        rw [hθ, hθ', gap_eq hF hB, hN, Nat.cast_sub hB.gap.le]
      have hdec : decayExp B true yn = (9 * N * yn) / (2 * B.sd * Dn * 4096) := rfl
      have hDn0 : 0 < Dn := by
        have h1 : 0 < B.tn := by have := hB.th_gt; have := hB.td_pos; omega
        exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos h1 h1)
          (Nat.mul_pos hB.P_pos hB.P_pos)) _
      set m : ℕ := decayExp B true yn with hm
      have h1 : m * (2 * B.sd * Dn * 4096) ≤ 9 * N * yn := by
        rw [hdec]; exact Nat.div_mul_le_self _ _
      have h2 : (m : ℝ) * (2 * B.sd * Dn * 4096) ≤ 9 * N * yn := by exact_mod_cast h1
      have hsd : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
      have hDr : (0 : ℝ) < Dn := by exact_mod_cast hDn0
      have h3 : (m : ℝ) ≤ 9 / 2 * gap θ θ' F.band * (yn / 4096) := by
        have e : 9 / 2 * ((N : ℝ) / ((B.sd : ℝ) * Dn)) * (yn / 4096) =
            (9 * N * yn) / (2 * B.sd * Dn * 4096) := by
          field_simp
        rw [hgq, e, le_div_iff₀ (by positivity)]
        exact h2
      refine exp_neg_le_two_pow ?_
      have h4 : gap θ θ' F.band * (yn / 4096) ≤ (fk true θ θ' (t : ℂ)).im * y :=
        mul_le_mul him hy (by positivity) (hgap.le.trans him)
      have h5 : 0 ≤ gap θ θ' F.band * (yn / 4096) := mul_nonneg hgap.le (by positivity)
      have h6 : 3.14 * (gap θ θ' F.band * (yn / 4096)) ≤
          π * ((fk true θ θ' (t : ℂ)).im * y) :=
        mul_le_mul Real.pi_gt_d2.le h4 h5 Real.pi_pos.le
      nlinarith
  unfold phi phiC supB
  rw [norm_mul, norm_mul, ← hρ]
  have hpow : ‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ * ρ ^ i ≤
      (π * B.zr d * ρ) ^ i / i.factorial := by
    have h1 : ‖(π : ℂ) * I * fk d θ θ' t‖ ≤ π * B.zr d := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left hf Real.pi_pos.le
    refine (mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le _ h1 i)
      (pow_nonneg hρ0 i)).trans (le_of_eq ?_)
    rw [mul_pow (π * B.zr d)]; ring
  have hw0 : (0 : ℝ) ≤ B.wr d := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (π * B.zr d * ρ) ^ i / i.factorial := by
    have := Real.pi_pos
    positivity
  calc ‖wk d θ t‖ * ‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ *
          ‖Complex.exp (π * I * fk d θ θ' t * y)‖ * ρ ^ i
      = ‖wk d θ t‖ * (‖(π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)‖ * ρ ^ i) *
          ‖Complex.exp (π * I * fk d θ θ' t * y)‖ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hw hpow (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 i)) hw0)
        hexp (norm_nonneg _) (mul_nonneg hw0 hp0)

lemma norm_sval_le (hF : FamOk F B) (hB : BlkOk B) {S : Spec} (hQ : F.qsum ≤ S.stot)
    {L : CList} {C : ℝ} {sl : List SEnt} (hL : ListOk F L C sl) {Φ : ℝ → ℂ} {A : ℝ}
    (hA : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ A) :
    ‖sval F C sl Φ‖ * 2 ^ 128 ≤ (massBound S L : ℝ) * A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by rw [abs_zero]; exact F.band_nonneg))
  have hb := (band_lt_one hF hB).le
  have hb0 := F.band_nonneg
  have h4 : π * F.band ≤ 3.15 :=
    (mul_le_mul Real.pi_lt_d2.le hb hb0 (by norm_num)).trans (by norm_num)
  have h5 : (π * F.band) ^ 2 ≤ 10 := by
    have := Real.pi_pos
    exact (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)
  have hq0 : 0 ≤ F.qsum := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hqq : 2 * F.qsum ≤ 2 * (S.stot : ℝ) := by linarith
  have e2 : ∀ m : ℝ, ‖(F.A2 m).app Φ‖ ≤ (S.m2 : ℝ) * A := by
    intro m
    refine (F.norm_app_A2_le m hA).trans ?_
    refine (mul_le_mul hqq (mul_le_mul_of_nonneg_right h5 hA0) (by positivity)
      (by positivity)).trans (le_of_eq ?_)
    unfold Spec.m2; push_cast; ring
  have e1 : ∀ m : ℝ, ‖(F.A1 m).app Φ‖ ≤ (S.m1 : ℝ) * A := by
    intro m
    refine (F.norm_app_A1_le m hA).trans ?_
    refine (mul_le_mul hqq (mul_le_mul_of_nonneg_right h4 hA0) (by positivity)
      (by positivity)).trans ?_
    unfold Spec.m1; push_cast
    have : 0 ≤ (S.stot : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0
    nlinarith
  have e0 : ‖F.A0.app Φ‖ ≤ (S.m0 : ℝ) * A := by
    refine (F.norm_app_A0_le hA).trans ?_
    refine (mul_le_mul_of_nonneg_right hqq hA0).trans (le_of_eq ?_)
    unfold Spec.m0; push_cast; ring
  have hmass : massBound S L = L.C.absHi * S.m0 +
      (L.ent.toList.map (fun e => e.c.absHi * S.m2 + e.d.absHi * S.m1)).sum := by
    unfold massBound
    rw [← Array.foldl_toList]
    have h := foldl_add_nat (fun e : Ent => e.c.absHi * S.m2 + e.d.absHi * S.m1) L.ent.toList
      (L.C.absHi * S.m0)
    rw [← h]
    exact congrArg (fun f => List.foldl f (L.C.absHi * S.m0) L.ent.toList)
      (by funext a e; rw [add_assoc])
  have hsum : ‖(sl.map (fun s => (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
        + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum‖ ≤
      (sl.map (fun s => |s.2.1| * ((S.m2 : ℝ) * A) + |s.2.2| * ((S.m1 : ℝ) * A))).sum := by
    refine (List.le_sum_of_subadditive norm (le_of_eq norm_zero) norm_add_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum (fun s _ => ?_)
    simp only [Function.comp_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (e2 _) (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (e1 _) (abs_nonneg _)
  have hent : (sl.map (fun s => 2 ^ 128 * (|s.2.1| * (S.m2 : ℝ) + |s.2.2| * (S.m1 : ℝ)))).sum ≤
      (((L.ent.toList.map (fun e => e.c.absHi * S.m2 + e.d.absHi * S.m1)).sum : ℕ) : ℝ) := by
    refine sum_le_of_forall₂ _ _ (EntOk F) (fun b c h => ?_) hL.ent
    have hc := abs_le_absHi_nat h.c
    have hd := abs_le_absHi_nat h.d
    have k1 := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) S.m2)
    have k2 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) S.m1)
    push_cast
    nlinarith [k1, k2]
  have hC := abs_le_absHi_nat hL.C
  unfold sval
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (b := ‖(C : ℂ)‖ *
    ((S.m0 : ℝ) * A)) (norm_mul_le_of_le le_rfl e0) hsum)) (by positivity)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, add_mul, hmass, Nat.cast_add, Nat.cast_mul, add_mul]
  refine add_le_add ?_ ?_
  · have k := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) S.m0) hA0)
    nlinarith [k]
  · have e : (sl.map (fun s => |s.2.1| * ((S.m2 : ℝ) * A) + |s.2.2| * ((S.m1 : ℝ) * A))).sum
        * 2 ^ 128 =
        (sl.map (fun s => 2 ^ 128 * (|s.2.1| * (S.m2 : ℝ) + |s.2.2| * (S.m1 : ℝ)))).sum * A := by
      rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left (fun s _ => ?_)
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hent hA0

end SQC
