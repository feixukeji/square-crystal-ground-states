import SQ.Num.Cover

/-!
# Soundness of the sine product barrier and of the tail check
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {F : Family} {B : Blk} {q : Quad}

/-! ### Jets of `sval` -/

lemma hasDerivAt_atom (A : F.Atom) (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (i : ℕ) (s : ℝ) :
    HasDerivAt (fun s => A.app (phi d θ θ' i s))
      (((i : ℂ) + 1) * A.app (phi d θ θ' (i + 1) s)) s := by
  have hcont : Continuous (fun p : ℝ × ℝ => ((i : ℂ) + 1) * phi d θ θ' (i + 1) p.1 p.2) :=
    continuous_const.mul (continuous_phi2 d hθ θ' (i + 1))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
    (isCompact_Icc (a := -F.band) (b := F.band))).exists_bound_of_continuousOn
    hcont.continuousOn
  have h := A.hasDerivAt_app (fun s => phi d θ θ' i s)
    (fun s t => ((i : ℂ) + 1) * phi d θ θ' (i + 1) s t)
    (fun s => continuous_phi d hθ θ' i s)
    (fun s => continuous_const.mul (continuous_phi d hθ θ' (i + 1) s))
    (fun s t => hasDerivAt_phi d θ θ' i s t) s C (fun s' hs' t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      exact hC (s', t) ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩)
  refine h.congr_deriv ?_
  unfold Family.Atom.app
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← MeasureTheory.integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)

lemma hasDerivAt_sval (C : ℝ) (sl : List SEnt) (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (i : ℕ)
    (s : ℝ) : HasDerivAt (fun s => sval F C sl (phi d θ θ' i s))
      (((i : ℂ) + 1) * sval F C sl (phi d θ θ' (i + 1) s)) s := by
  unfold sval
  rw [mul_add]
  refine HasDerivAt.add (((hasDerivAt_atom F.A0 d hθ θ' i s).const_mul (C : ℂ)).congr_deriv
    (by ring)) ?_
  induction sl with
  | nil => simpa using hasDerivAt_const s (0 : ℂ)
  | cons a l ih =>
    have e : (fun s => (List.map (fun p : SEnt => (p.2.1 : ℂ) * (F.A2 ((p.1 : ℝ) / 2)).app
          (phi d θ θ' i s) + (p.2.2 : ℂ) * (F.A1 ((p.1 : ℝ) / 2)).app (phi d θ θ' i s))
          (a :: l)).sum) = fun s => ((a.2.1 : ℂ) * (F.A2 ((a.1 : ℝ) / 2)).app (phi d θ θ' i s)
          + (a.2.2 : ℂ) * (F.A1 ((a.1 : ℝ) / 2)).app (phi d θ θ' i s)) +
        (l.map (fun p : SEnt => (p.2.1 : ℂ) * (F.A2 ((p.1 : ℝ) / 2)).app (phi d θ θ' i s)
          + (p.2.2 : ℂ) * (F.A1 ((p.1 : ℝ) / 2)).app (phi d θ θ' i s))).sum := by
      funext s; rw [List.map_cons, List.sum_cons]
    rw [e, List.map_cons, List.sum_cons, mul_add]
    refine HasDerivAt.add ?_ ih
    refine (((hasDerivAt_atom _ d hθ θ' i s).const_mul (a.2.1 : ℂ)).add
      ((hasDerivAt_atom _ d hθ θ' i s).const_mul (a.2.2 : ℂ))).congr_deriv (by ring)

lemma isJet_sval (C : ℝ) (sl : List SEnt) (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) :
    IsJet (fun i s => (sval F C sl (phi d θ θ' i s)).re) := by
  intro i s
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_sval (F := F) C sl d hθ θ' i s)
  refine h.congr_deriv ?_
  rw [Complex.reCLM_apply, show ((i : ℂ) + 1) = (((i : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

lemma sval_nil (Φ : ℝ → ℂ) : sval F 1 [] Φ = F.A0.app Φ := by
  simp [sval]

/-! ### The barrier -/

lemma barrier_sound (hF : FamOk F B) (hB : BlkOk B) (hQ : QuadOk q)
    (hden : ∀ r < (mkSpec q B).ntot, (den2 B (aget (mkSpec q B).t r)).pos = true)
    {kn kd : ℕ} (hkd : 0 < kd) (hc : checkBarrier q B kn kd = true) :
    ∀ s : ℝ, ∃ mz : ℝ, F.IsZero mz ∧ |s - mz| ≤ B.hgap ∧
      (kn : ℝ) / kd * (s - mz) ^ 2 ≤ F.Pi s := by
  set Sp := mkSpec q B with hSp
  have hS : SpecOk F B q Sp := specOk q hF hB hden
  set κ : ℝ := (kn : ℝ) / kd with hκ
  have hk : F.k = B.k := hF.k_eq
  have hθ0 : (0 : ℝ) < thR B := thR_pos hB
  set θ := thR B
  set θ' := thR' B
  -- the jet of `Π`
  set Pj : ℕ → ℝ → ℝ := fun i s => (sval F 1 [] (phi false θ θ' i s)).re with hPj
  have hPjet : IsJet Pj := isJet_sval 1 [] false hθ0 θ'
  have hP0 : ∀ s, Pj 0 s = F.Pi s := by
    intro s
    rw [hPj]
    dsimp only
    rw [sval_nil, phi_wave, F.app_A0, Complex.ofReal_re]
  set mu := massOf Sp ⟨RB.ofInt 1, #[]⟩ with hmu
  have hL : ListOk F ⟨RB.ofInt 1, #[]⟩ 1 [] := by
    refine ⟨by simpa using RB.mem_ofInt 1, ?_⟩
    simp
  have hmum : ∀ r < Sp.ntot, (aget mu r).Mem (muS F B q 1 [] r) :=
    fun r hr => mem_massOf hF hS hL hr
  -- the computed jet
  have hexp : ∀ cn rn, cn < 2 ^ 20 → ∀ i < KT,
      (aget (expJet Sp mu false Sp.npt cn rn KT) i).Mem
        (Pj i (cn / 4096) * (rn / 4096 : ℝ) ^ i) := by
    intro cn rn hcn i hi
    have h := mem_expJet hS mu _ hmum false Sp.npt cn rn KT hcn i hi
    refine cast (congrArg _ ?_) h
    have hN : Sp.ntot - Sp.npt = B.k + 1 := by rw [hS.ntot, hS.npt]; omega
    rw [hN, hPj]
    dsimp only
    rw [sval_re F 1 [] (continuous_phi false hθ0 θ' _ _) (sym_phi false θ θ' _ _)]
    have h0 : ∀ j ∈ Finset.range F.k, (∫ t in F.tq j..F.tq (j + 1 : ℕ),
        2 * gden F [] j t * phi false θ θ' i (cn / 4096 : ℝ) t) = 0 := by
      intro j _
      simp [gden]
    rw [Finset.sum_eq_zero h0, Complex.zero_re, add_zero, hk, Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hr : ¬ Sp.npt + l < B.k * B.sub * nQ := by rw [hS.npt]; omega
    have ht : qc0 B q (Sp.npt + l) = F.tq l := by
      unfold qc0
      rw [if_neg hr, hS.npt, Nat.add_sub_cancel_left]
      unfold Family.tq
      rw [hF.P_eq]; push_cast; ring
    unfold muS
    rw [if_neg hr, ht, hS.npt, Nat.add_sub_cancel_left]
  -- unpack the check
  unfold checkBarrier at hc
  dsimp only at hc
  rw [← hSp, ← hmu] at hc
  set r2 : ℕ → ℕ := fun i => B.res.getD i 0 with hr2
  set lo0 : ℕ := r2 0 + r2 (B.k - 1) + 2 * B.P with hlo0
  set hi : ℕ → ℕ := fun j => if j + 1 < B.k then r2 j + r2 (j + 1) + 4 * B.P else lo0 + 4 * B.P
    with hhi
  set lo : ℕ → ℕ := fun j => if j = 0 then lo0 else hi (j - 1) with hlo
  have hk0 := hB.k_pos
  have hgw : ∀ j < B.k, (r2 j : ℝ) / 2 + B.P - B.hgap ≤ (lo j : ℝ) / 4 ∧
      (hi j : ℝ) / 4 ≤ (r2 j : ℝ) / 2 + B.P + B.hgap := by
    intro j hj
    have h := allUpto_spec hc j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : 2 * (r2 j + 2 * B.P) ≤ lo j + 4 * B.hgap := h.1.1.1.1.2
    have h2 : hi j ≤ 2 * (r2 j + 2 * B.P) + 4 * B.hgap := h.1.1.1.2
    have c1 : (2 * ((r2 j : ℝ) + 2 * B.P)) ≤ (lo j : ℝ) + 4 * B.hgap := by exact_mod_cast h1
    have c2 : (hi j : ℝ) ≤ 2 * ((r2 j : ℝ) + 2 * B.P) + 4 * B.hgap := by exact_mod_cast h2
    constructor <;> linarith
  have hwin : ∀ j < B.k, ∀ s : ℝ, (lo j : ℝ) / 4 ≤ s → s ≤ (hi j : ℝ) / 4 →
      κ * (s - ((r2 j : ℝ) / 2 + B.P)) ^ 2 ≤ F.Pi s := by
    intro j hj s h1 h2
    have h := allUpto_spec hc j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change (((((lo j + 1 ≤ 2 * (r2 j + 2 * B.P) ∧ 2 * (r2 j + 2 * B.P) + 1 ≤ hi j) ∧
      2 * (r2 j + 2 * B.P) ≤ lo j + 4 * B.hgap) ∧ hi j ≤ 2 * (r2 j + 2 * B.P) + 4 * B.hgap) ∧
      nodeCheck (barJet Sp mu kn kd (2 * (r2 j + 2 * B.P))) (2048 * (r2 j + 2 * B.P)) 256
        = true) ∧
      checkReg (barJet Sp mu kn kd (2 * (r2 j + 2 * B.P))) 30 (512 * lo j)
        (1024 * (r2 j + 2 * B.P) - 128) = true) ∧
      checkReg (barJet Sp mu kn kd (2 * (r2 j + 2 * B.P))) 30
        (1024 * (r2 j + 2 * B.P) + 128) (512 * hi j) = true at h
    obtain ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, -⟩, -⟩, hnode⟩, hreg1⟩, hreg2⟩ := h
    set m2 := r2 j + 2 * B.P with hm2
    set mz : ℝ := (r2 j : ℝ) / 2 + B.P with hmz
    have hmz2 : mz = (m2 : ℝ) / 2 := by rw [hmz, hm2]; push_cast; ring
    set G : ℕ → ℝ → ℝ := fun i x => Pj i x - κ * (if i = 0 then (x - mz) ^ 2
      else if i = 1 then 2 * (x - mz) else if i = 2 then 1 else 0) with hG
    have hGjet : IsJet G := by
      refine IsJet.sub hPjet (IsJet.const_mul κ ?_)
      intro i x
      rcases i with _ | _ | _ | i
      · have h := ((hasDerivAt_id x).sub_const mz).pow 2
        refine h.congr_deriv ?_
        simp
      · have h := ((hasDerivAt_id x).sub_const mz).const_mul (2 : ℝ)
        refine h.congr_deriv ?_
        norm_num
      · have h := hasDerivAt_const x (1 : ℝ)
        refine h.congr_deriv ?_
        simp
      · have h := hasDerivAt_const x (0 : ℝ)
        refine h.congr_deriv ?_
        simp
    have hjf : JfOk 0 (barJet Sp mu kn kd (2 * m2)) G := by
      refine ⟨hGjet, fun cn rn hcell _ i hi' => ?_, fun cn rn hcell _ y _ => ?_⟩
      · obtain ⟨-, hle, -, hsum⟩ := cellOk_spec hcell
        have hcn : cn < 2 ^ 20 := by
          have : cn ≤ 1048575 := by omega
          exact lt_of_le_of_lt this (by norm_num)
        have hh := hexp cn rn hcn
        have hkap : (RB.ofFrac kn kd).Mem κ := by
          have h := RB.mem_ofFrac (kn : ℤ) hkd
          simpa [hκ] using h
        have hu : (RB.ofFrac ((cn : ℤ) - 1024 * (2 * m2 : ℕ)) 4096).Mem ((cn : ℝ) / 4096 - mz) := by
          have h := RB.mem_ofFrac ((cn : ℤ) - 1024 * (2 * m2 : ℕ)) (q := 4096) (by norm_num)
          refine cast (congrArg _ ?_) h
          rw [hmz2]; push_cast; ring
        have hrho : (RB.ofFrac rn 4096).Mem ((rn : ℝ) / 4096) := by
          have h := RB.mem_ofFrac (rn : ℤ) (q := 4096) (by norm_num)
          simpa using h
        unfold barJet
        dsimp only
        rw [aget_memo _ hi']
        rcases i with _ | _ | _ | i
        · rw [if_pos rfl]
          refine cast (congrArg _ ?_) (RB.mem_sub (hh 0 (by decide))
            (RB.mem_mul hkap (RB.mem_mul hu hu)))
          rw [hG]; dsimp only; rw [if_pos rfl]; ring
        · rw [if_neg (by omega), if_pos rfl]
          refine cast (congrArg _ ?_) (RB.mem_sub (hh 1 (by decide))
            (RB.mem_mul hkap (RB.mem_mulInt 2 (RB.mem_mul hu hrho))))
          rw [hG]; dsimp only
          rw [if_neg (by omega), if_pos rfl]; push_cast; ring
        · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          refine cast (congrArg _ ?_) (RB.mem_sub (hh 2 (by decide))
            (RB.mem_mul hkap (RB.mem_mul hrho hrho)))
          rw [hG]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          refine cast (congrArg _ ?_) (hh (i + 3) hi')
          rw [hG]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, sub_zero]
      · have eG : G KT y = Pj KT y := by
          have h0 : ∀ x, G KT x = Pj KT x - κ * 0 := fun x => rfl
          rw [h0, mul_zero, sub_zero]
        rw [eG]
        have hb := (band_lt_one hF hB).le
        have hsup : ∀ t, |t| ≤ F.band → ‖((rn / 4096 : ℝ) : ℂ) ^ KT * phi false θ θ' KT y t‖ ≤
            (π * 1 * (rn / 4096)) ^ KT / KT.factorial := by
          intro t ht
          have hρ0 : (0 : ℝ) ≤ rn / 4096 := by positivity
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
          unfold phi phiC
          simp only [wk, fk, Bool.false_eq_true, if_false, one_mul]
          rw [norm_mul, norm_cexp_piI, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero,
            mul_one, mul_one]
          have h1 : ‖(π : ℂ) * I * t‖ ≤ π := by
            rw [Family.norm_piI]
            exact mul_le_of_le_one_right Real.pi_pos.le (ht.trans hb)
          have h2 := norm_pow_div_factorial_le _ h1 KT
          refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ0 KT)).trans (le_of_eq ?_)
          rw [mul_pow π]; ring
        have h := F.norm_app_A0_le hsup
        have hpull : F.A0.app (fun t => ((rn / 4096 : ℝ) : ℂ) ^ KT * phi false θ θ' KT y t) =
            ((rn / 4096 : ℝ) : ℂ) ^ KT * F.A0.app (phi false θ θ' KT y) := by
          unfold Family.Atom.app
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ε _ => ?_)
          rw [← MeasureTheory.integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
        rw [hpull, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ rn / 4096)] at h
        have hPle : |Pj KT y| * (rn / 4096 : ℝ) ^ KT ≤
            2 * F.qsum * ((π * 1 * (rn / 4096)) ^ KT / KT.factorial) := by
          rw [hPj]
          dsimp only
          rw [sval_nil, mul_comm]
          exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans h
        have hpow := powFac_bound 1 rn KT
        rw [Nat.cast_one] at hpow
        have hq0 : 0 ≤ F.qsum := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have hmain : |Pj KT y| * (rn / 4096 : ℝ) ^ KT * 2 ^ 128 ≤
            (Sp.m0 : ℝ) * (powFac 1 rn KT : ℝ) := by
          refine (mul_le_mul_of_nonneg_right hPle (by positivity)).trans ?_
          rw [mul_assoc]
          refine mul_le_mul ?_ hpow (by have := Real.pi_pos; positivity) (Nat.cast_nonneg _)
          unfold Spec.m0
          push_cast
          exact mul_le_mul_of_nonneg_left hS.stot zero_le_two
        have e : (Sp.m0 * unit.natAbs * powFac 1 rn KT) >>> (128 : ℕ) = Sp.m0 * powFac 1 rn KT := by
          have h2 : unit.natAbs = 2 ^ 128 := by decide
          rw [Nat.shiftRight_eq_div_pow, h2, mul_right_comm, Nat.mul_div_cancel _ (by positivity)]
        show _ ≤ ((((Sp.m0 * unit.natAbs * powFac 1 rn KT) >>> (128 : ℕ)) + 1 : ℕ) : ℝ)
        rw [e]
        refine hmain.trans ?_
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        exact le_add_of_nonneg_right zero_le_one
    have hjF : j < F.k := hk.symm ▸ hj
    have hzero : F.IsZero mz := by
      refine ⟨⟨j, hjF⟩, 1, ?_⟩
      rw [hF.r_eq ⟨j, hjF⟩, hF.P_eq, hmz, hr2]; push_cast; ring
    have hPi := F.Pi_zero_deriv hzero
    have hP1 : Pj 1 mz = 0 := by
      have h := hPjet 0 mz
      rw [Nat.cast_zero, zero_add, one_mul] at h
      have e : Pj 0 = F.Pi := funext hP0
      rw [e] at h
      exact h.unique hPi.2
    have hG0 : G 0 mz = 0 := by
      rw [hG]; dsimp only
      rw [if_pos rfl, hP0, hPi.1, sub_self]; ring
    have hG1 : G 1 mz = 0 := by
      rw [hG]; dsimp only
      rw [if_neg (by omega), if_pos rfl, hP1, sub_self]; ring
    have ec : ((2048 * m2 : ℕ) : ℝ) / 4096 = mz := by rw [hmz2]; push_cast; ring
    have hGnn : 0 ≤ G 0 s := by
      have hcast1 : ((1024 * m2 - 128 : ℕ) : ℝ) / 2048 = mz - 1 / 16 := by
        rw [Nat.cast_sub (by omega), hmz2]; push_cast; ring
      have hcast2 : ((1024 * m2 + 128 : ℕ) : ℝ) / 2048 = mz + 1 / 16 := by
        rw [hmz2]; push_cast; ring
      have hlo' : ((512 * lo j : ℕ) : ℝ) / 2048 = (lo j : ℝ) / 4 := by push_cast; ring
      have hhi' : ((512 * hi j : ℕ) : ℝ) / 2048 = (hi j : ℝ) / 4 := by push_cast; ring
      by_cases c1 : s ≤ mz - 1 / 16
      · exact (checkReg_sound hjf _ _ _ hreg1 (Nat.zero_le _) s ⟨by rw [hlo']; exact h1, by rw [hcast1]; exact c1⟩).le
      by_cases c2 : s ≤ mz + 1 / 16
      · have h := nodeCheck_sound hjf hnode (Nat.zero_le _) (by rw [ec]; exact hG0) (by rw [ec]; exact hG1) s (by
          rw [ec]
          have e16 : ((256 : ℕ) : ℝ) / 4096 = 1 / 16 := by norm_num
          rw [e16]
          exact ⟨(not_le.mp c1).le, c2⟩)
        exact h.1
      · exact (checkReg_sound hjf _ _ _ hreg2 (Nat.zero_le _) s
          ⟨by rw [hcast2]; exact (not_le.mp c2).le, by rw [hhi']; exact h2⟩).le
    have e : G 0 s = F.Pi s - κ * (s - mz) ^ 2 := by
      rw [hG]; dsimp only; rw [if_pos rfl, hP0]
    rw [e] at hGnn
    linarith
  intro s
  -- reduce to one period
  set L0 : ℝ := (lo0 : ℝ) / 4 with hL0
  set z : ℤ := ⌊(s - L0) / F.P⌋ with hz
  set s' : ℝ := s - z * F.P with hs'
  have hP := F.hP
  have hs1 : L0 ≤ s' := by
    have h := Int.floor_le ((s - L0) / F.P)
    rw [← hz, le_div_iff₀ hP] at h
    rw [hs']; linarith
  have hs2 : s' < L0 + F.P := by
    have h := Int.lt_floor_add_one ((s - L0) / F.P)
    rw [← hz, div_lt_iff₀ hP] at h
    rw [hs']; linarith
  have hPB : F.P = (B.P : ℝ) := hF.P_eq
  have hlast : (hi (B.k - 1) : ℝ) / 4 = L0 + B.P := by
    rw [hhi]
    dsimp only
    rw [if_neg (by omega), hL0]
    push_cast; ring
  have hex : ∃ j, j < B.k ∧ (lo j : ℝ) / 4 ≤ s' ∧ s' ≤ (hi j : ℝ) / 4 := by
    have hQ : ∃ j, s' ≤ (hi j : ℝ) / 4 := ⟨B.k - 1, by rw [hlast, ← hPB]; exact hs2.le⟩
    classical
    set j := Nat.find hQ with hjd
    have hj1 : s' ≤ (hi j : ℝ) / 4 := Nat.find_spec hQ
    have hjk : j < B.k := by
      have : j ≤ B.k - 1 := Nat.find_le (by rw [hlast, ← hPB]; exact hs2.le)
      omega
    refine ⟨j, hjk, ?_, hj1⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, hlo]
      exact hs1
    · have h := Nat.find_min hQ (show j - 1 < j by omega)
      rw [hlo]
      dsimp only
      rw [if_neg (by omega)]
      exact (not_le.mp h).le
  obtain ⟨j, hj, h1, h2⟩ := hex
  have hjF : j < F.k := hk.symm ▸ hj
  set mz : ℝ := (r2 j : ℝ) / 2 + B.P with hmz
  have hrj : F.r ⟨j, hjF⟩ = (r2 j : ℝ) / 2 := hF.r_eq ⟨j, hjF⟩
  refine ⟨mz + z * F.P, ⟨⟨j, hjF⟩, z + 1, ?_⟩, ?_, ?_⟩
  · rw [hrj, hPB, hmz]; push_cast; ring
  · have e : s - (mz + z * F.P) = s' - mz := by rw [hs']; ring
    rw [e, abs_le]
    obtain ⟨g1, g2⟩ := hgw j hj
    constructor <;> rw [hmz] <;> linarith
  · have h := hwin j hj s' h1 h2
    have e : s - (mz + z * F.P) = s' - mz := by rw [hs']; ring
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [hs']
    exact F.Pi_periodic z s

end SQC
