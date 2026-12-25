import SQ.Num.Tail

/-!
# The finite block: soundness of the matrix and of the approximate inverse
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {F : Family} {B : Blk} {q : Quad}

/-! ### Nodes -/

lemma riOf_spec {b : Blk} {m2 : ℕ} (h : m2 % (2 * b.P) ∈ b.res.toList) :
    riOf b m2 < b.k ∧ b.res.getD (riOf b m2) 0 = m2 % (2 * b.P) := by
  have hlt : riOf b m2 < b.res.toList.length :=
    List.findIdx_lt_length_of_exists ⟨_, h, by simp⟩
  have hk : riOf b m2 < b.k := by simpa [Blk.k] using hlt
  refine ⟨hk, ?_⟩
  have h2 := List.findIdx_getElem (p := fun v => v == m2 % (2 * b.P)) (xs := b.res.toList)
    (w := hlt)
  have h3 : b.res.toList[riOf b m2]'hlt = m2 % (2 * b.P) := by
    have := h2
    rw [beq_iff_eq] at this
    exact this
  rw [Array.getElem_toList] at h3
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa [Blk.k] using hk)]
  exact h3

lemma mem_nodeList {b : Blk} {M m2 : ℕ} :
    m2 ∈ nodeList b M ↔ 0 < m2 ∧ m2 ≤ 2 * M ∧ m2 % (2 * b.P) ∈ b.res.toList := by
  unfold nodeList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_range] at hi
    split at h
    · rename_i hc
      have e : i + 1 = m2 := Option.some.inj h
      rw [← e]
      exact ⟨by omega, by omega, by simpa [Array.contains_iff_mem] using hc⟩
    · exact absurd h (by simp)
  · rintro ⟨h0, h1, h2⟩
    refine ⟨m2 - 1, List.mem_range.mpr (by omega), ?_⟩
    have e : m2 - 1 + 1 = m2 := by omega
    rw [e, if_pos (by simpa [Array.contains_iff_mem] using h2)]

lemma nodup_nodeList (b : Blk) (M : ℕ) : (nodeList b M).Nodup := by
  unfold nodeList
  refine List.Nodup.filterMap (fun a a' c h h' => ?_) List.nodup_range
  simp only [Option.mem_def] at h h'
  split at h
  · split at h'
    · have h1 := Option.some.inj h
      have h2 := Option.some.inj h'
      omega
    · exact absurd h' (by simp)
  · exact absurd h (by simp)

/-- the node with `2n = m2` -/
lemma exists_node (hF : FamOk F B) {M m2 : ℕ} (h : m2 ∈ nodeList B M) :
    ∃ n : F.Node, Family.nval n = (m2 : ℝ) / 2 ∧ (Family.nres n).val = riOf B m2 := by
  obtain ⟨h0, _, hmem⟩ := mem_nodeList.mp h
  obtain ⟨hk, hr⟩ := riOf_spec hmem
  have hkF : riOf B m2 < F.k := hF.k_eq.symm ▸ hk
  have hval : F.r ⟨riOf B m2, hkF⟩ + ((m2 / (2 * B.P) : ℕ) : ℝ) * F.P = (m2 : ℝ) / 2 := by
    rw [hF.r_eq ⟨riOf B m2, hkF⟩, hF.P_eq]
    dsimp only
    rw [hr]
    have h1 := Nat.mod_add_div m2 (2 * B.P)
    have h2 : ((m2 % (2 * B.P) : ℕ) : ℝ) + 2 * B.P * ((m2 / (2 * B.P) : ℕ) : ℝ) = m2 := by
      exact_mod_cast h1
    linarith
  have hpos : (0 : ℝ) < (m2 : ℝ) / 2 := by
    have : (0 : ℝ) < m2 := by exact_mod_cast h0
    positivity
  refine ⟨⟨(⟨riOf B m2, hkF⟩, m2 / (2 * B.P)), hval ▸ hpos⟩, ?_, rfl⟩
  unfold Family.nval
  push_cast at hval ⊢
  exact hval

/-- every node `≤ M` is in the list -/
lemma node_mem (hF : FamOk F B) (hB : BlkOk B) (M : ℕ) (n : F.Node)
    (h : Family.nval n ≤ M) : ∃ m2 ∈ nodeList B M, Family.nval n = (m2 : ℝ) / 2 := by
  set j := n.1.1 with hj
  have hjk : j.val < B.k := hF.k_eq ▸ j.2
  set m2 := B.res.getD j.val 0 + 2 * B.P * n.1.2 with hm2
  have hval : Family.nval n = (m2 : ℝ) / 2 := by
    show F.r j + ((n.1.2 : ℤ) : ℝ) * F.P = (m2 : ℝ) / 2
    have hr := hF.r_eq j
    have hP := hF.P_eq
    have e : (m2 : ℝ) = (B.res.getD j.val 0 : ℝ) + 2 * B.P * n.1.2 := by
      rw [hm2]; push_cast; ring
    rw [e, hr, Int.cast_natCast]
    linear_combination (n.1.2 : ℝ) * hP
  have hpos := Family.nval_pos n
  rw [hval] at hpos h
  have h0 : 0 < m2 := by
    have : (0 : ℝ) < m2 := by linarith
    exact_mod_cast this
  have h1 : m2 ≤ 2 * M := by
    have : (m2 : ℝ) ≤ 2 * M := by linarith
    exact_mod_cast this
  refine ⟨m2, mem_nodeList.mpr ⟨h0, h1, ?_⟩, hval⟩
  have hres := hB.res_lt j.val hjk
  have e : m2 % (2 * B.P) = B.res.getD j.val 0 := by
    rw [hm2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hres]
  rw [e]
  have hlt : j.val < B.res.size := hjk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp

/-! ### `Π` jets at the residues: `ω` and `γ` -/

lemma jet_unique {F G : ℕ → ℝ → ℝ} (hF : IsJet F) (hG : IsJet G) (h : F 0 = G 0) :
    ∀ k, F k = G k := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    funext x
    have h1 := hF k x
    rw [ih] at h1
    have h2 := h1.unique (hG k x)
    exact mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) h2

lemma Pi_jet_om (F : Family) (j : Fin F.k) {θ θ' : ℝ} (hθ : 0 < θ) :
    (sval F 1 [] (phi false θ θ' 2 (F.r j))).re = F.om j ∧
    (sval F 1 [] (phi false θ θ' 3 (F.r j))).re = F.gam j * F.om j := by
  set r := F.r j with hr
  set Pj : ℕ → ℝ → ℝ := fun i s => (sval F 1 [] (phi false θ θ' i s)).re with hPj
  have hPjet : IsJet Pj := isJet_sval 1 [] false hθ θ'
  set E : ℕ → ℝ → ℝ := fun i s => ((F.A2 r).app (phi false θ θ' i s)).re with hE
  have hEjet : IsJet E := by
    intro i s
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_atom (F.A2 r) false hθ θ' i s)
    refine h.congr_deriv ?_
    rw [Complex.reCLM_apply, show ((i : ℂ) + 1) = (((i : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  set G : ℕ → ℝ → ℝ := fun i s => (s - r) ^ 2 * E i s +
    (if 1 ≤ i then 2 * (s - r) * E (i - 1) s else 0) + (if 2 ≤ i then E (i - 2) s else 0) with hG
  have hGjet : IsJet G := by
    intro i s
    have h2 : HasDerivAt (fun s : ℝ => (s - r) ^ 2) (2 * (s - r)) s := by
      refine (((hasDerivAt_id s).sub_const r).pow 2).congr_deriv ?_
      simp
    have h1 : HasDerivAt (fun s : ℝ => 2 * (s - r)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const r).const_mul (2 : ℝ)
    rcases i with _ | _ | i
    · have h := h2.mul (hEjet 0 s)
      have e : G 0 = fun s => (s - r) ^ 2 * E 0 s := by
        funext s; simp [hG]
      rw [e]
      refine h.congr_deriv ?_
      simp [hG]; ring
    · have h := (h2.mul (hEjet 1 s)).add (h1.mul (hEjet 0 s))
      have e : G 1 = fun s => (s - r) ^ 2 * E 1 s + 2 * (s - r) * E 0 s := by
        funext s; simp [hG]
      rw [e]
      refine h.congr_deriv ?_
      simp [hG]; ring
    · have h := ((h2.mul (hEjet (i + 2) s)).add (h1.mul (hEjet (i + 1) s))).add (hEjet i s)
      have e : G (i + 2) = fun s => (s - r) ^ 2 * E (i + 2) s + 2 * (s - r) * E (i + 1) s + E i s := by
        funext s; simp [hG]
      rw [e]
      refine h.congr_deriv ?_
      have e3 : G (i + 2 + 1) s =
          (s - r) ^ 2 * E (i + 3) s + 2 * (s - r) * E (i + 2) s + E (i + 1) s := by
        simp [hG]
      rw [e3]
      push_cast
      ring
  have h0 : Pj 0 = G 0 := by
    funext s
    have e1 : Pj 0 s = F.Pi s := by
      rw [hPj]; dsimp only
      rw [sval_nil, phi_wave, F.app_A0, Complex.ofReal_re]
    have e2 : G 0 s = (s - r) ^ 2 * E 0 s := by simp [hG]
    have h := F.app_A2_identity (F.isZero_r j) s
    have h' := congrArg Complex.re h
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re] at h'
    rw [e1, e2, hE]
    dsimp only
    rw [phi_wave]
    exact h'.symm
  have hu := jet_unique hPjet hGjet h0
  have eE0 : E 0 r = F.om j := by
    rw [hE]; dsimp only; rw [phi_wave, F.app_A2_r_re, Complex.ofReal_re]
    rfl
  have eE1 : E 1 r = F.gam j * F.om j := by
    rw [hE]; dsimp only; rw [phi_dwave, F.app_A2_r_dwave, Complex.ofReal_re]
    unfold Family.gam
    rw [div_mul_cancel₀ _ (F.om_pos j).ne']
  constructor
  · have h := congrFun (hu 2) r
    rw [hPj] at h
    dsimp only at h
    rw [h, ← eE0]
    simp [hG]
  · have h := congrFun (hu 3) r
    rw [hPj] at h
    dsimp only at h
    rw [h, ← eE1]
    simp [hG]

/-- soundness of `omegaData` -/
lemma mem_omegaData (hF : FamOk F B) (hB : BlkOk B) (hQ : QuadOk q)
    (hden : ∀ r < (mkSpec q B).ntot, (den2 B (aget (mkSpec q B).t r)).pos = true)
    (j : Fin F.k)
    (hpos : ((omegaData (mkSpec q B)).getD j.val (RB.zero, RB.zero, 0, false)).2.2.2 = true) :
    let x := (omegaData (mkSpec q B)).getD j.val (RB.zero, RB.zero, 0, false)
    x.1.Mem (F.om j)⁻¹ ∧ x.2.1.Mem (F.gam j) ∧ (1 + |F.gam j|) / F.om j ≤ x.2.2.1 := by
  intro x
  set Sp := mkSpec q B with hSp
  have hS : SpecOk F B q Sp := specOk q hF hB hden
  have hjk : j.val < B.k := hF.k_eq ▸ j.2
  have hblk : Sp.blk.k = B.k := by rw [hS.blk]
  set mu := massOf Sp ⟨RB.ofInt 1, #[]⟩ with hmu
  have hL : ListOk F ⟨RB.ofInt 1, #[]⟩ 1 [] := by
    refine ⟨by simpa using RB.mem_ofInt 1, by simp⟩
  have hmum : ∀ r < Sp.ntot, (aget mu r).Mem (muS F B q 1 [] r) :=
    fun r hr => mem_massOf hF hS hL hr
  set v := B.res.getD j.val 0 with hv
  have hsv : Sp.blk.res.getD j.val 0 = v := by rw [hS.blk]
  set h := expJet Sp mu false Sp.npt (2048 * v) 4096 4 with hh
  have hxe : x = (RB.inv (aget h 2), aget h 3 * RB.inv (aget h 2),
      (unit.natAbs + (aget h 3 * RB.inv (aget h 2)).absHi) / (aget h 2).lo.toNat + 1,
      (aget h 2).pos) := by
    show (omegaData Sp).getD j.val _ = _
    unfold omegaData
    dsimp only
    rw [← hmu]
    have : j.val < Sp.blk.k := by rw [hblk]; exact hjk
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    rw [dif_pos this]
    simp only [Option.getD_some, hsv, ← hh]
  have hpos' : (aget h 2).pos = true := by
    have : x.2.2.2 = true := hpos
    rwa [hxe] at this
  have hθ0 := thR_pos hB
  have hvlt : v < 2 * B.P := hB.res_lt j.val hjk
  have hcn : 2048 * v < 2 ^ 20 := by
    have := hB.P_le
    omega
  have hjet : ∀ i < 4, (aget h i).Mem
      ((sval F 1 [] (phi false (thR B) (thR' B) i (F.r j))).re) := by
    intro i hi
    have hm := mem_expJet hS mu _ hmum false Sp.npt (2048 * v) 4096 4 hcn i hi
    refine cast (congrArg _ ?_) hm
    have hrj : (((2048 * v : ℕ)) : ℝ) / 4096 = F.r j := by
      rw [hF.r_eq j, ← hv]; push_cast; ring
    have hρ : (((4096 : ℕ)) : ℝ) / 4096 = 1 := by norm_num
    have hN : Sp.ntot - Sp.npt = B.k + 1 := by rw [hS.ntot, hS.npt]; omega
    rw [hrj, hρ, hN, sval_re F 1 [] (continuous_phi false hθ0 _ _ _) (sym_phi false _ _ _ _)]
    have h0 : ∀ k ∈ Finset.range F.k, (∫ t in F.tq k..F.tq (k + 1 : ℕ),
        2 * gden F [] k t * phi false (thR B) (thR' B) i (F.r j) t) = 0 := by
      intro k _; simp [gden]
    rw [Finset.sum_eq_zero h0, Complex.zero_re, add_zero, hF.k_eq, Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hr : ¬ Sp.npt + l < B.k * B.sub * nQ := by rw [hS.npt]; omega
    have ht : qc0 B q (Sp.npt + l) = F.tq l := by
      unfold qc0
      rw [if_neg hr, hS.npt, Nat.add_sub_cancel_left]
      unfold Family.tq
      rw [hF.P_eq]; push_cast; ring
    unfold muS
    rw [if_neg hr, ht, hS.npt, Nat.add_sub_cancel_left, one_pow, mul_one]
  obtain ⟨e2, e3⟩ := Pi_jet_om F j (θ' := thR' B) hθ0
  have h2 := hjet 2 (by norm_num)
  have h3 := hjet 3 (by norm_num)
  rw [e2] at h2
  rw [e3] at h3
  have hiv := RB.mem_inv h2 hpos'
  have hga : (aget h 3 * RB.inv (aget h 2)).Mem (F.gam j) := by
    have := RB.mem_mul h3 hiv
    rwa [mul_assoc, mul_inv_cancel₀ (F.om_pos j).ne', mul_one] at this
  rw [hxe]
  refine ⟨hiv, hga, ?_⟩
  dsimp only
  set ga := aget h 3 * RB.inv (aget h 2) with hgad
  have hlo0 : 0 < (aget h 2).lo := by
    unfold RB.pos at hpos'
    rw [decide_eq_true_eq] at hpos'
    unfold RB.lo
    omega
  have hlo := lo_le' h2
  have hom := F.om_pos j
  set L : ℕ := (aget h 2).lo.toNat with hLd
  have hL0 : 0 < L := by rw [hLd]; omega
  have hLc : ((L : ℕ) : ℝ) = (((aget h 2).lo : ℤ) : ℝ) := by
    have : (L : ℤ) = (aget h 2).lo := Int.toNat_of_nonneg hlo0.le
    exact_mod_cast this
  have hga' := abs_le_absHi_nat hga
  have hu : (unit.natAbs : ℝ) = 2 ^ 128 := by
    have : unit.natAbs = 2 ^ 128 := by decide
    rw [this, Nat.cast_pow, Nat.cast_ofNat]
  have h4 := le_div_succ (unit.natAbs + ga.absHi) L hL0
  have h5 : (1 + |F.gam j|) / F.om j ≤ ((unit.natAbs + ga.absHi : ℕ) : ℝ) / (L : ℝ) := by
    rw [div_le_div_iff₀ hom (by exact_mod_cast hL0), Nat.cast_add, hu, hLc]
    have k1 : (1 + |F.gam j|) * 2 ^ 128 ≤ 2 ^ 128 + (ga.absHi : ℝ) := by
      rw [add_mul, one_mul]; exact add_le_add le_rfl hga'
    have k2 : (((aget h 2).lo : ℤ) : ℝ) ≤ F.om j * 2 ^ 128 := hlo
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 1 + |F.gam j|)
    have k4 := mul_le_mul_of_nonneg_right k1 hom.le
    nlinarith [k3, k4]
  refine h5.trans (h4.trans (le_of_eq ?_))
  push_cast; ring

/-! ### Dot products -/

/-- an enclosure at scale `2^-40` -/
def Mem40 (a : RB) (x : ℝ) : Prop := |x * 2 ^ 40 - (a.mid : ℝ)| ≤ (a.rad : ℝ)

lemma mem40_shift {v : RB} {x : ℝ} (h : v.Mem x) :
    Mem40 ⟨v.mid >>> (88 : ℕ), (v.rad >>> (88 : ℕ)) + 2⟩ x := by
  unfold Mem40
  unfold RB.Mem at h
  dsimp only
  have h1 := ediv_bounds v.mid (2 ^ 88) (by positivity)
  have e : ((2 ^ 88 : ℤ) : ℝ) = 2 ^ 88 := by rw [Int.cast_pow, Int.cast_ofNat]
  rw [e] at h1
  have es : v.mid >>> (88 : ℕ) = v.mid / 2 ^ 88 := by
    rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [es]
  have h2 : |x * 2 ^ 40 - (v.mid : ℝ) / 2 ^ 88| ≤ (v.rad : ℝ) / 2 ^ 88 := by
    have e2 : x * 2 ^ 40 - (v.mid : ℝ) / 2 ^ 88 = (x * 2 ^ 128 - v.mid) / 2 ^ 88 := by
      rw [show (2 : ℝ) ^ 128 = 2 ^ 40 * 2 ^ 88 by rw [← pow_add]]
      field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 88)]
    exact div_le_div_of_nonneg_right h (by positivity)
  have h3 := natDiv_bound v.rad (2 ^ 88) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h3
  rw [Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_ofNat]
  have h4 := abs_add_le (x * 2 ^ 40 - (v.mid : ℝ) / 2 ^ 88)
    ((v.mid : ℝ) / 2 ^ 88 - ((v.mid / 2 ^ 88 : ℤ) : ℝ))
  rw [sub_add_sub_cancel, abs_of_nonneg h1.1] at h4
  linarith [h1.2]

lemma mem_rowStat (f : Array CB) :
    (rowStat f).1 = ∑ p ∈ Finset.range f.size, (aget f p).nrm ∧
    ∀ p < f.size, (aget f p).rad ≤ (rowStat f).2 := by
  refine ⟨by unfold rowStat; rw [sumNat_eq], fun p hp => ?_⟩
  exact le_maxNat (fun p => (aget f p).rad) hp

lemma mem_dot (a b : Array CB) (N : ℕ) (ha : a.size = N) (hb : b.size = N) (α β : ℕ → ℂ)
    (hα : ∀ p < N, (aget a p).Mem (α p)) (hβ : ∀ p < N, (aget b p).Mem (β p)) :
    (dotBall a b (rowStat a) (rowStat b) N).Mem (∑ p ∈ Finset.range N, (α p * β p).re) := by
  obtain ⟨sa, ma⟩ := mem_rowStat a
  obtain ⟨sb, mb⟩ := mem_rowStat b
  rw [ha] at sa ma
  rw [hb] at sb mb
  set Ra := (rowStat a).2 with hRa
  set Rb := (rowStat b).2 with hRb
  unfold dotBall RB.Mem
  dsimp only
  set X := dotRe a b N with hX
  set E : ℕ := (rowStat a).1 * Rb + (rowStat b).1 * Ra + N * Ra * Rb with hE
  set A : ℕ → ℂ := fun p => ((aget a p).re : ℂ) + (aget a p).im * I with hA
  set C : ℕ → ℂ := fun p => ((aget b p).re : ℂ) + (aget b p).im * I with hC
  have hXr : (X : ℝ) = ∑ p ∈ Finset.range N, (A p * C p).re := by
    rw [hX]
    unfold dotRe
    rw [sumInt_eq, Int.cast_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hA, hC]
    simp [Complex.mul_re]
  have herr : ∀ p ∈ Finset.range N, |(α p * β p).re * 2 ^ 128 - (A p * C p).re / 2 ^ 128| ≤
      (((aget a p).nrm : ℝ) * Rb + ((aget b p).nrm : ℝ) * Ra + (Ra : ℝ) * Rb) / 2 ^ 128 := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    set da := α p * 2 ^ 128 - A p with hda
    set db := β p * 2 ^ 128 - C p with hdb
    have h1 : ‖da‖ ≤ Ra := (hα p hp').trans (by exact_mod_cast ma p hp')
    have h2 : ‖db‖ ≤ Rb := (hβ p hp').trans (by exact_mod_cast mb p hp')
    have h3 : ‖A p‖ ≤ ((aget a p).nrm : ℝ) := CB.norm_mid_le _
    have h4 : ‖C p‖ ≤ ((aget b p).nrm : ℝ) := CB.norm_mid_le _
    have e : α p * β p * 2 ^ 128 - A p * C p / 2 ^ 128 =
        (A p * db + da * C p + da * db) / 2 ^ 128 := by
      have e1 : α p = (A p + da) / 2 ^ 128 := by rw [hda]; ring
      have e2 : β p = (C p + db) / 2 ^ 128 := by rw [hdb]; ring
      rw [e1, e2]; ring
    have h5 : (α p * β p).re * 2 ^ 128 - (A p * C p).re / 2 ^ 128 =
        (α p * β p * 2 ^ 128 - A p * C p / 2 ^ 128).re := by
      have c : ((2 : ℂ) ^ 128) = (((2 : ℝ) ^ 128 : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.sub_re, c, Complex.re_mul_ofReal, Complex.div_ofReal_re]
    rw [h5, e]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_two]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]; exact mul_le_mul h3 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul, mul_comm]; exact mul_le_mul h4 h1 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have hsum : |(∑ p ∈ Finset.range N, (α p * β p).re) * 2 ^ 128 - (X : ℝ) / 2 ^ 128| ≤
      (E : ℝ) / 2 ^ 128 := by
    rw [hXr, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum herr).trans (le_of_eq ?_))
    rw [← Finset.sum_div]
    congr 1
    rw [hE, sa, sb, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
    push_cast; ring
  have h1 := abs_shr_sub128 X
  have h2 : (E : ℝ) / 2 ^ 128 ≤ ((E >>> (128 : ℕ) : ℕ) : ℝ) + 1 := natShift_bound E
  rw [Nat.cast_add, Nat.cast_ofNat]
  have h3 := abs_add_le ((∑ p ∈ Finset.range N, (α p * β p).re) * 2 ^ 128 - (X : ℝ) / 2 ^ 128)
    ((X : ℝ) / 2 ^ 128 - (shr X : ℝ))
  rw [sub_add_sub_cancel] at h3
  refine h3.trans ((add_le_add hsum h1).trans ?_)
  have h4 := add_le_add h2 (le_refl (1 : ℝ))
  refine h4.trans (le_of_eq ?_)
  ring
where
  abs_shr_sub128 (x : ℤ) : |(x : ℝ) / 2 ^ 128 - (shr x : ℝ)| ≤ 1 := abs_shr_sub x

/-! ### The approximate inverse -/

/-- if `‖I - R M‖₁ ≤ 1/2` and `‖R‖₁ ≤ L` then `‖w‖₁ ≤ 2 L ‖M w‖₁` -/
lemma inv_bound {N : ℕ} (R M : Fin N → Fin N → ℝ) {L : ℝ} (hL : ∀ k, ∑ i, |R i k| ≤ L)
    (h : ∀ j, ∑ i, |(if i = j then (1 : ℝ) else 0) - ∑ k, R i k * M k j| ≤ 1 / 2)
    (w : Fin N → ℝ) : ∑ i, |w i| ≤ 2 * L * ∑ k, |∑ j, M k j * w j| := by
  set y : Fin N → ℝ := fun k => ∑ j, M k j * w j with hy
  have e : ∀ i, w i = (∑ k, R i k * y k) +
      ∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, R i k * M k j) * w j := by
    intro i
    have h1 : ∑ k, R i k * y k = ∑ j, (∑ k, R i k * M k j) * w j := by
      simp only [hy, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    have h2 : ∑ j, (if i = j then (1 : ℝ) else 0) * w j = w i := by
      simp
    rw [h1]
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, h2]
    ring
  have h1 : ∑ i, |w i| ≤ (∑ i, |∑ k, R i k * y k|) +
      ∑ i, |∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, R i k * M k j) * w j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    conv_lhs => rw [e i]
    exact abs_add_le _ _
  have h2 : ∑ i, |∑ k, R i k * y k| ≤ L * ∑ k, |y k| := by
    refine le_trans (Finset.sum_le_sum (g := fun i => ∑ k, |R i k| * |y k|)
      (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl (fun k _ => abs_mul _ _))))) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hL k) (abs_nonneg _)
  have h3 : ∑ i, |∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, R i k * M k j) * w j| ≤
      1 / 2 * ∑ j, |w j| := by
    refine le_trans (Finset.sum_le_sum
      (g := fun i => ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ k, R i k * M k j| * |w j|)
      (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl (fun j _ => abs_mul _ _))))) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
  have : ∑ k, |∑ j, M k j * w j| = ∑ k, |y k| := rfl
  rw [this]
  linarith

lemma checkInv_sound {N lamB : ℕ} {R : Array (Array ℤ)} {Mt : Array (Array RB)}
    (hc : checkInv N lamB R Mt = true) (M : Fin N → Fin N → ℝ)
    (hM : ∀ i j : Fin N, Mem40 ((Mt.getD i.val #[]).getD j.val RB.zero) (M i j))
    (w : Fin N → ℝ) : ∑ i, |w i| ≤ 2 * (lamB : ℝ) * ∑ k, |∑ j, M k j * w j| := by
  unfold checkInv at hc
  dsimp only at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  set Ri : ℕ → ℕ → ℤ := fun i k => (R.getD i #[]).getD k 0 with hRi
  set Rm : Fin N → Fin N → ℝ := fun i k => (Ri i.val k.val : ℝ) / 2 ^ 30 with hRm
  set colAbs := memo N (fun k => sumNat (fun i => (Ri i k).natAbs) N) with hca
  have hcol : ∀ k < N, ((aget colAbs k : ℕ) : ℝ) = ∑ i : Fin N, |(Ri i.val k : ℝ)| := by
    intro k hk
    rw [hca, aget_memo _ hk, sumNat_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => (((Ri i k).natAbs : ℕ) : ℝ))]
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_natAbs, Int.cast_abs])
  have hL : ∀ k : Fin N, ∑ i, |Rm i k| ≤ (lamB : ℝ) := by
    intro k
    have h := allUpto_spec h1 k.val k.2
    rw [decide_eq_true_eq] at h
    have h' : ((aget colAbs k.val : ℕ) : ℝ) ≤ (lamB : ℝ) * 1073741824 := by exact_mod_cast h
    rw [hcol k.val k.2] at h'
    have e : ∑ i, |Rm i k| = (∑ i : Fin N, |(Ri i.val k.val : ℝ)|) / 2 ^ 30 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hRm]; dsimp only
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
    rw [e, div_le_iff₀ (by positivity)]
    refine h'.trans (le_of_eq ?_)
    norm_num
  refine inv_bound Rm M hL (fun j => ?_) w
  have h := allUpto_spec h2 j.val j.2
  rw [decide_eq_true_eq] at h
  set mid := memo N (fun k => ((Mt.getD k #[]).getD j.val RB.zero).mid) with hmid
  set rad := sumNat (fun k => aget colAbs k * ((Mt.getD k #[]).getD j.val RB.zero).rad) N with hrad
  set dev := sumNat (fun i =>
    ((if i = j.val then (1180591620717411303424 : ℤ) else 0) -
      Nat.fold N (fun k _ acc => acc + (R.getD i #[]).getD k 0 * aget mid k) 0).natAbs) N with hdev
  have h' : ((dev : ℝ) + rad) ≤ 590295810358705651712 := by exact_mod_cast h
  have hfold : ∀ (i : ℕ) (n : ℕ), n ≤ N →
      Nat.fold n (fun k _ acc => acc + (R.getD i #[]).getD k 0 * aget mid k) 0 =
        ∑ k ∈ Finset.range n, Ri i k * aget mid k := by
    intro i n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [Nat.fold_succ, Finset.sum_range_succ, ih (by omega)]
  have hdevR : (dev : ℝ) = ∑ i : Fin N, |(if i = j then (2 : ℝ) ^ 70 else 0) -
      ∑ k : Fin N, (Ri i.val k.val : ℝ) * ((aget mid k.val : ℤ) : ℝ)| := by
    rw [hdev, sumNat_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
      ((((if i = j.val then (1180591620717411303424 : ℤ) else 0) -
        Nat.fold N (fun k _ acc => acc + (R.getD i #[]).getD k 0 * aget mid k) 0).natAbs : ℕ) : ℝ))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_natAbs, Int.cast_abs, hfold i.val N le_rfl, Int.cast_sub, Int.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun k => (((Ri i.val k * aget mid k : ℤ)) : ℝ))]
    congr 2
    · by_cases e : i = j
      · rw [if_pos (congrArg Fin.val e), if_pos e]; norm_num
      · rw [if_neg (fun h => e (Fin.ext h)), if_neg e, Int.cast_zero]
    · exact Finset.sum_congr rfl (fun k _ => by rw [Int.cast_mul])
  have hradR : (rad : ℝ) = ∑ k : Fin N, (∑ i : Fin N, |(Ri i.val k.val : ℝ)|) *
      (((Mt.getD k.val #[]).getD j.val RB.zero).rad : ℝ) := by
    rw [hrad, sumNat_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k =>
      (((aget colAbs k * ((Mt.getD k #[]).getD j.val RB.zero).rad : ℕ)) : ℝ))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.cast_mul, hcol k.val k.2]
  have hentry : ∀ i : Fin N, |(if i = j then (1 : ℝ) else 0) - ∑ k, Rm i k * M k j| * 2 ^ 70 ≤
      |(if i = j then (2 : ℝ) ^ 70 else 0) -
        ∑ k : Fin N, (Ri i.val k.val : ℝ) * ((aget mid k.val : ℤ) : ℝ)| +
      ∑ k : Fin N, |(Ri i.val k.val : ℝ)| *
        (((Mt.getD k.val #[]).getD j.val RB.zero).rad : ℝ) := by
    intro i
    set d : Fin N → ℝ := fun k => M k j * 2 ^ 40 - ((aget mid k.val : ℤ) : ℝ) with hd
    have hdk : ∀ k, |d k| ≤ (((Mt.getD k.val #[]).getD j.val RB.zero).rad : ℝ) := by
      intro k
      have e : aget mid k.val = ((Mt.getD k.val #[]).getD j.val RB.zero).mid := by
        rw [hmid, aget_memo _ k.2]
      rw [hd]; dsimp only; rw [e]
      exact hM k j
    have e : ((if i = j then (1 : ℝ) else 0) - ∑ k, Rm i k * M k j) * 2 ^ 70 =
        ((if i = j then (2 : ℝ) ^ 70 else 0) -
          ∑ k : Fin N, (Ri i.val k.val : ℝ) * ((aget mid k.val : ℤ) : ℝ)) -
        ∑ k : Fin N, (Ri i.val k.val : ℝ) * d k := by
      have e1 : (∑ k, Rm i k * M k j) * 2 ^ 70 = ∑ k : Fin N, (Ri i.val k.val : ℝ) *
          ((aget mid k.val : ℤ) : ℝ) + ∑ k : Fin N, (Ri i.val k.val : ℝ) * d k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hRm, hd]; dsimp only
        rw [show (2 : ℝ) ^ 70 = 2 ^ 30 * 2 ^ 40 by rw [← pow_add]]
        field_simp
        ring
      rw [sub_mul, e1]
      split <;> ring
    have : |(if i = j then (1 : ℝ) else 0) - ∑ k, Rm i k * M k j| * 2 ^ 70 =
        |((if i = j then (1 : ℝ) else 0) - ∑ k, Rm i k * M k j) * 2 ^ 70| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 70)]
    rw [this, e]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun k _ => ?_))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdk k) (abs_nonneg _)
  have htot : (∑ i, |(if i = j then (1 : ℝ) else 0) - ∑ k, Rm i k * M k j|) * 2 ^ 70 ≤
      (dev : ℝ) + rad := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun i _ => hentry i)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← hdevR, Finset.sum_comm, hradR]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])
  have h70 : (590295810358705651712 : ℝ) = 1 / 2 * 2 ^ 70 := by norm_num
  have := htot.trans (h'.trans h70.le)
  exact le_of_mul_le_mul_right this (by positivity)

end SQC
