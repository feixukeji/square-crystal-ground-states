import SQ.Num.Env

/-!
# Soundness of the spectral masses and of the jets

A semantic list is `C` together with triples `(2m, c, d)`; its value on a test function is
`C · Π[Φ] + ∑ (c · Π/(s-m)²[Φ] + d · Π/(s-m)[Φ])`.
-/

open MeasureTheory Set Complex intervalIntegral Metric
open scoped Real ComplexConjugate

namespace SQC

open SQ SQ.Family

variable {F : Family} {B : Blk} {q : Quad} {S : Spec}

/-! ### Semantic lists -/

abbrev SEnt := ℤ × ℝ × ℝ

structure EntOk (F : Family) (e : Ent) (s : SEnt) : Prop where
  m2 : e.m2 = s.1
  ri : ∃ h : e.ri < F.k, ∃ z : ℤ, (s.1 : ℝ) / 2 = F.r ⟨e.ri, h⟩ + z * F.P
  c : e.c.Mem s.2.1
  d : e.d.Mem s.2.2
  small : s.1.natAbs < 1024

structure ListOk (F : Family) (L : CList) (C : ℝ) (sl : List SEnt) : Prop where
  C : L.C.Mem C
  ent : List.Forall₂ (EntOk F) L.ent.toList sl

noncomputable def sval (F : Family) (C : ℝ) (sl : List SEnt) (Φ : ℝ → ℂ) : ℂ :=
  (C : ℂ) * F.A0.app Φ + (sl.map (fun s => (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
    + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum

/-- the density of a list on the piece `j` -/
noncomputable def gden (F : Family) (sl : List SEnt) (j : ℕ) (t : ℂ) : ℂ :=
  (sl.map (fun s => (s.2.1 : ℂ) * F.g2 j ((s.1 : ℝ) / 2) t
    + (s.2.2 : ℂ) * F.g1 j ((s.1 : ℝ) / 2) t)).sum

lemma continuous_gden (F : Family) (sl : List SEnt) (j : ℕ) : Continuous (gden F sl j) := by
  induction sl with
  | nil =>
    have : gden F [] j = fun _ => 0 := by funext t; simp [gden]
    rw [this]; exact continuous_const
  | cons a l ih =>
    have : gden F (a :: l) j = fun t => ((a.2.1 : ℂ) * F.g2 j ((a.1 : ℝ) / 2) t
        + (a.2.2 : ℂ) * F.g1 j ((a.1 : ℝ) / 2) t) + gden F l j t := by
      funext t; simp [gden]
    rw [this]
    exact ((continuous_const.mul (F.continuous_g2 _ _)).add
      (continuous_const.mul (F.continuous_g1 _ _))).add ih

noncomputable def atomMu (F : Family) (C : ℝ) (l : ℕ) : ℂ :=
  ((if l = 0 then C else 2 * C : ℝ) : ℂ) * F.qc l

/-- the real part of `sval` as a sum over the atoms plus integrals over the pieces -/
lemma sval_re (F : Family) (C : ℝ) (sl : List SEnt) {Φ : ℝ → ℂ} (hΦ : Continuous Φ)
    (hs : Sym Φ) :
    (sval F C sl Φ).re = (∑ l ∈ Finset.range (F.k + 1), atomMu F C l * Φ (F.tq l)).re +
      (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), 2 * gden F sl j t * Φ t).re := by
  have h0 : ((C : ℂ) * F.A0.app Φ).re =
      (∑ l ∈ Finset.range (F.k + 1), atomMu F C l * Φ (F.tq l)).re := by
    have esum : ∑ l ∈ Finset.range (F.k + 1), atomMu F C l * Φ (F.tq l) =
        atomMu F C 0 * Φ (F.tq (0 : ℕ)) +
          ∑ l ∈ Finset.Ico 1 (F.k + 1), atomMu F C l * Φ (F.tq l) := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [F.app_A0_grouped hs, esum, mul_add, Finset.mul_sum, Complex.add_re, Complex.add_re,
      Complex.re_sum, Complex.re_sum]
    congr 1
    · unfold atomMu
      rw [if_pos rfl, Nat.cast_zero, F.tq_zero, mul_assoc]
    · refine Finset.sum_congr rfl (fun l hl => ?_)
      have hl0 : l ≠ 0 := by have := (Finset.mem_Ico.mp hl).1; omega
      unfold atomMu
      rw [if_neg hl0, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re, mul_assoc,
        Complex.re_ofReal_mul]
      ring
  have h1 : ∀ l : List SEnt, ((l.map (fun s => (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
      + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum).re =
      (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), 2 * gden F l j t * Φ t).re := by
    intro l
    induction l with
    | nil => simp [gden]
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, Complex.add_re, ih]
      have hi : ∀ (g : ℂ → ℂ), Continuous g → ∀ j : ℕ, IntervalIntegrable
          (fun t : ℝ => g t * Φ t) volume (F.tq j) (F.tq (j + 1 : ℕ)) := fun g hg j =>
        ((hg.comp Complex.continuous_ofReal).mul hΦ).intervalIntegrable _ _
      have e : (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ),
            2 * gden F (a :: l) j t * Φ t) =
          (2 * (a.2.1 : ℂ)) * (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ),
              F.g2 j ((a.1 : ℝ) / 2) t * Φ t) +
          (2 * (a.2.2 : ℂ)) * (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ),
              F.g1 j ((a.1 : ℝ) / 2) t * Φ t) +
          ∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), 2 * gden F l j t * Φ t := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have i1 := (hi _ (F.continuous_g2 j ((a.1 : ℝ) / 2)) j).const_mul (2 * (a.2.1 : ℂ))
        have i2 := (hi _ (F.continuous_g1 j ((a.1 : ℝ) / 2)) j).const_mul (2 * (a.2.2 : ℂ))
        have i3 : IntervalIntegrable (fun t : ℝ => 2 * gden F l j t * Φ t) volume (F.tq j)
            (F.tq (j + 1 : ℕ)) :=
          hi (fun t => 2 * gden F l j t) (continuous_const.mul (continuous_gden F l j)) j
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have eg : gden F (a :: l) j t = ((a.2.1 : ℂ) * F.g2 j ((a.1 : ℝ) / 2) t
            + (a.2.2 : ℂ) * F.g1 j ((a.1 : ℝ) / 2) t) + gden F l j t := by simp [gden]
        show _ = _
        rw [eg]; ring
      rw [e, Complex.add_re _ (∑ j ∈ Finset.range F.k, _)]
      congr 1
      rw [F.app_A2_grouped hΦ hs, F.app_A1_grouped hΦ hs, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
        Complex.conj_re, Complex.conj_re,
        show (2 : ℂ) * (a.2.1 : ℂ) = ((2 * a.2.1 : ℝ) : ℂ) by push_cast; ring,
        show (2 : ℂ) * (a.2.2 : ℂ) = ((2 * a.2.2 : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
  unfold sval
  rw [Complex.add_re, h0, h1]

/-! ### Spectral masses -/

lemma mem_foldl_sum {α β : Type} (g : α → β → CB) (f : β → ℂ) (R : α → β → Prop)
    (step : α) : True := trivial

/-- a `foldl` which adds an enclosure for every entry -/
lemma mem_foldl_add {β γ : Type} (g : β → CB) (f : γ → ℂ) (R : β → γ → Prop)
    (hR : ∀ b c, R b c → (g b).Mem (f c)) {l : List β} {m : List γ} (h : List.Forall₂ R l m)
    {acc : CB} {z : ℂ} (ha : acc.Mem z) :
    (l.foldl (fun a b => a + g b) acc).Mem (z + (m.map f).sum) := by
  induction h generalizing acc z with
  | nil => simpa using ha
  | cons hbc _ ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (CB.mem_add ha (hR _ _ hbc))

lemma mem_nodePhase (hS : SpecOk F B q S) {r : ℕ} (hr : r < S.npt) {m2 : ℤ}
    (hm : m2.natAbs < 1024) :
    (nodePhase (aget S.hp r) m2).Mem
      (Complex.exp (-(π * I * qc0 B q r * ((m2 : ℝ) / 2 : ℝ)))) := by
  unfold nodePhase
  cases m2 with
  | ofNat n =>
    have hn : n < 2 ^ 10 := by simpa using hm
    have h := CB.mem_conj (hS.hp r hr n hn)
    refine cast (congrArg _ ?_) h
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.ofNat_eq_natCast,
      Int.cast_natCast]
    push_cast
    ring
  | negSucc n =>
    have hn : n + 1 < 2 ^ 10 := by simpa using hm
    have h := hS.hp r hr (n + 1) hn
    refine cast (congrArg _ ?_) h
    congr 1
    push_cast
    ring

lemma Am_periodic (F : Family) (j : ℕ) (m : ℝ) (z : ℤ) :
    F.Am j (m + z * F.P) = F.Am j m ∧ F.Bm j (m + z * F.P) = F.Bm j m := by
  have h : ∀ l : ℕ, Complex.exp (π * I * F.tq l * ((m + z * F.P : ℝ) : ℂ)) =
      Complex.exp (π * I * F.tq l * m) := by
    intro l
    have hP : (F.P : ℂ) ≠ 0 := by exact_mod_cast F.hP.ne'
    have e : (π : ℂ) * I * F.tq l * ((m + z * F.P : ℝ) : ℂ) =
        π * I * F.tq l * m + ((l * z : ℤ) : ℂ) * (2 * π * I) := by
      unfold Family.tq; push_cast; field_simp
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  constructor
  · unfold Family.Am; exact Finset.sum_congr rfl (fun l _ => by rw [h])
  · unfold Family.Bm; exact Finset.sum_congr rfl (fun l _ => by rw [h])

/-- the semantic mass at the point `r` -/
noncomputable def muS (F : Family) (B : Blk) (q : Quad) (C : ℝ) (sl : List SEnt) (r : ℕ) : ℂ :=
  if r < B.k * B.sub * nQ then
    ((2 * (hw B * qw q (r % nQ)) : ℝ) : ℂ) * gden F sl (r / nQ / B.sub) (qc0 B q r)
  else atomMu F C (r - B.k * B.sub * nQ)

lemma piece_lt {B : Blk} {r : ℕ} (h : r < B.k * B.sub * nQ) : r / nQ / B.sub < B.k := by
  have h1 : r / nQ < B.k * B.sub := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < nQ)]; exact h
  have h0 : 0 < B.sub := by
    rcases Nat.eq_zero_or_pos B.sub with h2 | h2
    · rw [h2, mul_zero] at h1; exact absurd h1 (Nat.not_lt_zero _)
    · exact h2
  rw [Nat.div_lt_iff_lt_mul h0]
  exact h1

lemma mem_densAt (hF : FamOk F B) (hS : SpecOk F B q S) {L : CList} {C : ℝ} {sl : List SEnt}
    (hL : ListOk F L C sl) {r : ℕ} (hr : r < B.k * B.sub * nQ) :
    (densAt S (L.ent.map prepEnt) r).Mem (gden F sl (r / nQ / B.sub) (qc0 B q r)) := by
  have hr' : r < S.npt := by rw [hS.npt]; exact hr
  have hrt : r < S.ntot := by rw [hS.ntot]; omega
  have hj := piece_lt hr
  set j := r / nQ / B.sub with hjdef
  have hbk : S.blk.k = B.k := by rw [hS.blk]
  have hbs : S.blk.sub = B.sub := by rw [hS.blk]
  unfold densAt
  dsimp only
  rw [hbk, hbs, ← hjdef]
  set X := memo B.k (fun ri => aget S.A (j * B.k + ri) - CB.mulRB (aget S.t r)
    (aget S.Bq (j * B.k + ri))) with hX
  set tab := aget S.hp r with htab
  rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hz : CB.zero.Mem 0 := CB.mem_zero
  refine cast (congrArg _ ?_) (mem_foldl_add
    (g := fun e : Ent => nodePhase tab (prepEnt e).m2 *
      (CB.mulRB (prepEnt e).cc (aget X (prepEnt e).ri) +
        (CB.mulRB (prepEnt e).dd (aget S.Bq (j * B.k + (prepEnt e).ri))).mulI))
    (f := fun s : SEnt => (s.2.1 : ℂ) * F.g2 j ((s.1 : ℝ) / 2) (qc0 B q r)
      + (s.2.2 : ℂ) * F.g1 j ((s.1 : ℝ) / 2) (qc0 B q r))
    (R := EntOk F) ?_ hL.ent hz)
  · rw [zero_add]; rfl
  intro e s hes
  obtain ⟨hri, z, hz⟩ := hes.ri
  set ri : Fin F.k := ⟨e.ri, hri⟩ with hridef
  have hri' : e.ri < B.k := hF.k_eq ▸ hri
  have hp : (nodePhase tab (prepEnt e).m2).Mem
      (Complex.exp (-(π * I * qc0 B q r * ((s.1 : ℝ) / 2 : ℝ)))) := by
    have e1 : (prepEnt e).m2 = s.1 := hes.m2
    rw [e1]
    exact mem_nodePhase hS hr' hes.small
  have hper := Am_periodic F j (F.r ri) z
  rw [← hz] at hper
  have hA := hS.A j hj ri
  have hBq := hS.Bq j hj ri
  rw [← hper.1] at hA
  rw [← hper.2] at hBq
  have hXm : (aget X (prepEnt e).ri).Mem
      (F.Am j ((s.1 : ℝ) / 2) - (qc0 B q r : ℂ) * F.Bm j ((s.1 : ℝ) / 2)) := by
    have e1 : aget X (prepEnt e).ri = aget S.A (j * B.k + e.ri) - CB.mulRB (aget S.t r)
        (aget S.Bq (j * B.k + e.ri)) := aget_memo _ hri'
    rw [e1]
    exact CB.mem_sub hA (CB.mem_mulRB (hS.t r hrt) hBq)
  have hcc : (prepEnt e).cc.Mem (-(π * π * s.2.1)) :=
    RB.mem_neg (RB.mem_mul (RB.mem_mul mem_piR mem_piR) hes.c)
  have hdd : (prepEnt e).dd.Mem (π * s.2.2) := RB.mem_mul mem_piR hes.d
  have h := CB.mem_mul hp (CB.mem_add (CB.mem_mulRB hcc hXm)
    (CB.mem_mulI (CB.mem_mulRB hdd hBq)))
  refine cast (congrArg _ ?_) h
  unfold Family.g2 Family.g1
  push_cast
  ring

lemma mem_massOf (hF : FamOk F B) (hS : SpecOk F B q S) {L : CList} {C : ℝ} {sl : List SEnt}
    (hL : ListOk F L C sl) {r : ℕ} (hr : r < S.ntot) :
    (aget (massOf S L) r).Mem (muS F B q C sl r) := by
  unfold massOf
  rw [aget_memo _ hr]
  unfold muS
  rw [hS.npt]
  split
  · rename_i h
    exact CB.mem_mulRB (hS.wt r (by rw [hS.npt]; exact h)) (mem_densAt hF hS hL h)
  · rename_i h
    rw [hS.ntot] at hr
    have hl : r - B.k * B.sub * nQ ≤ B.k := by omega
    unfold atomMu
    refine CB.mem_mulRB ?_ (hS.q_mem _ hl)
    by_cases h0 : r - B.k * B.sub * nQ = 0
    · rw [if_pos h0, if_pos h0]; exact hL.C
    · rw [if_neg h0, if_neg h0]
      have := RB.mem_mulInt 2 hL.C
      simpa using this

/-! ### Jets of exponential sums -/

lemma jetAdd_size (g : CB) (n k : ℕ) (v : CB) (acc : Array RB) :
    (jetAdd g n k v acc).size = acc.size := by
  induction n generalizing k v acc with
  | zero => rfl
  | succ n ih => rw [jetAdd, ih, Array.size_modify]

lemma mem_jetAdd {g : CB} {G V : ℂ} (hg : g.Mem G) (n k : ℕ) (v : CB) (acc : Array RB)
    (hv : v.Mem (V * G ^ k / (k.factorial : ℂ))) (a : ℕ → ℝ)
    (ha : ∀ i < acc.size, (aget acc i).Mem (a i)) :
    ∀ i < acc.size, (aget (jetAdd g n k v acc) i).Mem
      (a i + if k ≤ i ∧ i < k + n then (V * G ^ i / (i.factorial : ℂ)).re else 0) := by
  induction n generalizing k v acc a with
  | zero =>
    intro i hi
    rw [jetAdd, if_neg (by omega), add_zero]
    exact ha i hi
  | succ n ih =>
    intro i hi
    rw [jetAdd]
    have hv' : ((v * g).divNat (k + 1)).Mem (V * G ^ (k + 1) / ((k + 1).factorial : ℂ)) := by
      have h := CB.mem_divNat (Nat.succ_pos k) (CB.mem_mul hv hg)
      have e : V * G ^ (k + 1) / ((k + 1).factorial : ℂ) =
          V * G ^ k / (k.factorial : ℂ) * G / ((k + 1 : ℕ) : ℂ) := by
        have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        field_simp
      rw [e]; exact h
    set acc' := acc.modify k (fun a => a + v.reB) with hacc
    have hsz : acc'.size = acc.size := by rw [hacc, Array.size_modify]
    set a' : ℕ → ℝ := fun i => a i + if i = k then (V * G ^ k / (k.factorial : ℂ)).re else 0
      with ha'
    have ha'' : ∀ i < acc'.size, (aget acc' i).Mem (a' i) := by
      intro i hi'
      rw [hsz] at hi'
      have e : aget acc' i = if k = i then aget acc i + v.reB else aget acc i := by
        unfold aget
        rw [hacc, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_modify]
        split
        · rw [Array.getElem?_eq_getElem hi']; rfl
        · rfl
      rw [e, ha']
      dsimp only
      by_cases h : k = i
      · subst h
        rw [if_pos rfl, if_pos rfl]
        exact RB.mem_add (ha k hi') (CB.mem_reB hv)
      · rw [if_neg h, if_neg (fun h' => h h'.symm), add_zero]
        exact ha i hi'
    have h := ih (k + 1) _ acc' hv' a' ha'' i (hsz.symm ▸ hi)
    refine cast (congrArg _ ?_) h
    rw [ha']
    dsimp only
    by_cases h1 : i = k
    · subst h1
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg h1, add_zero]
      congr 1
      by_cases h2 : k + 1 ≤ i ∧ i < k + 1 + n
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

lemma mem_fold_jet (K N : ℕ) (vv gg : ℕ → CB) (V G : ℕ → ℂ)
    (hv : ∀ i < N, (vv i).Mem (V i)) (hg : ∀ i < N, (gg i).Mem (G i)) :
    let J := Nat.fold N (fun i _ acc => jetAdd (gg i) K 0 (vv i) acc) (zeroJet K)
    J.size = K ∧ ∀ i < K, (aget J i).Mem
      (∑ r ∈ Finset.range N, (V r * G r ^ i / (i.factorial : ℂ)).re) := by
  intro J
  have key : ∀ m ≤ N, ∀ (h : m ≤ N),
      let J := Nat.fold m (fun i _ acc => jetAdd (gg i) K 0 (vv i) acc) (zeroJet K)
      J.size = K ∧ ∀ i < K, (aget J i).Mem
        (∑ r ∈ Finset.range m, (V r * G r ^ i / (i.factorial : ℂ)).re) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      refine ⟨by simp [zeroJet, memo], fun i hi => ?_⟩
      rw [Nat.fold_zero, Finset.sum_range_zero, zeroJet, aget_memo _ hi]
      exact RB.mem_zero
    | succ m ih =>
      intro hm _
      have hm' : m < N := hm
      obtain ⟨hsz, hmem⟩ := ih (by omega) (by omega)
      intro J
      have hJ : J = jetAdd (gg m) K 0 (vv m)
          (Nat.fold m (fun i _ acc => jetAdd (gg i) K 0 (vv i) acc) (zeroJet K)) := by
        show Nat.fold (m + 1) _ _ = _
        rw [Nat.fold_succ]
      refine ⟨by rw [hJ, jetAdd_size, hsz], fun i hi => ?_⟩
      have h := mem_jetAdd (hg m hm') K 0 (vv m) _ (V := V m)
        (by simpa using hv m hm') _ (fun i hi => hmem i (hsz ▸ hi)) i (by rw [hsz]; exact hi)
      rw [hJ, Finset.sum_range_succ]
      refine cast (congrArg _ ?_) h
      rw [if_pos (by omega)]
  exact (key N le_rfl le_rfl).2 |> fun h => ⟨(key N le_rfl le_rfl).1, h⟩

/-- `expJet` encloses the jet of the sum over the points `≥ start` -/
lemma mem_expJet (hS : SpecOk F B q S) (mu : Array CB) (μ : ℕ → ℂ)
    (hmu : ∀ r < S.ntot, (aget mu r).Mem (μ r)) (d : Bool) (start cn rn K : ℕ)
    (hcn : cn < 2 ^ 20) :
    ∀ i < K, (aget (expJet S mu d start cn rn K) i).Mem
      (∑ r ∈ Finset.range (S.ntot - start),
        (μ (start + r) * phi d (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q (start + r))).re *
          (rn / 4096 : ℝ) ^ i) := by
  set N := S.ntot - start with hN
  set ρ : ℝ := rn / 4096 with hρ
  set c : ℝ := cn / 4096 with hc
  set t : ℕ → ℝ := fun r => qc0 B q (start + r) with ht
  set vv : ℕ → CB := fun i =>
    if d then aget mu (start + i) * aget S.lam (start + i) * powBits (aget S.pz (start + i)) 20 0 cn
    else aget mu (start + i) * powBits (aget S.pt (start + i)) 20 0 cn with hvv
  set gg : ℕ → CB := fun i => (CB.mulRB (piR * RB.ofFrac rn 4096)
    (if d then aget S.z (start + i) else CB.ofRB (aget S.t (start + i)))).mulI with hgg
  set V : ℕ → ℂ := fun r => μ (start + r) * wk d (thR B) (t r) *
    Complex.exp (π * I * fk d (thR B) (thR' B) (t r) * c) with hV
  set G : ℕ → ℂ := fun r => π * I * fk d (thR B) (thR' B) (t r) * ρ with hG
  have hrn : (piR * RB.ofFrac rn 4096).Mem (π * ρ) := by
    have h := RB.mem_ofFrac (rn : ℤ) (q := 4096) (by norm_num)
    have e : (((rn : ℤ) : ℝ) / ((4096 : ℕ) : ℝ)) = ρ := by rw [hρ]; push_cast; ring
    rw [e] at h
    exact RB.mem_mul mem_piR h
  have hv : ∀ r < N, (vv r).Mem (V r) := by
    intro r hr
    have hr' : start + r < S.ntot := by omega
    rw [hvv, hV]
    dsimp only
    cases d
    · simp only [Bool.false_eq_true, if_false, wk, fk, mul_one]
      have h := hS.pt (start + r) hr' cn hcn
      have e : ((cn / 4096 : ℝ) : ℂ) = (c : ℂ) := rfl
      exact CB.mem_mul (hmu _ hr') h
    · simp only [if_true]
      exact CB.mem_mul (CB.mem_mul (hmu _ hr') (hS.lam _ hr')) (hS.pz _ hr' cn hcn)
  have hg : ∀ r < N, (gg r).Mem (G r) := by
    intro r hr
    have hr' : start + r < S.ntot := by omega
    have hz : (if d then aget S.z (start + r) else CB.ofRB (aget S.t (start + r))).Mem
        (fk d (thR B) (thR' B) (t r)) := by
      cases d
      · simp only [Bool.false_eq_true, if_false, fk]
        exact CB.mem_ofRB (hS.t _ hr')
      · simp only [if_true]
        exact hS.z _ hr'
    have h := CB.mem_mulI (CB.mem_mulRB hrn hz)
    refine cast (congrArg _ ?_) h
    rw [hG]; push_cast; ring
  have e : expJet S mu d start cn rn K =
      Nat.fold N (fun i _ acc => jetAdd (gg i) K 0 (vv i) acc) (zeroJet K) := rfl
  intro i hi
  rw [e]
  have h := (mem_fold_jet K N vv gg V G hv hg).2 i hi
  refine cast (congrArg _ ?_) h
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e2 : (ρ : ℝ) ^ i = ρ ^ i := rfl
  rw [← Complex.re_mul_ofReal]
  congr 1
  rw [hV, hG]
  unfold phi phiC
  dsimp only
  push_cast
  rw [mul_pow (π * I * fk d (thR B) (thR' B) (t r))]
  simp only [ht]
  ring

/-! ### Several mass tables with the same points -/

/-- the accumulated sum of products of balls -/
lemma mem_reSum (N : ℕ) (a b : ℕ → CB) (z w : ℕ → ℂ) (ha : ∀ r < N, (a r).Mem (z r))
    (hb : ∀ r < N, (b r).Mem (w r)) (R V : ℕ) (hR : ∀ r < N, (b r).rad ≤ R)
    (hV : ∀ r < N, (b r).nrm ≤ V) :
    (⟨shr (sumInt (fun r => (a r).re * (b r).re - (a r).im * (b r).im) N),
      ((sumNat (fun r => (a r).nrm + (a r).rad) N * R +
        sumNat (fun r => (a r).rad) N * V) >>> (128 : ℕ)) + 2⟩ : RB).Mem
      (∑ r ∈ Finset.range N, (z r * w r).re) := by
  set A := sumInt (fun r => (a r).re * (b r).re - (a r).im * (b r).im) N with hA
  set M := sumNat (fun r => (a r).nrm + (a r).rad) N * R + sumNat (fun r => (a r).rad) N * V with hM
  have hterm : ∀ r < N, |(z r * w r).re * 2 ^ 128 -
      (((a r).re * (b r).re - (a r).im * (b r).im : ℤ) : ℝ) / 2 ^ 128| ≤
      ((((a r).nrm + (a r).rad) * R + (a r).rad * V : ℕ) : ℝ) / 2 ^ 128 := by
    intro r hr
    set am : ℂ := ((a r).re : ℂ) + (a r).im * I with ham
    set bm : ℂ := ((b r).re : ℂ) + (b r).im * I with hbm
    set δ : ℂ := z r * 2 ^ 128 - am with hδ
    set ε : ℂ := w r * 2 ^ 128 - bm with hε
    have hδn : ‖δ‖ ≤ ((a r).rad : ℝ) := ha r hr
    have hεn : ‖ε‖ ≤ ((b r).rad : ℝ) := hb r hr
    have hamn : ‖am‖ ≤ ((a r).nrm : ℝ) := CB.norm_mid_le (a r)
    have hbmn : ‖bm‖ ≤ ((b r).nrm : ℝ) := CB.norm_mid_le (b r)
    have e : (z r * w r) * 2 ^ 128 - (am * bm) / 2 ^ 128 = (am * ε + δ * bm + δ * ε) / 2 ^ 128 := by
      rw [hδ, hε]; field_simp; ring
    have ere : (z r * w r).re * 2 ^ 128 -
        (((a r).re * (b r).re - (a r).im * (b r).im : ℤ) : ℝ) / 2 ^ 128 =
        ((z r * w r) * 2 ^ 128 - (am * bm) / 2 ^ 128).re := by
      have h1 : ((2 : ℂ) ^ 128) = (((2 : ℝ) ^ 128 : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (am * bm).re = (((a r).re * (b r).re - (a r).im * (b r).im : ℤ) : ℝ) := by
        rw [ham, hbm, Complex.mul_re]
        simp
      rw [Complex.sub_re, h1, Complex.re_mul_ofReal, Complex.div_ofReal_re, h2]
    rw [ere]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hA2 : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
    rw [e, norm_div, hA2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have hR' : ((b r).rad : ℝ) ≤ R := by exact_mod_cast hR r hr
    have hV' : ((b r).nrm : ℝ) ≤ V := by exact_mod_cast hV r hr
    have h1 : ‖am‖ * ‖ε‖ ≤ ((a r).nrm : ℝ) * R :=
      mul_le_mul hamn (hεn.trans hR') (norm_nonneg _) (Nat.cast_nonneg _)
    have h2 : ‖δ‖ * ‖bm‖ ≤ ((a r).rad : ℝ) * V :=
      mul_le_mul hδn (hbmn.trans hV') (norm_nonneg _) (Nat.cast_nonneg _)
    have h3 : ‖δ‖ * ‖ε‖ ≤ ((a r).rad : ℝ) * R :=
      mul_le_mul hδn (hεn.trans hR') (norm_nonneg _) (Nat.cast_nonneg _)
    push_cast
    linarith
  have hsum : |(∑ r ∈ Finset.range N, (z r * w r).re) * 2 ^ 128 - (A : ℝ) / 2 ^ 128| ≤
      (M : ℝ) / 2 ^ 128 := by
    have eA : (A : ℝ) = ∑ r ∈ Finset.range N,
        (((a r).re * (b r).re - (a r).im * (b r).im : ℤ) : ℝ) := by
      rw [hA, sumInt_eq, Int.cast_sum]
    have eM : (M : ℝ) = ∑ r ∈ Finset.range N,
        ((((a r).nrm + (a r).rad) * R + (a r).rad * V : ℕ) : ℝ) := by
      rw [hM, sumNat_eq, sumNat_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        Nat.cast_sum]
    rw [eA, eM, Finset.sum_mul, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun r hr => hterm r (Finset.mem_range.mp hr)))
  show |(∑ r ∈ Finset.range N, (z r * w r).re) * 2 ^ 128 - (shr A : ℝ)| ≤
    (((M >>> (128 : ℕ)) + 2 : ℕ) : ℝ)
  have h1 := abs_shr_sub A
  have h2 : (M : ℝ) / 2 ^ 128 ≤ ((M >>> 128 : ℕ) : ℝ) + 1 := by
    have h := natShift_bound M
    rwa [Nat.cast_ofNat] at h ⊢
  refine (abs_sub_le _ ((A : ℝ) / 2 ^ 128) _).trans ((add_le_add hsum h1).trans ?_)
  have h4 := Nat.cast_add (R := ℝ) (M >>> 128) 2
  have h5 : (((2 : ℕ)) : ℝ) = 2 := Nat.cast_ofNat
  refine le_trans ?_ h4.symm.le
  rw [h5]
  linarith only [h2]

/-- the values `w_k(r)` enclose `base · g^k / k!` -/
lemma mem_iterPow {v g : CB} {V G : ℂ} (hv : v.Mem V) (hg : g.Mem G) (k : ℕ) :
    (iterFn v (fun k a => (a * g).divNat (k + 1)) k).Mem (V * G ^ k / (k.factorial : ℂ)) := by
  induction k with
  | zero => simpa [iterFn] using hv
  | succ k ih =>
    have h := CB.mem_divNat (k := k + 1) (Nat.succ_pos k) (CB.mem_mul ih hg)
    refine cast (congrArg _ ?_) h
    have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

/-- `expJets` encloses the jets of the sums with the masses of the table `j` -/
lemma mem_expJets (hS : SpecOk F B q S) (mus : Array (Array CB)) (j : ℕ) (hj : j < mus.size)
    (μ : ℕ → ℂ) (hmu : ∀ r < S.ntot, (aget (aget mus j) r).Mem (μ r)) (d : Bool) (cn rn K : ℕ)
    (hcn : cn < 2 ^ 20) :
    ∀ i < K, (aget (aget (expJets S mus d cn rn K) j) i).Mem
      (∑ r ∈ Finset.range S.ntot,
        (μ r * phi d (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re *
          (rn / 4096 : ℝ) ^ i) := by
  intro i hi
  set ρ : ℝ := rn / 4096 with hρ
  set c : ℝ := cn / 4096 with hc
  set t : ℕ → ℝ := fun r => qc0 B q r with ht
  set V : ℕ → ℂ := fun r => wk d (thR B) (t r) *
    Complex.exp (π * I * fk d (thR B) (thR' B) (t r) * c) with hV
  set G : ℕ → ℂ := fun r => π * I * fk d (thR B) (thR' B) (t r) * ρ with hG
  have hrn : (piR * RB.ofFrac rn 4096).Mem (π * ρ) := by
    have h := RB.mem_ofFrac (rn : ℤ) (q := 4096) (by norm_num)
    have e : (((rn : ℤ) : ℝ) / ((4096 : ℕ) : ℝ)) = ρ := by rw [hρ]; push_cast; ring
    rw [e] at h
    exact RB.mem_mul mem_piR h
  set W := jetPow S d cn rn K with hW
  have hw : ∀ r < S.ntot, (aget (aget W r) i).Mem (V r * G r ^ i / (i.factorial : ℂ)) := by
    intro r hr
    set v : CB := if d then aget S.lam r * powBits (aget S.pz r) 20 0 cn
      else powBits (aget S.pt r) 20 0 cn with hv
    set f : CB := if d then aget S.z r else CB.ofRB (aget S.t r) with hf
    set g : CB := (CB.mulRB (piR * RB.ofFrac rn 4096) f).mulI with hg
    have e : aget W r = iterArr v (fun k a => (a * g).divNat (k + 1)) (K - 1) := by
      rw [hW]
      unfold jetPow
      dsimp only
      rw [aget_memo _ hr]
    have ei : aget (aget W r) i = iterFn v (fun k a => (a * g).divNat (k + 1)) i := by
      rw [e]
      exact iterArr_getD v default _ (K - 1) i (by omega)
    rw [ei]
    refine mem_iterPow ?_ ?_ i
    · rw [hv, hV]
      dsimp only
      cases d
      · simp only [Bool.false_eq_true, if_false, wk, fk, one_mul]
        exact hS.pt r hr cn hcn
      · simp only [if_true]
        exact CB.mem_mul (hS.lam r hr) (hS.pz r hr cn hcn)
    · have hz : f.Mem (fk d (thR B) (thR' B) (t r)) := by
        rw [hf]
        cases d
        · simp only [Bool.false_eq_true, if_false, fk]
          exact CB.mem_ofRB (hS.t r hr)
        · simp only [if_true]
          exact hS.z r hr
      have h := CB.mem_mulI (CB.mem_mulRB hrn hz)
      refine cast (congrArg _ ?_) h
      rw [hG]; push_cast; ring
  have key := mem_reSum S.ntot (fun r => aget (aget mus j) r) (fun r => aget (aget W r) i) μ
    (fun r => V r * G r ^ i / (i.factorial : ℂ)) hmu hw
    (maxNat (fun r => (aget (aget W r) i).rad) S.ntot)
    (maxNat (fun r => (aget (aget W r) i).nrm) S.ntot)
    (fun r hr => le_maxNat (fun r => (aget (aget W r) i).rad) hr)
    (fun r hr => le_maxNat (fun r => (aget (aget W r) i).nrm) hr)
  have e : aget (aget (expJets S mus d cn rn K) j) i =
      ⟨shr (sumInt (fun r => (aget (aget mus j) r).re * (aget (aget W r) i).re -
          (aget (aget mus j) r).im * (aget (aget W r) i).im) S.ntot),
        ((sumNat (fun r => (aget (aget mus j) r).nrm + (aget (aget mus j) r).rad) S.ntot *
            maxNat (fun r => (aget (aget W r) i).rad) S.ntot +
          sumNat (fun r => (aget (aget mus j) r).rad) S.ntot *
            maxNat (fun r => (aget (aget W r) i).nrm) S.ntot) >>> (128 : ℕ)) + 2⟩ := by
    unfold expJets
    dsimp only
    rw [aget_memo _ hj, aget_memo _ hi, aget_memo _ hi, aget_memo _ hi]
  rw [e]
  refine cast (congrArg _ ?_) key
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Complex.re_mul_ofReal]
  congr 1
  rw [hV, hG]
  unfold phi phiC
  dsimp only
  push_cast
  rw [mul_pow (π * I * fk d (thR B) (thR' B) (t r))]
  simp only [ht]
  ring

end SQC
