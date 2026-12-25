import SQ.Num.Solve
import SQ.Interp.Families

/-!
# The generic theorem: the checks imply invertibility and the sign conditions
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

lemma nodeList_le (b : Blk) {M M2 : ℕ} (h : M ≤ M2) :
    ∃ l, nodeList b M2 = nodeList b M ++ l := by
  unfold nodeList
  have e : 2 * M2 = 2 * M + (2 * M2 - 2 * M) := by omega
  rw [e, List.range_add, List.filterMap_append]
  exact ⟨_, rfl⟩

/-- the finite block: `‖w‖₁ ≤ 2 lamB ‖M w‖₁` -/
lemma block_inv (P : Setup pr q S) {lamB : ℕ} {inv : String}
    (hblock : checkBlock q pr lamB inv = true) :
    (∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList, x.2.2.2 = true) ∧
    ∀ w : Fin (coords pr.blks pr.M).length → ℝ,
      ∑ g, |w g| ≤ 2 * (lamB : ℝ) * ∑ g, |∑ h, Mg P g h * w h| := by
  unfold checkBlock at hblock
  dsimp only at hblock
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hblock
  obtain ⟨⟨hM, hom⟩, hinv⟩ := hblock
  have hom' : ∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList,
      x.2.2.2 = true := by
    intro a x hx
    have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
    have h1 : omegaData (mkSpec q (aget pr.blks a)) ∈ (mkSpecs q pr.blks).map omegaData := by
      rw [Array.mem_map]
      refine ⟨mkSpec q (aget pr.blks a), ?_, rfl⟩
      unfold mkSpecs
      rw [Array.mem_map]
      refine ⟨aget pr.blks a, ?_, rfl⟩
      unfold aget
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha, Option.getD_some]
      exact Array.getElem_mem ha
    obtain ⟨i, hi, e⟩ := Array.getElem_of_mem h1
    have h2 := (Array.all_eq_true.mp hom) i hi
    rw [e] at h2
    obtain ⟨j, hj, e2⟩ := Array.getElem_of_mem (Array.mem_def.mpr hx)
    have h3 := (Array.all_eq_true.mp h2) j hj
    rwa [e2] at h3
  refine ⟨hom', fun w => ?_⟩
  exact checkInv_sound hinv (Mg P) (fun g h => mem_matrix P hM hom' g h) w

/-- the term membership for one parameter order evaluated on its own (used by the residual) -/
lemma mem_ordTerm1 (P : Setup pr q S) (a : Fin m) (j : ℕ) (hj : j < pr.lists.size) (cn rn K : ℕ)
    (hcn : cn < 2 ^ 20) (tm : Term) (htm : tm ∈ (aget pr.terms a).toList) (i : ℕ) (hi : i < K) :
    ((RB.mulInt tm.c2 ((aget (expJet (aget (mkEnv q pr).specs tm.b)
        (aget (aget (mkEnv q pr).mu j) tm.b) tm.dual 0 cn rn K) i).widen
      (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
        rn))).divNat 2).Mem (termV P tm j i (cn / 4096) (rn / 4096)) := by
  have hb := term_b P a tm htm
  have hs := spec_env P ⟨tm.b, hb⟩
  have h := mem_term P ⟨tm.b, hb⟩ j hj tm.dual cn rn K hcn i hi
  unfold termV ext0
  rw [dif_pos hb]
  dsimp only at hs h
  rw [hs]
  exact mem_half tm.c2 h

set_option maxHeartbeats 4000000 in
/-- **Invertibility and the distance of the reference solution.** -/
theorem system_sound (P : Setup pr q S) (hR : RefOk P) (T : S.Target) {Tg : Tgt}
    {tj : Fin m → ℕ → ℝ → ℝ} {lo0 : Fin m → ℕ} (hT : TgtOk pr m Tg tj P.u lo0)
    (htj : ∀ (a : Fin m) (n : (S.fam a).Node), T.t a (Family.nval n) = tj a 0 (Family.nval n) ∧
      T.t' a (Family.nval n) = tj a 1 (Family.nval n))
    (htail : TailOk pr Tg tj) {lamB : ℕ} {inv : String}
    (hblock : checkBlock q pr lamB inv = true) (hres : checkRes q pr Tg lamB = true) :
    Function.Bijective S.L ∧
      (∀ x, S.L x = T.rhs → ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹) ∧ pr.etaE ≤ 128 := by
  classical
  obtain ⟨hom, hinv⟩ := block_inv P hblock
  unfold checkRes at hres
  dsimp only at hres
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
  obtain ⟨⟨⟨hMM, hM2⟩, -⟩, heta⟩ := hres
  have hM : pr.M ≤ 250 := hMM.trans hM2
  set N := (coords pr.blks pr.M).length with hN
  set fin : ℕ → ℕ × ℕ := fun a => (memo pr.blks.size (resFin q pr Tg)).getD a (0, 0) with hfin
  set tl : ℕ → ℕ × ℕ × ℕ := fun a => (memo pr.blks.size (tailData q pr Tg)).getD a (0, 0, 0)
    with htl
  have hfina : ∀ a : Fin m, fin a = resFin q pr Tg a := by
    intro a
    have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
    rw [hfin]; dsimp only; unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos ha, Option.getD_some]
  have htla : ∀ a : Fin m, tl a = tailData q pr Tg a := by
    intro a
    have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
    rw [htl]; dsimp only; unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos ha, Option.getD_some]
  replace heta : checkEta pr.blks.size lamB pr.etaE fin tl = true := heta
  unfold checkEta at heta
  dsimp only at heta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heta
  rw [P.size] at heta
  obtain ⟨⟨⟨he, hdel⟩, hbij⟩, hres⟩ := heta
  set L0n := 2 * lamB with hL0n
  set kapn := sumNat (fun a => (tl a).1) m with hkapn
  set deln := sumNat (fun a => (tl a).2.1) m with hdeln
  set rFn := sumNat (fun a => (fin a).1) m with hrFn
  set rTn := sumNat (fun a => (fin a).2 + (tl a).2.2) m with hrTn
  set L0 : ℝ := (L0n : ℝ) with hL0
  set κ : ℝ := (kapn : ℝ) with hκ
  set δ : ℝ := (deln : ℝ) / 2 ^ 128 with hδ
  have hL00 : 0 ≤ L0 := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := Nat.cast_nonneg _
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hu : (unit.natAbs : ℝ) = 2 ^ 128 := by
    have : unit.natAbs = 2 ^ 128 := by decide
    rw [this, Nat.cast_pow, Nat.cast_ofNat]
  -- the weights of the rows
  set W : Fin m → ℝ := fun a => (wMax (omegaData (mkSpec q (aget pr.blks a))) : ℝ) with hW
  have hW0 : ∀ a, 0 ≤ W a := fun a => Nat.cast_nonneg _
  choose duals hdet hdmem hdnd hdsum using P.terms
  -- the checker's tail data of row `a`
  set fT : Term → ℕ := fun tm => tm.c2.natAbs * (mkSpec q (aget pr.blks tm.b)).blk.wr true *
    (1 + 4 * (mkSpec q (aget pr.blks tm.b)).blk.zr true) * (mkSpec q (aget pr.blks tm.b)).blk.tsum
    with hfT
  set kapT : Term → ℕ := fun tm => fT tm *
    ((mkSpec q (aget pr.blks tm.b)).m2 + (mkSpec q (aget pr.blks tm.b)).m1) with hkapT
  set massT : Term → ℕ := fun tm =>
    sumNat (fun j => aget (aget (mkEnv q pr).mb j) tm.b) pr.lists.size with hmassT
  set qM : ℕ → Term → ℕ := fun c tm =>
    decayExp (mkSpec q (aget pr.blks tm.b)).blk true (4096 * c) with hqM
  have hdata : ∀ a : Fin m, tailData q pr Tg a =
      (wMax (omegaData (mkSpec q (aget pr.blks a))) * ((duals a).map kapT).sum,
       wMax (omegaData (mkSpec q (aget pr.blks a))) *
          ((duals a).map (fun tm => (kapT tm * unit.natAbs) >>> qM pr.M tm + 1)).sum,
       wMax (omegaData (mkSpec q (aget pr.blks a))) *
          (((duals a).map (fun tm => (fT tm * massT tm) >>> qM pr.M2 tm + 1)).sum
            + Tg.tail a pr.M2)) := by
    intro a
    have hspec : ∀ tm ∈ duals a, aget (mkEnv q pr).specs tm.b = mkSpec q (aget pr.blks tm.b) :=
      fun tm htm => spec_env P ⟨tm.b, (hdmem a tm htm).2⟩
    have key : ∀ (l : List Term) (acc : ℕ × ℕ × ℕ), (∀ tm ∈ l, tm ∈ duals a) →
        l.foldl (fun acc tm =>
          if tm.dual then
            let S := aget (mkEnv q pr).specs tm.b
            let f := tm.c2.natAbs * S.blk.wr true * (1 + 4 * S.blk.zr true) * S.blk.tsum
            let qM := decayExp S.blk true (4096 * pr.M)
            let qM2 := decayExp S.blk true (4096 * pr.M2)
            let kap := f * (S.m2 + S.m1)
            let mass := sumNat (fun j => aget (aget (mkEnv q pr).mb j) tm.b) pr.lists.size
            (acc.1 + kap, acc.2.1 + (kap * unit.natAbs) >>> qM + 1,
              acc.2.2 + (f * mass) >>> qM2 + 1)
          else acc) acc =
        (acc.1 + (l.map kapT).sum,
         acc.2.1 + (l.map (fun tm => (kapT tm * unit.natAbs) >>> qM pr.M tm + 1)).sum,
         acc.2.2 + (l.map (fun tm => (fT tm * massT tm) >>> qM pr.M2 tm + 1)).sum) := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons t l ih =>
        intro acc hl
        have ht := hl t (List.mem_cons_self ..)
        rw [List.foldl_cons, ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
          if_pos (hdmem a t ht).1]
        simp only [hspec t ht, List.map_cons, List.sum_cons]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show acc.1 + kapT t + (l.map kapT).sum = _
          rw [add_assoc]
        · show acc.2.1 + (kapT t * unit.natAbs) >>> qM pr.M t + 1 + _ = _
          simp only [add_assoc]
        · show acc.2.2 + (fT t * massT t) >>> qM pr.M2 t + 1 + _ = _
          simp only [add_assoc]
    unfold tailData tailDataE
    dsimp only
    rw [spec_env P a, ← Array.foldl_toList, hdet a, List.foldl_cons]
    simp only [Bool.false_eq_true, if_false]
    rw [key (duals a) (0, 0, 0) (fun _ h => h)]
    simp only [zero_add]
  -- consequences for the real constants
  have hGle : ∀ a : Fin m, ∀ tm ∈ duals a, (tm.c2.natAbs : ℝ) * Gb q pr tm.b ≤ (kapT tm : ℝ) := by
    intro a tm htm
    have hsb : (mkSpec q (aget pr.blks tm.b)).blk = aget pr.blks tm.b :=
      (specOk_env P ⟨tm.b, (hdmem a tm htm).2⟩).blk
    rw [hkapT]
    dsimp only
    rw [hfT]
    dsimp only
    rw [hsb]
    unfold Gb Spec.m2 Spec.m1
    push_cast
    have h0 : (0 : ℝ) ≤ (tm.c2.natAbs : ℝ) * (mkSpec q (aget pr.blks tm.b)).stot *
        (aget pr.blks tm.b).wr true * (1 + 4 * (aget pr.blks tm.b).zr true) *
        (aget pr.blks tm.b).tsum := by positivity
    nlinarith [h0]
  have hsumle : ∀ (l : List Term) (f g : Term → ℝ), (∀ t ∈ l, f t ≤ g t) →
      (l.map f).sum ≤ (l.map g).sum := fun l f g h => List.sum_le_sum h
  have hcast : ∀ (l : List Term) (f : Term → ℕ), (((l.map f).sum : ℕ) : ℝ) =
      (l.map (fun t => (f t : ℝ))).sum := by
    intro l f
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  -- (κ) over all nodes, (δ) over the nodes beyond `M`
  have hkapa : ∀ a : Fin m, ∀ (x : S.Unknown) (X : ℝ), (∀ b, ‖x b‖ ≤ X) →
      ∀ s : Finset ((S.fam a).Node × Bool), ∑ p ∈ s, |Tp S x a p| ≤ ((tl a).1 : ℝ) * X := by
    intro a x X hX s
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX a)
    have h := Tp_sum_le P hom x hX a 0 (duals a) (hdet a) s
      (fun p _ => by rw [Nat.cast_zero]; exact (Family.nval_pos p.1).le)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hX0)
    rw [htla a, hdata a]
    dsimp only
    rw [Nat.cast_mul, hcast]
    refine mul_le_mul_of_nonneg_left (hsumle _ _ _ (fun tm htm => ?_)) (Nat.cast_nonneg _)
    have hdec : decayExp (aget pr.blks tm.b) true (4096 * 0) = 0 := by simp [decayExp]
    rw [hdec, pow_zero, inv_one, mul_one]
    exact hGle a tm htm
  have hshift : ∀ (n k : ℕ), (n : ℝ) * (2 ^ k)⁻¹ ≤
      ((((n * unit.natAbs) >>> k + 1 : ℕ)) : ℝ) / 2 ^ 128 := by
    intro n k
    have h := natDiv_bound (n * unit.natAbs) (2 ^ k) (by positivity)
    rw [Nat.cast_mul, hu, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [le_div_iff₀ (by positivity), Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_one]
    refine le_trans (le_of_eq ?_) h
    ring
  have hdela : ∀ a : Fin m, ∀ (x : S.Unknown) (X : ℝ), (∀ b, ‖x b‖ ≤ X) →
      ∀ s : Finset ((S.fam a).Node × Bool), (∀ p ∈ s, (pr.M : ℝ) ≤ Family.nval p.1) →
      ∑ p ∈ s, |Tp S x a p| ≤ ((tl a).2.1 : ℝ) / 2 ^ 128 * X := by
    intro a x X hX s hs
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX a)
    have h := Tp_sum_le P hom x hX a pr.M (duals a) (hdet a) s hs
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hX0)
    rw [htla a, hdata a]
    dsimp only
    rw [Nat.cast_mul, hcast, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_eq_mul_inv, ← List.sum_map_mul_right]
    refine hsumle _ _ _ (fun tm htm => ?_)
    have hsb : (mkSpec q (aget pr.blks tm.b)).blk = aget pr.blks tm.b :=
      (specOk_env P ⟨tm.b, (hdmem a tm htm).2⟩).blk
    have e : qM pr.M tm = decayExp (aget pr.blks tm.b) true (4096 * pr.M) := by
      rw [hqM]; dsimp only; rw [hsb]
    rw [e, ← mul_assoc, ← div_eq_mul_inv (((_ : ℕ)) : ℝ)]
    exact (mul_le_mul_of_nonneg_right (hGle a tm htm) (by positivity)).trans (hshift _ _)
  have hkapsum : ∀ a : Fin m, ((tl a).1 : ℝ) ≤ κ := by
    intro a
    rw [hκ, hkapn, sumNat_eq, Nat.cast_sum]
    exact Finset.single_le_sum (f := fun i => ((tl i).1 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr a.2)
  have hdelsum : ∑ a : Fin m, ((tl a).2.1 : ℝ) / 2 ^ 128 = δ := by
    rw [← Finset.sum_div, hδ, hdeln, sumNat_eq, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun a => ((tl a).2.1 : ℝ))]
  have hdelle : ∀ a : Fin m, ((tl a).2.1 : ℝ) / 2 ^ 128 ≤ δ := by
    intro a
    rw [← hdelsum]
    exact Finset.single_le_sum (f := fun i : Fin m => ((tl i).2.1 : ℝ) / 2 ^ 128)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  -- truncation and coordinates
  set trunc : S.Unknown → S.Unknown := fun x a =>
    ⟨fun p => if Family.nval p.1 ≤ pr.M then x a p else 0, by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        ((lp.memℓp (x a)).summable (p := 1) (by norm_num) |>.congr (fun p => by
          rw [ENNReal.toReal_one, Real.rpow_one]))
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _⟩ with htrunc
  have htr : ∀ x a p, (trunc x a : (S.fam a).Node × Bool → ℝ) p =
      if Family.nval p.1 ≤ pr.M then x a p else 0 := fun _ _ _ => rfl
  have smk : ∀ a : Fin m, Function.Injective (fun p : (S.fam a).Node × Bool =>
      (⟨a, p⟩ : Σ a : Fin m, (S.fam a).Node × Bool)) := by
    intro a u v h
    injection h
  set Rx : S.Unknown → (Fin N → ℝ) := fun x g => x (key P g).1 (key P g).2 with hRx
  have hExm : ∀ (w : Fin N → ℝ) (a : Fin m), Memℓp
      (fun p : (S.fam a).Node × Bool => ∑ g, if key P g = ⟨a, p⟩ then w g else 0) 1 := by
    intro w a
    set s : Finset ((S.fam a).Node × Bool) :=
      Finset.preimage (Finset.univ.image (key P)) (fun p => (⟨a, p⟩ : Σ a, (S.fam a).Node × Bool))
        ((smk a).injOn) with hs
    refine lp_finite_mem s (fun p hp => ?_)
    refine Finset.sum_eq_zero (fun g _ => ?_)
    rw [if_neg]
    intro e
    apply hp
    rw [hs, Finset.mem_preimage, Finset.mem_image]
    exact ⟨g, Finset.mem_univ _, e⟩
  set Ex : (Fin N → ℝ) → S.Unknown := fun w a => ⟨_, hExm w a⟩ with hEx
  have hExa : ∀ w a p, (Ex w a : (S.fam a).Node × Bool → ℝ) p =
      ∑ g, if key P g = ⟨a, p⟩ then w g else 0 := fun _ _ _ => rfl
  have hinj := key_injective P
  have hExkey : ∀ w g, (Ex w (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2
      = w g := by
    intro w g
    rw [hExa]
    have e : ∀ h, (key P h = ⟨(key P g).1, (key P g).2⟩) ↔ h = g := by
      intro h
      exact ⟨fun he => hinj he, fun he => he ▸ rfl⟩
    simp only [e]
    rw [Finset.sum_ite_eq' Finset.univ g w, if_pos (Finset.mem_univ g)]
  have hRE : ∀ w, Rx (Ex w) = w := fun w => funext (fun g => hExkey w g)
  have hRtr : ∀ x, Rx (trunc x) = Rx x := by
    intro x
    funext g
    show (trunc x (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
    rw [htr, if_pos (key_le P g)]
  have hER : ∀ x, Ex (Rx x) = trunc x := by
    intro x
    funext a
    refine lp.ext (funext fun p => ?_)
    rw [hExa, htr]
    split
    · rename_i h
      obtain ⟨g, hg⟩ := key_surj P a p h
      have e : ∀ h', (key P h' = ⟨a, p⟩) ↔ h' = g := by
        intro h'
        exact ⟨fun he => hinj (he.trans hg.symm), fun he => he ▸ hg⟩
      simp only [e]
      rw [Finset.sum_ite_eq' Finset.univ g, if_pos (Finset.mem_univ g)]
      show x (key P g).1 (key P g).2 = _
      rw [hg]
    · rename_i h
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [if_neg]
      intro e
      apply h
      have := key_le P g
      rw [e] at this
      exact this
  -- sums over the coordinates of one block
  have hsumg : ∀ (w : Fin N → ℝ) (v : ∀ a, (S.fam a).Node × Bool → ℝ) (a : Fin m)
      (s : Finset ((S.fam a).Node × Bool)),
      (∀ g (e : (key P g).1 = a), ∃ p ∈ s, key P g = ⟨a, p⟩) →
      (∀ p ∈ s, ∃ g, key P g = ⟨a, p⟩) →
      ∑ p ∈ s, |v a p| = ∑ g, if (key P g).1 = a then |v (key P g).1 (key P g).2| else 0 := by
    intro _ v a s h1 h2
    have e : ∀ p ∈ s, |v a p| = ∑ g, if key P g = ⟨a, p⟩ then
        |v (key P g).1 (key P g).2| else 0 := by
      intro p hp
      obtain ⟨g, hg⟩ := h2 p hp
      have e' : ∀ h', (key P h' = ⟨a, p⟩) ↔ h' = g := by
        intro h'
        exact ⟨fun he => hinj (he.trans hg.symm), fun he => he ▸ hg⟩
      simp only [e']
      rw [Finset.sum_ite_eq' Finset.univ g, if_pos (Finset.mem_univ g)]
      rw [hg]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases ha : (key P g).1 = a
    · rw [if_pos ha]
      obtain ⟨p, hp, hk⟩ := h1 g ha
      have e' : ∀ p' ∈ s, (if key P g = ⟨a, p'⟩ then |v (key P g).1 (key P g).2| else 0) =
          if p = p' then |v (key P g).1 (key P g).2| else 0 := by
        intro p' _
        by_cases hpp : p = p'
        · rw [if_pos hpp, if_pos (hpp ▸ hk)]
        · rw [if_neg hpp, if_neg]
          intro h'
          exact hpp (smk a (hk.symm.trans h'))
      rw [Finset.sum_congr rfl e', Finset.sum_ite_eq, if_pos hp]
    · rw [if_neg ha]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rw [if_neg]
      intro h'
      exact ha (congrArg Sigma.fst h')
  -- the finite set of coordinates of the block `a`
  set sa : ∀ a : Fin m, Finset ((S.fam a).Node × Bool) := fun a =>
    Finset.preimage (Finset.univ.image (key P)) (fun p => (⟨a, p⟩ : Σ a, (S.fam a).Node × Bool))
      ((smk a).injOn) with hsa
  have hsamem : ∀ a p, p ∈ sa a ↔ ∃ g, key P g = ⟨a, p⟩ := by
    intro a p
    rw [hsa]
    simp only [Finset.mem_preimage, Finset.mem_image, Finset.mem_univ, true_and]
  have hsale : ∀ a p, p ∈ sa a ↔ Family.nval p.1 ≤ pr.M := by
    intro a p
    rw [hsamem]
    constructor
    · rintro ⟨g, hg⟩
      have := key_le P g
      rw [hg] at this
      exact this
    · exact key_surj P a p
  have hblocksum : ∀ (v : ∀ a, (S.fam a).Node × Bool → ℝ),
      ∑ g, |v (key P g).1 (key P g).2| = ∑ a, ∑ p ∈ sa a, |v a p| := by
    intro v
    have h : ∀ a, ∑ p ∈ sa a, |v a p| =
        ∑ g, if (key P g).1 = a then |v (key P g).1 (key P g).2| else 0 := by
      intro a
      refine hsumg (fun _ => 0) v a (sa a) (fun g e => ?_) (fun p hp => (hsamem a p).mp hp)
      have hk : ∀ k : Σ a, (S.fam a).Node × Bool, k.1 = a → ∃ p, k = ⟨a, p⟩ := by
        rintro ⟨a', p⟩ rfl
        exact ⟨p, rfl⟩
      obtain ⟨p, hp⟩ := hk _ e
      exact ⟨p, (hsamem a p).mpr ⟨g, hp⟩, hp⟩
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_ite_eq Finset.univ (key P g).1, if_pos (Finset.mem_univ _)]
  -- the matrix is `Rx L Ex`
  have hMat : ∀ (w : Fin N → ℝ) (g : Fin N), ∑ h, Mg P g h * w h = Rx (S.L (Ex w)) g := by
    intro w g
    show _ = (S.L (Ex w) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2
    rw [L_coe, hExkey]
    have hMg : ∀ h, Mg P g h * w h = (if g = h then w h else 0) +
        S.coup (key P g).1 (key P h).1 * (jetK P g h * w h) := by
      intro h
      unfold Mg
      split <;> ring
    simp_rw [hMg]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    congr 1
    unfold Tp
    set a := (key P g).1 with ha
    set p := (key P g).2 with hp
    have hserS : ∀ (b : Fin m) (Φ : ℝ → ℂ), (serSpec (Ex w b)).app Φ =
        ∑ h, if (key P h).1 = b then
          ((w h : ℝ) : ℂ) * ((serSpec (F := S.fam (key P h).1) 0).A (key P h).2).app Φ
          else 0 := by
      intro b Φ
      have h1 : (serSpec (Ex w b)).app Φ = ∑ p' ∈ sa b,
          (((Ex w b : (S.fam b).Node × Bool → ℝ) p' : ℝ) : ℂ) *
            ((serSpec (F := S.fam b) 0).A p').app Φ := by
        show ∑' p', (((Ex w b : (S.fam b).Node × Bool → ℝ) p' : ℝ) : ℂ) *
          ((serSpec (Ex w b)).A p').app Φ = _
        refine tsum_eq_sum (fun p' hp' => ?_)
        have h0 : (Ex w b : (S.fam b).Node × Bool → ℝ) p' = 0 := by
          rw [hExa]
          refine Finset.sum_eq_zero (fun g' _ => ?_)
          rw [if_neg]
          intro e
          exact hp' ((hsamem b p').mpr ⟨g', e⟩)
        rw [h0, Complex.ofReal_zero, zero_mul]
      rw [h1]
      have h2 : ∀ p' ∈ sa b, (((Ex w b : (S.fam b).Node × Bool → ℝ) p' : ℝ) : ℂ) *
            ((serSpec (F := S.fam b) 0).A p').app Φ =
          ∑ h, if key P h = ⟨b, p'⟩ then ((w h : ℝ) : ℂ) *
            ((serSpec (F := S.fam b) 0).A p').app Φ else 0 := by
        intro p' _
        rw [hExa, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        split
        · rfl
        · rw [Complex.ofReal_zero, zero_mul]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      have hk : ∀ k : Σ a, (S.fam a).Node × Bool, (∀ p' ∈ sa b, k ≠ ⟨b, p'⟩) → k.1 = b →
          k ∈ Finset.univ.image (key P) → False := by
        rintro ⟨a', p'⟩ hne rfl hm
        refine hne p' ((hsamem _ p').mpr ?_) rfl
        obtain ⟨g', -, hg'⟩ := Finset.mem_image.mp hm
        exact ⟨g', hg'⟩
      have key2 : ∀ (k : Σ a, (S.fam a).Node × Bool), k ∈ Finset.univ.image (key P) →
          (∑ p' ∈ sa b, if k = ⟨b, p'⟩ then ((w h : ℝ) : ℂ) *
              ((serSpec (F := S.fam b) 0).A p').app Φ else 0) =
            if k.1 = b then ((w h : ℝ) : ℂ) *
              ((serSpec (F := S.fam k.1) 0).A k.2).app Φ else 0 := by
        rintro ⟨a', p0⟩ hm
        by_cases hab : a' = b
        · subst hab
          rw [if_pos rfl]
          have hp0 : p0 ∈ sa a' := by
            refine (hsamem _ p0).mpr ?_
            obtain ⟨g', -, hg'⟩ := Finset.mem_image.mp hm
            exact ⟨g', hg'⟩
          have e : ∀ p' ∈ sa a', (if (⟨a', p0⟩ : Σ a, (S.fam a).Node × Bool) = ⟨a', p'⟩ then
                ((w h : ℝ) : ℂ) * ((serSpec (F := S.fam a') 0).A p').app Φ else 0) =
              if p0 = p' then ((w h : ℝ) : ℂ) * ((serSpec (F := S.fam a') 0).A p').app Φ
              else 0 := by
            intro p' _
            by_cases hpp : p0 = p'
            · rw [if_pos hpp, if_pos (by rw [hpp])]
            · rw [if_neg hpp, if_neg (fun h' => hpp (smk a' h'))]
          rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos hp0]
          try rfl
        · rw [if_neg hab]
          exact Finset.sum_eq_zero (fun p' _ => by
            rw [if_neg (fun h' => hab (congrArg Sigma.fst h'))])
      exact key2 (key P h) (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    have hK : ∀ (b : Fin m) (s : ℝ), S.Kser b (Ex w b) s =
          (∑ h, if (key P h).1 = b then w h * kval P h 0 s else 0) ∧
        S.dKser b (Ex w b) s = (∑ h, if (key P h).1 = b then w h * kval P h 1 s else 0) := by
      intro b s
      have key3 : ∀ (i : ℕ), ((serSpec (Ex w b)).app (phi true (S.θ b) (S.θ' b) i s)).re =
          ∑ h, if (key P h).1 = b then w h * kval P h i s else 0 := by
        intro i
        rw [hserS, Complex.re_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        split
        · rename_i hb
          subst b
          rw [Complex.re_ofReal_mul]
          rfl
        · rw [Complex.zero_re]
      refine ⟨?_, ?_⟩
      · show ((serSpec (Ex w b)).app (kwave (S.θ b) (S.θ' b) s)).re = _
        rw [← phi_kwave]
        exact key3 0
      · show ((serSpec (Ex w b)).app (dkwave (S.θ b) (S.θ' b) s)).re = _
        rw [← phi_dkwave]
        exact key3 1
    have hjet : ∀ b : Fin m, (S.Sop a b (Ex w b) : (S.fam a).Node × Bool → ℝ) p =
        ∑ h, if (key P h).1 = b then jetK P g h * w h else 0 := by
      intro b
      rw [Sop_apply]
      have hj : S.jet a (S.Kser b (Ex w b)) (S.dKser b (Ex w b)) p =
          if p.2 then (S.dKser b (Ex w b) (Family.nval p.1) -
              (S.fam a).gam (Family.nres p.1) * S.Kser b (Ex w b) (Family.nval p.1)) /
              (S.fam a).om (Family.nres p.1)
          else S.Kser b (Ex w b) (Family.nval p.1) / (S.fam a).om (Family.nres p.1) := rfl
      have hk : ∀ h, jetK P g h = if p.2 then (kval P h 1 (Family.nval p.1) -
              (S.fam a).gam (Family.nres p.1) * kval P h 0 (Family.nval p.1)) /
              (S.fam a).om (Family.nres p.1)
          else kval P h 0 (Family.nval p.1) / (S.fam a).om (Family.nres p.1) := fun _ => rfl
      rw [hj, (hK b _).1, (hK b _).2]
      split
      · rename_i hp2
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [hk, if_pos hp2]
        split <;> ring
      · rename_i hp2
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [hk, if_neg hp2]
        split <;> ring
    rw [Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => congrArg (S.coup a b * ·) (hjet b))]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have e : ∀ b : Fin m, (S.coup a b * if (key P h).1 = b then jetK P g h * w h else 0) =
        if (key P h).1 = b then S.coup a b * (jetK P g h * w h) else 0 := by
      intro b; split <;> ring
    simp_rw [e]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hinv' : ∀ w : Fin N → ℝ, ∑ g, |w g| ≤ L0 * ∑ g, |∑ h, Mg P g h * w h| := by
    intro w
    have h := hinv w
    have e : L0 = 2 * (lamB : ℝ) := by rw [hL0, hL0n]; push_cast; ring
    rw [e]; exact h
  -- the matrix as a linear equivalence
  set Mlin : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.toLin' (Matrix.of (Mg P)) with hMlin
  have hMl : ∀ w g, Mlin w g = ∑ h, Mg P g h * w h := by
    intro w g
    rw [hMlin, Matrix.toLin'_apply]
    rfl
  have hMinj : Function.Injective Mlin := by
    refine (injective_iff_map_eq_zero Mlin).mpr (fun w hw => ?_)
    have h := hinv' w
    have h0 : ∑ g, |∑ h, Mg P g h * w h| = 0 := by
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [← hMl, hw, Pi.zero_apply, abs_zero]
    rw [h0, mul_zero] at h
    funext g
    have h1 := Finset.single_le_sum (f := fun g => |w g|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ g)
    exact abs_nonpos_iff.mp (h1.trans h)
  set Me : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := LinearEquiv.ofInjectiveEndo Mlin hMinj with hMe
  have hMe1 : ∀ w, Me w = Mlin w := fun _ => rfl
  -- norms
  have hnorm : ∀ (x : S.Unknown) (a : Fin m), ‖x a‖ = (∑ p ∈ sa a, |x a p|) +
      ∑' p, if Family.nval p.1 ≤ pr.M then 0 else |x a p| := by
    intro x a
    have hs := Xsp_summable (x a)
    have h1 : Summable (fun p => if Family.nval p.1 ≤ pr.M then |x a p| else 0) :=
      Summable.of_nonneg_of_le (fun p => by split <;> positivity)
        (fun p => by split <;> simp) hs
    have h2 : Summable (fun p => if Family.nval p.1 ≤ pr.M then 0 else |x a p|) :=
      Summable.of_nonneg_of_le (fun p => by split <;> positivity)
        (fun p => by split <;> simp) hs
    rw [Xsp_norm]
    have e : ∀ p : (S.fam a).Node × Bool, |x a p| =
        (if Family.nval p.1 ≤ pr.M then |x a p| else 0) +
          if Family.nval p.1 ≤ pr.M then 0 else |x a p| := by
      intro p; split <;> ring
    rw [tsum_congr e, h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum (s := sa a) (fun p hp => by rw [if_neg (mt (hsale a p).mpr hp)])]
    exact Finset.sum_congr rfl (fun p hp => by rw [if_pos ((hsale a p).mp hp)])
  have htsum_le : ∀ (a : Fin m) (f : (S.fam a).Node × Bool → ℝ) (C : ℝ), (∀ p, 0 ≤ f p) →
      (∀ s : Finset ((S.fam a).Node × Bool), (∀ p ∈ s, (pr.M : ℝ) < Family.nval p.1) →
        ∑ p ∈ s, f p ≤ C) →
      ∑' p, (if Family.nval p.1 ≤ pr.M then 0 else f p) ≤ C := by
    intro a f C hf h
    have hC : 0 ≤ C := by simpa using h ∅ (by simp)
    refine Real.tsum_le_of_sum_le (fun p => by split <;> [exact le_rfl; exact hf p]) (fun s => ?_)
    have e : ∑ p ∈ s, (if Family.nval p.1 ≤ pr.M then 0 else f p) =
        ∑ p ∈ s.filter (fun p => (pr.M : ℝ) < Family.nval p.1), f p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : Family.nval p.1 ≤ pr.M
      · rw [if_pos hp, if_neg (not_lt.mpr hp)]
      · rw [if_neg hp, if_pos (not_le.mp hp)]
    rw [e]
    exact h _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hfull : ∀ (x : S.Unknown) (a : Fin m), ‖x a‖ ≤ ‖x‖ := fun x a => norm_le_pi_norm x a
  -- bijectivity
  have hT1 : ∀ (x : S.Unknown) (a : Fin m) (p : (S.fam a).Node × Bool),
      (((1 - S.L) x) a : (S.fam a).Node × Bool → ℝ) p = -Tp S x a p := by
    intro x a p
    have h : (1 - S.L) x = x - S.L x := rfl
    rw [h, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, L_coe]
    ring
  have hbijL : Function.Bijective S.L := by
    set Plin : S.Unknown →ₗ[ℝ] S.Unknown :=
      { toFun := trunc
        map_add' := fun x y => by
          funext a
          refine lp.ext (funext fun p => ?_)
          rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply, htr, htr, htr, Pi.add_apply, lp.coeFn_add,
            Pi.add_apply]
          split <;> ring
        map_smul' := fun c x => by
          funext a
          refine lp.ext (funext fun p => ?_)
          rw [RingHom.id_apply, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, htr, htr,
            Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          split <;> ring } with hPlin
    have hPle : ∀ x, ‖trunc x‖ ≤ 1 * ‖x‖ := by
      intro x
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun a => le_trans ?_ (hfull x a))
      rw [Xsp_norm, Xsp_norm]
      refine (Xsp_summable _).tsum_le_tsum (fun p => ?_) (Xsp_summable _)
      rw [htr]
      split <;> simp
    set Pc : S.Unknown →L[ℝ] S.Unknown := Plin.mkContinuous 1 hPle with hPc
    have hPcv : ∀ x, Pc x = trunc x := fun _ => rfl
    set Vlin : S.Unknown →ₗ[ℝ] S.Unknown :=
      { toFun := fun y => Ex (Me.symm (Rx y)) + (y - trunc y)
        map_add' := fun x y => by
          have hR : Rx (x + y) = Rx x + Rx y := by
            funext g
            show ((x + y) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
            rw [Pi.add_apply, lp.coeFn_add]; rfl
          have hE : ∀ u v, Ex (u + v) = Ex u + Ex v := fun u v => by
            funext a
            refine lp.ext (funext fun p => ?_)
            rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply, hExa, hExa, hExa,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun g _ => by split <;> simp)
          have hP : trunc (x + y) = trunc x + trunc y := Plin.map_add x y
          rw [hR, map_add, hE, hP]; abel
        map_smul' := fun c x => by
          have hR : Rx (c • x) = c • Rx x := by
            funext g
            show ((c • x) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
            rw [Pi.smul_apply, lp.coeFn_smul]; rfl
          have hE : ∀ u, Ex (c • u) = c • Ex u := fun u => by
            funext a
            refine lp.ext (funext fun p => ?_)
            rw [Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, hExa, hExa, smul_eq_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl (fun g _ => by split <;> simp)
          have hP : trunc (c • x) = c • trunc x := Plin.map_smul c x
          rw [RingHom.id_apply, hR, map_smul, hE, hP, smul_add, smul_sub] } with hVlin
    set Λ : ℝ := (m : ℝ) * L0 + 1 with hΛ
    have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
    have hsaRx : ∀ y : S.Unknown, ∑ g, |Rx y g| ≤ (m : ℝ) * ‖y‖ := by
      intro y
      have h := hblocksum (fun a p => y a p)
      rw [h]
      have h2 : ∀ a : Fin m, ∑ p ∈ sa a, |y a p| ≤ ‖y‖ := by
        intro a
        refine le_trans ?_ (hfull y a)
        rw [Xsp_norm]
        exact (Xsp_summable _).sum_le_tsum _ (fun _ _ => abs_nonneg _)
      refine (Finset.sum_le_sum (fun a _ => h2 a)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVle : ∀ y, ‖Vlin y‖ ≤ Λ * ‖y‖ := by
      intro y
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hΛ0 (norm_nonneg _))).mpr (fun a => ?_)
      set w := Me.symm (Rx y) with hw
      have hMw : Mlin w = Rx y := by rw [← hMe1, hw, LinearEquiv.apply_symm_apply]
      have hw1 : ∑ g, |w g| ≤ L0 * ((m : ℝ) * ‖y‖) := by
        refine (hinv' w).trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hsaRx y)) hL00)
        exact Finset.sum_congr rfl (fun g _ => by rw [← hMl, hMw])
      show ‖(Ex w + (y - trunc y)) a‖ ≤ _
      rw [Pi.add_apply]
      have h1 : ‖Ex w a‖ ≤ ∑ g, |w g| := by
        rw [hnorm]
        have h0 : ∑' p, (if Family.nval p.1 ≤ pr.M then 0 else |Ex w a p|) = 0 := by
          rw [tsum_congr (g := fun _ => (0 : ℝ)) (fun p => ?_), tsum_zero]
          split
          · rfl
          · rename_i h
            have : Ex w a p = 0 := by
              rw [hExa]
              refine Finset.sum_eq_zero (fun g _ => ?_)
              rw [if_neg]
              intro e
              apply h
              have := key_le P g
              rw [e] at this
              exact this
            rw [this, abs_zero]
        rw [h0, add_zero]
        have h2 := hblocksum (fun a p => Ex w a p)
        have h3 : ∑ g, |Ex w (key P g).1 (key P g).2| = ∑ g, |w g| :=
          Finset.sum_congr rfl (fun g _ => by rw [hExkey])
        rw [← h3, h2]
        exact Finset.single_le_sum (f := fun a => ∑ p ∈ sa a, |Ex w a p|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have h4 : ‖(y - trunc y) a‖ ≤ ‖y‖ := by
        refine le_trans ?_ (hfull y a)
        rw [Xsp_norm, Xsp_norm]
        refine (Xsp_summable _).tsum_le_tsum (fun p => ?_) (Xsp_summable _)
        rw [Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, htr]
        split <;> simp
      refine (norm_add_le _ _).trans ((add_le_add (h1.trans hw1) h4).trans (le_of_eq ?_))
      rw [hΛ]; ring
    set Vc : S.Unknown →L[ℝ] S.Unknown := Vlin.mkContinuous Λ hVle with hVc
    have hVcv : ∀ y, Vc y = Ex (Me.symm (Rx y)) + (y - trunc y) := fun _ => rfl
    have hRxadd : ∀ x y, Rx (x + y) = Rx x + Rx y := by
      intro x y; funext g
      show ((x + y) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
      rw [Pi.add_apply, lp.coeFn_add]; rfl
    have hRxsub : ∀ x y, Rx (x - y) = Rx x - Rx y := by
      intro x y; funext g
      show ((x - y) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
      rw [Pi.sub_apply, lp.coeFn_sub]; rfl
    have hExsub : ∀ u v, Ex (u - v) = Ex u - Ex v := fun u v => by
      funext a
      refine lp.ext (funext fun p => ?_)
      rw [Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, hExa, hExa, hExa, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun g _ => by split <;> simp)
    have hExadd : ∀ u v, Ex (u + v) = Ex u + Ex v := fun u v => by
      funext a
      refine lp.ext (funext fun p => ?_)
      rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply, hExa, hExa, hExa, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun g _ => by split <;> simp)
    have hPTP : ∀ w, trunc ((1 - S.L) (Ex w)) = Ex (w - Mlin w) := by
      intro w
      rw [← hER]
      congr 1
      have h : (1 - S.L) (Ex w) = Ex w - S.L (Ex w) := rfl
      rw [h, hRxsub, hRE]
      congr 1
      funext g
      rw [hMl, hMat]
    have hidem : ∀ x, trunc (trunc x) = trunc x := by
      intro x
      funext a
      refine lp.ext (funext fun p => ?_)
      rw [htr, htr]
      split <;> rfl
    have hV1 : ∀ x, Vc x - Pc ((1 - S.L) (Pc (Vc x))) = x := by
      intro x
      rw [hPcv, hPcv]
      set w := Me.symm (Rx x) with hw
      have hMw : Mlin w = Rx x := by rw [← hMe1, hw, LinearEquiv.apply_symm_apply]
      have hRV : Rx (Vc x) = w := by
        rw [hVcv, ← hw, hRxadd, hRE, hRxsub, hRtr, sub_self, add_zero]
      rw [← hER (Vc x), hRV, hPTP, hMw, hVcv, ← hw, hExsub, hER x]
      abel
    have hV2 : ∀ x, Vc (x - Pc ((1 - S.L) (Pc x))) = x := by
      intro x
      rw [hPcv, hPcv, ← hER x, hPTP, hVcv]
      set z := x - Ex (Rx x - Mlin (Rx x)) with hz
      have hRz : Rx z = Mlin (Rx x) := by
        rw [hz, hRxsub, hRE]; abel
      have htz : trunc z = Ex (Mlin (Rx x)) := by rw [← hER, hRz]
      have e : Me.symm (Mlin (Rx x)) = Rx x := by rw [← hMe1, LinearEquiv.symm_apply_apply]
      rw [hRz, e, htz, hz, hER, hExsub, hER]
      abel
    set δ' : ℝ := (m : ℝ) * δ with hδ'
    set κ' : ℝ := (m : ℝ) * κ with hκ'
    have hδle : ∀ x, ‖(1 - S.L) x - Pc ((1 - S.L) x)‖ ≤ δ' * ‖x‖ := by
      intro x
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun a => ?_)
      have hm1 : (1 : ℝ) ≤ m := by
        have h := a.2
        exact_mod_cast (show 1 ≤ m by omega)
      rw [hPcv, Pi.sub_apply, Xsp_norm]
      have e : ∀ p : (S.fam a).Node × Bool,
          |(((1 - S.L) x) a - trunc ((1 - S.L) x) a) p| =
            if Family.nval p.1 ≤ pr.M then 0 else |Tp S x a p| := by
        intro p
        rw [lp.coeFn_sub, Pi.sub_apply, htr, hT1]
        split
        · rw [sub_self, abs_zero]
        · rw [sub_zero, abs_neg]
      rw [tsum_congr e]
      refine htsum_le a _ _ (fun p => abs_nonneg _) (fun s hs => ?_)
      refine (hdela a x ‖x‖ (hfull x) s (fun p hp => (hs p hp).le)).trans ?_
      refine mul_le_mul_of_nonneg_right ((hdelle a).trans ?_) (norm_nonneg _)
      rw [hδ']
      exact le_mul_of_one_le_left hδ0 hm1
    have hκle : ‖1 - S.L‖ ≤ κ' := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun a => ?_)
      have hm1 : (1 : ℝ) ≤ m := by
        have h := a.2
        exact_mod_cast (show 1 ≤ m by omega)
      rw [Xsp_norm]
      refine Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (fun s => ?_)
      have e : ∑ p ∈ s, |(((1 - S.L) x) a) p| = ∑ p ∈ s, |Tp S x a p| :=
        Finset.sum_congr rfl (fun p _ => by rw [hT1, abs_neg])
      rw [e]
      refine (hkapa a x ‖x‖ (hfull x) s).trans ?_
      refine mul_le_mul_of_nonneg_right ((hkapsum a).trans ?_) (norm_nonneg _)
      rw [hκ']
      exact le_mul_of_one_le_left hκ0 hm1
    have hsmall : (1 + Λ * (1 + κ')) * δ' < 1 := by
      have h : ((unit.natAbs + (m * L0n + 1) * (unit.natAbs + m * kapn * unit.natAbs) : ℕ) : ℝ) *
          ((m * deln : ℕ) : ℝ) < ((unit.natAbs * unit.natAbs : ℕ) : ℝ) := by
        exact_mod_cast hbij
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hu] at h
      rw [← hL0, ← hκ] at h
      have e : (1 + Λ * (1 + κ')) * δ' * (2 ^ 128 * 2 ^ 128) =
          (2 ^ 128 + ((m : ℝ) * L0 + 1) * (2 ^ 128 + (m : ℝ) * κ * 2 ^ 128)) *
            ((m : ℝ) * (deln : ℝ)) := by
        rw [hΛ, hκ', hδ', hδ]
        field_simp
      have h2 : (1 + Λ * (1 + κ')) * δ' * (2 ^ 128 * 2 ^ 128) < 1 * (2 ^ 128 * 2 ^ 128) := by
        rw [e, one_mul]; exact h
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    exact S.bijective_of_finite_block Pc (fun x => hidem x)
      (fun x => le_trans (hPle x) (one_mul _).le)
      (fun x => by
        rw [hPcv]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun a => le_trans ?_ (hfull x a))
        rw [Xsp_norm, Xsp_norm]
        refine (Xsp_summable _).tsum_le_tsum (fun p => ?_) (Xsp_summable _)
        rw [Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, htr]
        split <;> simp)
      Vc hV1 hV2 hΛ0 (ContinuousLinearMap.opNorm_le_bound _ hΛ0 hVle) hδle
      (by positivity) hκle hsmall
  refine ⟨hbijL, fun x hx a0 => ?_, he⟩
  -- the residual
  set e : S.Unknown := x - P.xr with he_def
  set rs : S.Unknown := T.rhs - S.L P.xr with hrs
  have hLe : S.L e = rs := by rw [he_def, map_sub, hx, hrs]
  have hecoe : ∀ a p, (e a : (S.fam a).Node × Bool → ℝ) p + Tp S e a p = rs a p := by
    intro a p
    rw [← L_coe, hLe]
  have hres_bound : ∀ a : Fin m,
      (∑ p ∈ sa a, |rs a p|) * 2 ^ 128 ≤ ((fin a).1 : ℝ) ∧
      (∀ s : Finset ((S.fam a).Node × Bool), (∀ p ∈ s, (pr.M : ℝ) < Family.nval p.1) →
        (∑ p ∈ s, |rs a p|) * 2 ^ 128 ≤ (((fin a).2 + (tl a).2.2 : ℕ) : ℝ)) := by
    intro a
    rw [hfina a, htla a, hdata a]
    dsimp only
    set nd := (nodeList (aget pr.blks a) pr.M2).toArray with hnd
    set n1 := (nodeList (aget pr.blks a) pr.M).length with hn1
    have hndl : nd.size = nref pr a := by rw [hnd, List.size_toArray]; rfl
    have hrsp : ∀ p : (S.fam a).Node × Bool, (rs a : (S.fam a).Node × Bool → ℝ) p =
        -((P.xr a p) + S.jet a (fun s => (∑ b, S.coup a b *
              val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 0 s)) - tj a 0 s)
            (fun s => (∑ b, S.coup a b *
              val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 1 s)) - tj a 1 s) p) := by
      intro p
      have h1 : (rs a : (S.fam a).Node × Bool → ℝ) p =
          S.jet a (T.res a) (T.dres a) p - (P.xr a p + Tp S P.xr a p) := by
        rw [hrs, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, L_coe]
        rfl
      have h2 : Tp S P.xr a p = ∑ b, S.coup a b * S.jet a (S.Kser b (P.xr b))
          (S.dKser b (P.xr b)) p := rfl
      have h3 := S.jet_sub_sum a (T.t a) (T.t' a) S.Kfix S.dKfix (S.coup a) p
      have h4 : S.jet a (T.res a) (T.dres a) p = S.jet a (T.t a) (T.t' a) p
          - ∑ b, S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p := h3
      have hK : ∀ b s, val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 0 s) =
          S.Kfix b s + S.Kser b (P.xr b) s := by
        intro b s; rw [phi_kwave]; rfl
      have hdK : ∀ b s, val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 1 s) =
          S.dKfix b s + S.dKser b (P.xr b) s := by
        intro b s; rw [phi_dkwave]; rfl
      have hjet : S.jet a (fun s => (∑ b, S.coup a b *
              val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 0 s)) - tj a 0 s)
            (fun s => (∑ b, S.coup a b *
              val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) 1 s)) - tj a 1 s) p =
          (∑ b, S.coup a b * S.jet a (S.Kfix b) (S.dKfix b) p) +
          (∑ b, S.coup a b * S.jet a (S.Kser b (P.xr b)) (S.dKser b (P.xr b)) p) -
            S.jet a (T.t a) (T.t' a) p := by
        have hlin : ∀ (u0 u1 : Fin m → ℝ → ℝ) (t0 t1 : ℝ → ℝ),
            S.jet a (fun s => (∑ b, S.coup a b * u0 b s) - t0 s)
              (fun s => (∑ b, S.coup a b * u1 b s) - t1 s) p =
            (∑ b, S.coup a b * S.jet a (u0 b) (u1 b) p) - S.jet a t0 t1 p := by
          intro u0 u1 t0 t1
          unfold Blocks.jet
          split
          · have e1 : ∀ b, S.coup a b * ((u1 b (Family.nval p.1) -
                (S.fam a).gam (Family.nres p.1) * u0 b (Family.nval p.1)) /
                  (S.fam a).om (Family.nres p.1)) =
                (S.coup a b * u1 b (Family.nval p.1) - (S.fam a).gam (Family.nres p.1) *
                  (S.coup a b * u0 b (Family.nval p.1))) / (S.fam a).om (Family.nres p.1) :=
              fun b => by ring
            rw [Finset.sum_congr rfl (fun b _ => e1 b), ← Finset.sum_div, Finset.sum_sub_distrib,
              ← Finset.mul_sum]
            ring
          · have e1 : ∀ b, S.coup a b * (u0 b (Family.nval p.1) /
                (S.fam a).om (Family.nres p.1)) =
                (S.coup a b * u0 b (Family.nval p.1)) / (S.fam a).om (Family.nres p.1) :=
              fun b => by ring
            rw [Finset.sum_congr rfl (fun b _ => e1 b), ← Finset.sum_div]
            ring
        simp_rw [hK, hdK]
        rw [hlin]
        have hsplit : ∀ b, S.jet a (fun s => S.Kfix b s + S.Kser b (P.xr b) s)
              (fun s => S.dKfix b s + S.dKser b (P.xr b) s) p =
            S.jet a (S.Kfix b) (S.dKfix b) p +
              S.jet a (S.Kser b (P.xr b)) (S.dKser b (P.xr b)) p := by
          intro b
          unfold Blocks.jet
          split <;> ring
        have hT' : S.jet a (tj a 0) (tj a 1) p = S.jet a (T.t a) (T.t' a) p := by
          unfold Blocks.jet
          rw [(htj a p.1).1, (htj a p.1).2]
        rw [hT']
        congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun b _ => by rw [hsplit]; ring)
      rw [h1, h4, h2, hjet]
      ring
    -- the residual at the `i`-th reference node
    set vals : ℕ → ℕ := fun i =>
      let m2 := nd.getD i 0
      let cn := 2048 * m2
      let x := (omegaData (aget (mkEnv q pr).specs a)).getD (riOf (aget pr.blks a) m2)
        (RB.zero, RB.zero, 0, false)
      let terr := Tg.err a cn 128 2
      sumNat (fun j =>
        let h := ordDual pr (mkEnv q pr) Tg j a cn 128 2
        let L := aget (aget pr.lists j) a
        let e := aget L.ent (L.ent.size - nd.size + i)
        let r0 := e.c + aget h 0 * x.1
        let r1 := e.d + (RB.mulInt 32 (aget h 1) - x.2.1 * aget h 0) * x.1
        r0.absHi + r1.absHi) pr.lists.size + 64 * terr * x.2.2.1 with hvals
    have hfold : resFin q pr Tg a = (∑ i ∈ Finset.range n1 , vals i,
        ∑ i ∈ Finset.Ico n1 nd.size, vals i) := by
      have hn1le : n1 ≤ nd.size := by
        obtain ⟨l, hl⟩ := nodeList_le (aget pr.blks a) hMM
        rw [hn1, hnd, List.size_toArray, hl, List.length_append]
        exact Nat.le_add_right _ _
      have key : ∀ k, Nat.fold k (fun i _ acc =>
            if i < n1 then (acc.1 + vals i, acc.2) else (acc.1, acc.2 + vals i)) (0, 0) =
          (∑ i ∈ Finset.range (min k n1), vals i, ∑ i ∈ Finset.Ico n1 (max k n1), vals i) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.fold_succ, ih]
          split
          · rename_i h
            have e1 : min (k + 1) n1 = min k n1 + 1 := by omega
            have e2 : min k n1 = k := by omega
            have e3 : max (k + 1) n1 = max k n1 := by omega
            rw [e1, e2, e3, Finset.sum_range_succ]
          · rename_i h
            have e1 : min (k + 1) n1 = min k n1 := by omega
            have e2 : max k n1 = k := by omega
            have e3 : max (k + 1) n1 = k + 1 := by omega
            rw [e1, e2, e3, Finset.sum_Ico_succ_top (by omega)]
      have h := key nd.size
      have e1 : min nd.size n1 = n1 := by omega
      have e2 : max nd.size n1 = nd.size := by omega
      rw [e1, e2] at h
      exact h
    have hnode : ∀ i < nd.size, ∀ n : (S.fam a).Node,
        Family.nval n = (nd.getD i 0 : ℝ) / 2 →
        (|rs a (n, false)| + |rs a (n, true)|) * 2 ^ 128 ≤ (vals i : ℝ) := by
      intro i hi n hn
      have hi' : i < (nodeList (aget pr.blks a) pr.M2).length := by
        rw [hnd, List.size_toArray] at hi; exact hi
      have hm2 : nd.getD i 0 = (nodeList (aget pr.blks a) pr.M2)[i] := by
        rw [hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi',
          Option.getD_some]
      set m2 := nd.getD i 0 with hm2d
      have hm2mem : m2 ∈ nodeList (aget pr.blks a) pr.M2 := hm2 ▸ List.getElem_mem _
      have hm2le := (mem_nodeList.mp hm2mem).2.1
      have hres : riOf (aget pr.blks a) m2 = (Family.nres n).val := by
        obtain ⟨n', hn', hr'⟩ := exists_node (P.fam a) hm2mem
        have : n' = n := Family.nval_injective (by rw [hn', hn])
        rw [← this]; exact hr'.symm
      set cn := 2048 * m2 with hcn
      have hcn20 : cn < 2 ^ 20 := by rw [hcn]; omega
      have hncn : Family.nval n = (cn : ℝ) / 4096 := by
        rw [hn, hcn]; push_cast; ring
      have hlo128 : lo0 a ≤ cn - 128 := by
        have h1 := hT.lo0_le a
        have h2 : 1 ≤ m2 := (mem_nodeList.mp hm2mem).1
        omega
      obtain ⟨β0, hβ, herr⟩ := hT.jet a cn 128 2 (by norm_num) (by have := (mem_nodeList.mp hm2mem).1; omega) hlo128 hcn20
      have hρ : ((128 : ℕ) : ℝ) / 4096 = 1 / 32 := by norm_num
      set β : ℕ → ℕ → ℝ := fun j k => (32 : ℝ) ^ k * β0 j k with hβd
      set x := (omegaData (aget (mkEnv q pr).specs a)).getD (riOf (aget pr.blks a) m2)
        (RB.zero, RB.zero, 0, false) with hxd
      have hxom : x = om3 q pr a (Family.nres n) := by
        rw [hxd, spec_env P a, hres]; rfl
      obtain ⟨hiv, hga, hW2, hWm⟩ := node_omega P hom a n
      rw [← hxom] at hiv hga hW2
      set om := (S.fam a).om (Family.nres n) with hom_d
      set ga := (S.fam a).gam (Family.nres n) with hga_d
      have hom0 : 0 < om := (S.fam a).om_pos _
      set D : ℕ → ℕ → ℝ := fun j k => ∑ b, S.coup a b *
        (sval (S.fam b) (P.C j b) (P.sl j b) (phi true (S.θ b) (S.θ' b) k (Family.nval n))).re
        with hD
      have hHd : ∀ k, (∑ b, S.coup a b *
            val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) k (Family.nval n))) =
          ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * D j k := by
        intro k
        have h : ∀ b, val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) k (Family.nval n)) =
            ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * (sval (S.fam b) (P.C j b) (P.sl j b)
              (phi true (S.θ b) (S.θ' b) k (Family.nval n))).re :=
          fun b => P.ref b _ (continuous_phi true (S.θ_pos b) _ _ _)
        simp_rw [h, Finset.mul_sum, hD, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun b _ => by ring))
      have hord : ∀ j < pr.lists.size, ∀ k < 2,
          (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) k).Mem ((D j k - β j k) * (1 / 32) ^ k) := by
        intro j hj k hk
        unfold ordDual
        dsimp only
        rw [aget_memo _ hk]
        have eβ : (D j k - β j k) * (1 / 32) ^ k = D j k * (1 / 32) ^ k - β0 j k := by
          have h : (32 : ℝ) ^ k * (1 / 32) ^ k = 1 := by
            rw [← mul_pow]; norm_num
          rw [hβd]; dsimp only; rw [sub_mul, mul_right_comm, h, one_mul]
        rw [eβ]
        refine RB.mem_sub ?_ (hβ j hj k hk)
        rw [← Array.foldl_toList]
        have hfj := foldl_jet 2 (fun t : Term => !t.dual)
          (fun tm i => (RB.mulInt tm.c2 ((aget (expJet (aget (mkEnv q pr).specs tm.b)
              (aget (aget (mkEnv q pr).mu j) tm.b) tm.dual 0 cn 128 2) i).widen
            (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
              128))).divNat 2)
          (fun tm i => termV P tm j i (cn / 4096) ((128 : ℕ) / 4096)) (aget pr.terms a).toList
          (fun tm htm _ i hi => mem_ordTerm1 P a j hj cn 128 2 hcn20 tm htm i hi)
          (zeroJet 2) (fun _ => 0) (fun i hi => by
            unfold zeroJet; rw [aget_memo _ hi]; exact RB.mem_zero) k hk
        have efold : ∀ (l : List Term) (acc : Array RB), l.foldl (fun acc tm =>
              if tm.dual = true then
                memo 2 (fun i => aget acc i + (RB.mulInt tm.c2
                  ((aget (expJet (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).mu j) tm.b)
                    tm.dual 0 cn 128 2) i).widen
                  (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
                    128))).divNat 2)
              else acc) acc =
            l.foldl (fun acc tm =>
              if (!tm.dual) = true then acc
              else memo 2 (fun i => aget acc i + (RB.mulInt tm.c2
                  ((aget (expJet (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).mu j) tm.b)
                    tm.dual 0 cn 128 2) i).widen
                  (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
                    128))).divNat 2)) acc := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons t l ih =>
            intro acc
            rw [List.foldl_cons, List.foldl_cons, ih]
            cases t.dual <;> rfl
        rw [efold]
        refine cast (congrArg _ ?_) hfj
        rw [zero_add]
        have efil : (aget pr.terms a).toList.filter (fun x => !(!x.dual)) = duals a := by
          rw [hdet a, List.filter_cons_of_neg (by simp)]
          refine List.filter_eq_self.mpr (fun t ht => ?_)
          rw [(hdmem a t ht).1]; rfl
        rw [efil, hD]
        dsimp only
        have h2 := hdsum a (fun b => (sval (S.fam b) (P.C j b) (P.sl j b)
          (phi true (S.θ b) (S.θ' b) k (Family.nval n))).re * (1 / 32) ^ k)
        have e3 : ∑ b, S.coup a b * ((sval (S.fam b) (P.C j b) (P.sl j b)
              (phi true (S.θ b) (S.θ' b) k (Family.nval n))).re * (1 / 32) ^ k) =
            (∑ b, S.coup a b * (sval (S.fam b) (P.C j b) (P.sl j b)
              (phi true (S.θ b) (S.θ' b) k (Family.nval n))).re) * (1 / 32) ^ k := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun b _ => by ring)
        rw [e3] at h2
        rw [← h2]
        refine congrArg _ (List.map_congr_left (fun tm htm => ?_))
        unfold termV
        rw [(hdmem a tm htm).1, hρ, ← hncn]
      -- the reference entries
      have hent : ∀ j < pr.lists.size,
          (aget (aget (aget pr.lists j) a).ent ((aget (aget pr.lists j) a).ent.size - nd.size + i)).c.Mem
              (refC P j a i false) ∧
          (aget (aget (aget pr.lists j) a).ent ((aget (aget pr.lists j) a).ent.size - nd.size + i)).d.Mem
              (refC P j a i true) := by
        intro j hj
        have hL := (P.list j hj a).ent
        set L := aget (aget pr.lists j) a with hLd
        have hlen : L.ent.size = (P.sl j a).length := by
          rw [← Array.length_toList]; exact hL.length_eq
        have hle := hR.len j hj a
        rw [← hndl] at hle
        have hk : L.ent.size - nd.size + i < L.ent.size := by omega
        have hk' : L.ent.size - nd.size + i < (P.sl j a).length := hlen ▸ hk
        have h := hL.get (i := L.ent.size - nd.size + i) (by simpa using hk) hk'
        have e1 : aget L.ent (L.ent.size - nd.size + i) =
            L.ent.toList.get ⟨L.ent.size - nd.size + i, by simpa using hk⟩ := by
          unfold aget
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
          simp
        have e2 : (P.sl j a).getD ((P.sl j a).length - nref pr a + i) (0, 0, 0) =
            (P.sl j a).get ⟨L.ent.size - nd.size + i, hk'⟩ := by
          have : (P.sl j a).length - nref pr a + i = L.ent.size - nd.size + i := by
            rw [hlen, hndl]
          rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          rfl
        rw [e1]
        unfold refC
        dsimp only
        rw [e2]
        exact ⟨h.c, h.d⟩
      have hxr : ∀ γ, P.xr a (n, γ) =
          ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * refC P j a i γ := by
        intro γ
        refine hR.node a i (hndl ▸ hi) n ?_ γ
        rw [hn]
        congr 1
        rw [hm2d, hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          List.getD_eq_getElem?_getD]
      -- the two components
      set h0 : ℕ → ℝ := fun j => refC P j a i false + (D j 0 - β j 0) * om⁻¹ with hh0
      set h1 : ℕ → ℝ := fun j => refC P j a i true +
        ((D j 1 - β j 1) - ga * (D j 0 - β j 0)) * om⁻¹ with hh1
      set ε0 : ℝ := tj a 0 (Family.nval n) - ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j 0
        with hε0
      set ε1 : ℝ := tj a 1 (Family.nval n) - ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j 1
        with hε1
      have hε : ∀ k < 2, |tj a k (Family.nval n) -
          ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j k| * 2 ^ 128 ≤
            (32 : ℝ) ^ k * (Tg.err a cn 128 2 : ℝ) := by
        intro k hk
        have h := herr k hk
        rw [hρ, ← hncn] at h
        have h32 : (32 : ℝ) ^ k * (1 / 32) ^ k = 1 := by rw [← mul_pow]; norm_num
        have e : tj a k (Family.nval n) - ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j k =
            (32 : ℝ) ^ k * (tj a k (Family.nval n) * (1 / 32) ^ k -
              ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β0 j k) := by
          rw [mul_sub, Finset.mul_sum, mul_left_comm, h32, mul_one]
          congr 1
          exact Finset.sum_congr rfl (fun j _ => by rw [hβd]; ring)
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 ^ k), mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      have hr0 : (rs a : (S.fam a).Node × Bool → ℝ) (n, false) =
          -((∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h0 j) - ε0 * om⁻¹) := by
        rw [hrsp, hxr]
        have hj : ∀ u0 u1 : ℝ → ℝ, S.jet a u0 u1 (n, false) = u0 (Family.nval n) * om⁻¹ := by
          intro u0 u1
          rw [hom_d, ← div_eq_mul_inv]
          rfl
        rw [hj, hHd 0, hε0]
        have esum : ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h0 j =
            (∑ j ∈ Finset.range pr.lists.size, P.u ^ j * refC P j a i false) +
            ((∑ j ∈ Finset.range pr.lists.size, P.u ^ j * D j 0) -
              ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j 0) * om⁻¹ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by rw [hh0]; ring)
        rw [esum]
        ring
      have hr1 : (rs a : (S.fam a).Node × Bool → ℝ) (n, true) =
          -((∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h1 j) - (ε1 - ga * ε0) * om⁻¹) := by
        rw [hrsp, hxr]
        have hj : ∀ u0 u1 : ℝ → ℝ, S.jet a u0 u1 (n, true) =
            (u1 (Family.nval n) - ga * u0 (Family.nval n)) * om⁻¹ := by
          intro u0 u1
          rw [hom_d, hga_d, ← div_eq_mul_inv]
          rfl
        rw [hj, hHd 0, hHd 1, hε0, hε1]
        have esum : ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h1 j =
            (∑ j ∈ Finset.range pr.lists.size, P.u ^ j * refC P j a i true) +
            (((∑ j ∈ Finset.range pr.lists.size, P.u ^ j * D j 1) -
                ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j 1) -
              ga * ((∑ j ∈ Finset.range pr.lists.size, P.u ^ j * D j 0) -
                ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * β j 0)) * om⁻¹ := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by rw [hh1]; ring)
        rw [esum]
        ring
      have hmemh : ∀ j < pr.lists.size,
          |h0 j| * 2 ^ 128 ≤ (((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).c +
                aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0 * x.1).absHi : ℝ) ∧
          |h1 j| * 2 ^ 128 ≤ (((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).d +
                (RB.mulInt 32 (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 1) - x.2.1 *
                  aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0) * x.1).absHi : ℝ) := by
        intro j hj
        have m0 := hord j hj 0 (by norm_num)
        rw [pow_zero, mul_one] at m0
        have m1' := RB.mem_mulInt 32 (hord j hj 1 (by norm_num))
        have m1 : (RB.mulInt 32 (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 1)).Mem
            (D j 1 - β j 1) := by
          refine cast (congrArg _ ?_) m1'
          rw [pow_one]; push_cast; ring
        exact ⟨abs_le_absHi_nat (RB.mem_add (hent j hj).1 (RB.mem_mul m0 hiv)),
          abs_le_absHi_nat (RB.mem_add (hent j hj).2
            (RB.mem_mul (RB.mem_sub m1 (RB.mem_mul hga m0)) hiv))⟩
      have hsum : ∀ (h : ℕ → ℝ), |∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h j| ≤
          ∑ j ∈ Finset.range pr.lists.size, |h j| := by
        intro h
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) P.u_le)
      have herrs : (|ε0 * om⁻¹| + |(ε1 - ga * ε0) * om⁻¹|) * 2 ^ 128 ≤
          ((64 * Tg.err a cn 128 2 * x.2.2.1 : ℕ) : ℝ) := by
        have e0 := hε 0 (by norm_num)
        have e1 := hε 1 (by norm_num)
        rw [← hε0, pow_zero, one_mul] at e0
        rw [← hε1, pow_one] at e1
        set E : ℝ := (Tg.err a cn 128 2 : ℝ) with hE
        have hE0 : 0 ≤ E := Nat.cast_nonneg _
        have hoi : 0 ≤ om⁻¹ := inv_nonneg.mpr hom0.le
        have k0 : |ε0 * om⁻¹| * 2 ^ 128 ≤ E * om⁻¹ := by
          rw [abs_mul, abs_of_nonneg hoi, mul_right_comm]
          exact mul_le_mul_of_nonneg_right e0 hoi
        have k1 : |(ε1 - ga * ε0) * om⁻¹| * 2 ^ 128 ≤ E * ((32 + |ga|) * om⁻¹) := by
          rw [abs_mul, abs_of_nonneg hoi, mul_right_comm]
          have h2 : |ε1 - ga * ε0| * 2 ^ 128 ≤ E * (32 + |ga|) := by
            have h3 := abs_sub ε1 (ga * ε0)
            rw [abs_mul] at h3
            have h4 := mul_le_mul_of_nonneg_left e0 (abs_nonneg ga)
            calc |ε1 - ga * ε0| * 2 ^ 128 ≤ (|ε1| + |ga| * |ε0|) * 2 ^ 128 :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = |ε1| * 2 ^ 128 + |ga| * (|ε0| * 2 ^ 128) := by rw [add_mul, mul_assoc]
              _ ≤ 32 * E + |ga| * E := add_le_add e1 h4
              _ = E * (32 + |ga|) := by ring
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 hoi
        have k2 : om⁻¹ ≤ (x.2.2.1 : ℝ) ∧ (1 + |ga|) * om⁻¹ ≤ (x.2.2.1 : ℝ) := by
          have h2 : (1 + |ga|) * om⁻¹ ≤ (x.2.2.1 : ℝ) := by
            rw [← div_eq_mul_inv]; exact hW2
          refine ⟨le_trans ?_ h2, h2⟩
          exact le_mul_of_one_le_left hoi (le_add_of_nonneg_right (abs_nonneg _))
        rw [add_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hE]
        have k3 := mul_le_mul_of_nonneg_left k2.1 hE0
        have k4 := mul_le_mul_of_nonneg_left k2.2 hE0
        have k5 : (32 + |ga|) * om⁻¹ ≤ 32 * ((1 + |ga|) * om⁻¹) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg ga]) hoi
        have t0 : om⁻¹ ≤ 32 * (x.2.2.1 : ℝ) :=
          k2.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
        have t1 : (32 + |ga|) * om⁻¹ ≤ 32 * (x.2.2.1 : ℝ) :=
          k5.trans (mul_le_mul_of_nonneg_left k2.2 (by norm_num))
        have s0 : |ε0 * om⁻¹| * 2 ^ 128 ≤ E * (32 * (x.2.2.1 : ℝ)) :=
          k0.trans (mul_le_mul_of_nonneg_left t0 hE0)
        have s1 : |(ε1 - ga * ε0) * om⁻¹| * 2 ^ 128 ≤ E * (32 * (x.2.2.1 : ℝ)) :=
          k1.trans (mul_le_mul_of_nonneg_left t1 hE0)
        exact (add_le_add s0 s1).trans (le_of_eq (by ring))
      have hvi : (vals i : ℝ) = (∑ j ∈ Finset.range pr.lists.size,
          ((((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).c +
                aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0 * x.1).absHi : ℝ) +
            (((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).d +
                (RB.mulInt 32 (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 1) - x.2.1 *
                  aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0) * x.1).absHi : ℝ))) +
          ((64 * Tg.err a cn 128 2 * x.2.2.1 : ℕ) : ℝ) := by
        have e : vals i = sumNat (fun j =>
            ((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).c +
                aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0 * x.1).absHi +
            ((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).d +
                (RB.mulInt 32 (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 1) - x.2.1 *
                  aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0) * x.1).absHi) pr.lists.size
            + 64 * Tg.err a cn 128 2 * x.2.2.1 := rfl
        rw [e, Nat.cast_add, sumNat_eq, Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => Nat.cast_add _ _)
      rw [hr0, hr1, abs_neg, abs_neg, hvi]
      have t0 := abs_sub (∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h0 j) (ε0 * om⁻¹)
      have t1 := abs_sub (∑ j ∈ Finset.range pr.lists.size, P.u ^ j * h1 j) ((ε1 - ga * ε0) * om⁻¹)
      have t2 := add_le_add (t0.trans (add_le_add (hsum h0) le_rfl))
        (t1.trans (add_le_add (hsum h1) le_rfl))
      refine (mul_le_mul_of_nonneg_right t2 (by positivity)).trans ?_
      have t3 : ∑ j ∈ Finset.range pr.lists.size, (|h0 j| + |h1 j|) * 2 ^ 128 ≤
          ∑ j ∈ Finset.range pr.lists.size,
          ((((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).c +
                aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0 * x.1).absHi : ℝ) +
            (((aget (aget (aget pr.lists j) a).ent
              ((aget (aget pr.lists j) a).ent.size - nd.size + i)).d +
                (RB.mulInt 32 (aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 1) - x.2.1 *
                  aget (ordDual pr (mkEnv q pr) Tg j a cn 128 2) 0) * x.1).absHi : ℝ)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [add_mul]
        exact add_le_add (hmemh j (Finset.mem_range.mp hj)).1 (hmemh j (Finset.mem_range.mp hj)).2
      have t4 : (∑ j ∈ Finset.range pr.lists.size, |h0 j| + |ε0 * om⁻¹| +
            (∑ j ∈ Finset.range pr.lists.size, |h1 j| + |(ε1 - ga * ε0) * om⁻¹|)) * 2 ^ 128 =
          (∑ j ∈ Finset.range pr.lists.size, (|h0 j| + |h1 j|) * 2 ^ 128) +
            (|ε0 * om⁻¹| + |(ε1 - ga * ε0) * om⁻¹|) * 2 ^ 128 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]; ring
      rw [t4]
      exact add_le_add t3 herrs
    -- the nodes of the list
    have hnodes : ∀ (s : Finset ((S.fam a).Node × Bool)) (I : Finset ℕ),
        (∀ p ∈ s, ∃ i ∈ I, i < nd.size ∧ Family.nval p.1 = (nd.getD i 0 : ℝ) / 2) →
        (∑ p ∈ s, |rs a p|) * 2 ^ 128 ≤ ∑ i ∈ I, (vals i : ℝ) := by
      intro s I hs
      choose! idx hidx using hs
      have h1 := sum_pairs s (fun p => |rs a p|) (fun _ => abs_nonneg _)
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      rw [Finset.sum_mul]
      have h2 : ∀ n ∈ s.image Prod.fst, ∃ i ∈ I, i < nd.size ∧
          Family.nval n = (nd.getD i 0 : ℝ) / 2 := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        exact ⟨idx p, hidx p hp⟩
      choose! idn hidn using h2
      have hinj2 : Set.InjOn idn (s.image Prod.fst) := by
        intro u hu v hv h
        refine Family.nval_injective ?_
        rw [(hidn u hu).2.2, (hidn v hv).2.2, h]
      refine (Finset.sum_le_sum (g := fun n => (vals (idn n) : ℝ)) (fun n hn =>
        hnode _ (hidn n hn).2.1 n (hidn n hn).2.2)).trans ?_
      rw [← Finset.sum_image (f := fun i => (vals i : ℝ)) hinj2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact (hidn n hn).1
    have hidxM : ∀ (n : (S.fam a).Node), Family.nval n ≤ pr.M2 →
        ∃ i < nd.size, Family.nval n = (nd.getD i 0 : ℝ) / 2 ∧
          (Family.nval n ≤ pr.M → i < n1) := by
      intro n hn
      by_cases hM' : Family.nval n ≤ pr.M
      · obtain ⟨m2, hm2, e⟩ := node_mem (P.fam a) (P.blk a) pr.M n hM'
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hm2
        obtain ⟨l, hl⟩ := nodeList_le (aget pr.blks a) hMM
        have hi2 : i < (nodeList (aget pr.blks a) pr.M2).length := by
          rw [hl, List.length_append]; omega
        have hgd : nd.getD i 0 = m2 := by
          rw [hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hl,
            List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some, ei]
        refine ⟨i, by rw [hnd, List.size_toArray]; exact hi2, by rw [hgd, e], fun _ => hi⟩
      · obtain ⟨m2, hm2, e⟩ := node_mem (P.fam a) (P.blk a) pr.M2 n hn
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hm2
        have hgd : nd.getD i 0 = m2 := by
          rw [hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            List.getElem?_eq_getElem hi, Option.getD_some, ei]
        exact ⟨i, by rw [hnd, List.size_toArray]; exact hi, by rw [hgd, e],
          fun h => absurd h hM'⟩
    have hMMr : (pr.M : ℝ) ≤ pr.M2 := by exact_mod_cast hMM
    refine ⟨?_, fun s hs => ?_⟩
    · -- finite part
      rw [hfold]
      dsimp only
      rw [Nat.cast_sum]
      refine hnodes (sa a) (Finset.range n1) (fun p hp => ?_)
      have hle := (hsale a p).mp hp
      obtain ⟨i, hi, e, hin⟩ := hidxM p.1 (hle.trans hMMr)
      exact ⟨i, Finset.mem_range.mpr (hin hle), hi, e⟩
    · -- nodes beyond `M`
      set s1 := s.filter (fun p => Family.nval p.1 ≤ pr.M2) with hs1
      set s2 := s.filter (fun p => ¬ Family.nval p.1 ≤ pr.M2) with hs2
      have hsplit : ∑ p ∈ s, |rs a p| = ∑ p ∈ s1, |rs a p| + ∑ p ∈ s2, |rs a p| :=
        (Finset.sum_filter_add_sum_filter_not s _ _).symm
      have h1 : (∑ p ∈ s1, |rs a p|) * 2 ^ 128 ≤ ((resFin q pr Tg a).2 : ℝ) := by
        rw [hfold]
        dsimp only
        rw [Nat.cast_sum]
        refine hnodes s1 (Finset.Ico n1 nd.size) (fun p hp => ?_)
        obtain ⟨hps, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨i, hi, e, -⟩ := hidxM p.1 hle
        refine ⟨i, Finset.mem_Ico.mpr ⟨?_, hi⟩, hi, e⟩
        by_contra hcon
        have hcon' : i < n1 := not_le.mp hcon
        obtain ⟨l, hl⟩ := nodeList_le (aget pr.blks a) hMM
        have hmem : nd.getD i 0 ∈ nodeList (aget pr.blks a) pr.M := by
          have hgd : nd.getD i 0 = (nodeList (aget pr.blks a) pr.M)[i] := by
            rw [hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hl,
              List.getElem?_append_left hcon', List.getElem?_eq_getElem hcon', Option.getD_some]
          rw [hgd]; exact List.getElem_mem _
        have h2 := (mem_nodeList.mp hmem).2.1
        have h3 : ((nd.getD i 0 : ℕ) : ℝ) ≤ 2 * pr.M := by exact_mod_cast h2
        have h4 := hs p hps
        rw [e] at h4
        linarith
      have h2 : (∑ p ∈ s2, |rs a p|) * 2 ^ 128 ≤
          ((wMax (omegaData (mkSpec q (aget pr.blks a))) *
            (((duals a).map (fun tm => (fT tm * massT tm) >>> qM pr.M2 tm + 1)).sum
              + Tg.tail a pr.M2) : ℕ) : ℝ) := by
        set H : ℕ → ℝ → ℝ := fun k s => ∑ b, S.coup a b *
          val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) k s) with hH
        have hfar : ∀ p ∈ s2, (pr.M2 : ℝ) < Family.nval p.1 := fun p hp =>
          not_le.mp (Finset.mem_filter.mp hp).2
        have h3 := sum_pairs s2 (fun p => |rs a p|) (fun _ => abs_nonneg _)
        have h4 : ∀ n ∈ s2.image Prod.fst, |rs a (n, false)| + |rs a (n, true)| ≤
            W a * ((|H 0 (Family.nval n)| + |H 1 (Family.nval n)|) +
              (|tj a 0 (Family.nval n)| + |tj a 1 (Family.nval n)|)) := by
          intro n hn
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
          have hf := hfar p hp
          have hx0 : ∀ γ, P.xr a (p.1, γ) = 0 := fun γ => hR.zero a (p.1, γ) hf
          rw [hrsp (p.1, false), hrsp (p.1, true), hx0, hx0, zero_add, zero_add, abs_neg, abs_neg]
          obtain ⟨-, -, -, hw⟩ := node_omega P hom a p.1
          refine (jet_pair a _ _ p.1 hw).trans (mul_le_mul_of_nonneg_left ?_ (hW0 a))
          have k0 := abs_sub (H 0 (Family.nval p.1)) (tj a 0 (Family.nval p.1))
          have k1 := abs_sub (H 1 (Family.nval p.1)) (tj a 1 (Family.nval p.1))
          simp only [hH] at k0 k1 ⊢
          linarith
        -- the two sums over the far nodes
        have hNN : ∀ n ∈ s2.image Prod.fst, (pr.M2 : ℝ) < Family.nval n := by
          intro n hn
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
          exact hfar p hp
        have htgt : (∑ n ∈ s2.image Prod.fst,
            (|tj a 0 (Family.nval n)| + |tj a 1 (Family.nval n)|)) * 2 ^ 128 ≤
              (Tg.tail a pr.M2 : ℝ) := by
          have h2n : ∀ n : (S.fam a).Node, ∃ t : ℕ, Family.nval n = (t : ℝ) / 2 := by
            intro n
            obtain ⟨t, -, h⟩ := node_mem (P.fam a) (P.blk a) ⌈Family.nval n⌉₊ n (Nat.le_ceil _)
            exact ⟨t, h⟩
          choose t ht using h2n
          have hinj3 : Set.InjOn t (s2.image Prod.fst) := by
            intro u _ v _ h
            refine Family.nval_injective ?_
            rw [ht u, ht v, h]
          set l := ((s2.image Prod.fst).image t).toList with hl
          have h5 := htail a l (Finset.nodup_toList _) (fun k hk => by
            rw [hl, Finset.mem_toList] at hk
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            have h6 := hNN n hn
            rw [ht n] at h6
            have : ((2 * pr.M2 : ℕ) : ℝ) < (t n : ℝ) := by push_cast; linarith
            exact_mod_cast this)
          refine le_trans (le_of_eq ?_) h5
          rw [hl, Finset.sum_map_toList, Finset.sum_image hinj3]
          congr 1
          exact Finset.sum_congr rfl (fun n _ => by rw [ht n])
        have hker : (∑ n ∈ s2.image Prod.fst,
            (|H 0 (Family.nval n)| + |H 1 (Family.nval n)|)) * 2 ^ 128 ≤
            (((duals a).map (fun tm => (fT tm * massT tm) >>> qM pr.M2 tm + 1)).sum : ℝ) := by
          set G : Fin m → ℝ := fun b => (massT ⟨true, b, 0⟩ : ℝ) / 2 ^ 128 *
            (aget pr.blks b).wr true * (1 + 4 * (aget pr.blks b).zr true) with hG
          have hG0 : ∀ b, 0 ≤ G b := fun b => by rw [hG]; positivity
          have hHb : ∀ n : (S.fam a).Node, |H 0 (Family.nval n)| + |H 1 (Family.nval n)| ≤
              ∑ b, |S.coup a b| * (G b * Real.exp (-(π * gap (thR (aget pr.blks b))
                (thR' (aget pr.blks b)) (S.fam b).band * Family.nval n))) := by
            intro n
            have hs0 := (Family.nval_pos n).le
            have hb : ∀ b : Fin m, ∀ k ≤ 1,
                |val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) k (Family.nval n))| ≤
                  (massT ⟨true, b, 0⟩ : ℝ) / 2 ^ 128 * ((aget pr.blks b).wr true *
                    (π * (aget pr.blks b).zr true) ^ k * Real.exp (-(π * gap (thR (aget pr.blks b))
                      (thR' (aget pr.blks b)) (S.fam b).band * Family.nval n))) := by
              intro b k hk
              set B := aget pr.blks b with hB
              set E := Real.exp (-(π * gap (thR B) (thR' B) (S.fam b).band * Family.nval n)) with hE
              set A : ℝ := B.wr true * (π * B.zr true) ^ k * E with hA
              have hA0 : 0 ≤ A := by
                have := (Real.exp_pos (-(π * gap (thR B) (thR' B) (S.fam b).band *
                  Family.nval n))).le
                have := Real.pi_pos
                rw [hA, hE]; positivity
              have hsup : ∀ t, |t| ≤ (S.fam b).band →
                  ‖phi true (S.θ b) (S.θ' b) k (Family.nval n) t‖ ≤ A := by
                intro t ht
                have h := norm_phi_exp (P.fam b) (P.blk b) k hs0 ht
                rw [← P.th, ← P.th', ← hB] at h
                refine h.trans (le_of_eq ?_)
                have : (k.factorial : ℝ) = 1 := by interval_cases k <;> simp
                rw [this, div_one, hA, hE, ← P.th, ← P.th']
              have hS := specOk_env P b
              rw [← hB] at hS
              rw [P.ref b _ (continuous_phi true (S.θ_pos b) _ _ _)]
              have hmass : (massT ⟨true, b, 0⟩ : ℝ) = ∑ j ∈ Finset.range pr.lists.size,
                  (massBound (mkSpec q B) (aget (aget pr.lists j) b) : ℝ) := by
                rw [hmassT]
                dsimp only
                rw [sumNat_eq, Nat.cast_sum]
                exact Finset.sum_congr rfl (fun j hj => by
                  rw [mb_env P j (Finset.mem_range.mp hj) b, hB])
              rw [hmass, Finset.sum_div, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
              have hj' := Finset.mem_range.mp hj
              have h := norm_sval_le (P.fam b) (P.blk b) hS.stot (P.list j hj' b) hsup
              rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
              rw [abs_mul, abs_pow]
              exact (mul_le_of_le_one_left (abs_nonneg _)
                (pow_le_one₀ (abs_nonneg _) P.u_le)).trans (Complex.abs_re_le_norm _)
            have hk : ∀ k ≤ 1, |H k (Family.nval n)| ≤ ∑ b, |S.coup a b| *
                ((massT ⟨true, b, 0⟩ : ℝ) / 2 ^ 128 * ((aget pr.blks b).wr true *
                  (π * (aget pr.blks b).zr true) ^ k * Real.exp (-(π * gap (thR (aget pr.blks b))
                    (thR' (aget pr.blks b)) (S.fam b).band * Family.nval n)))) := by
              intro k hk
              rw [hH]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hb b k hk) (abs_nonneg _)
            refine (add_le_add (hk 0 zero_le_one) (hk 1 le_rfl)).trans ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun b _ => ?_)
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [hG, pow_zero, mul_one, pow_one]
            set E := Real.exp (-(π * gap (thR (aget pr.blks b)) (thR' (aget pr.blks b))
              (S.fam b).band * Family.nval n)) with hE
            have hE0 : 0 ≤ E := (Real.exp_pos _).le
            have hπ : π ≤ 4 := Real.pi_lt_four.le
            have h5 : 1 + π * ((aget pr.blks b).zr true : ℝ) ≤
                1 + 4 * ((aget pr.blks b).zr true : ℝ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg _))
            have h6 : 0 ≤ (massT ⟨true, b, 0⟩ : ℝ) / 2 ^ 128 * (aget pr.blks b).wr true * E := by
              positivity
            have h7 := mul_le_mul_of_nonneg_left h5 h6
            nlinarith [h7]
          -- sum over the nodes
          have hsumb : ∀ b : Fin m, ∑ n ∈ s2.image Prod.fst,
              Real.exp (-(π * gap (thR (aget pr.blks b)) (thR' (aget pr.blks b)) (S.fam b).band *
                Family.nval n)) ≤ ((aget pr.blks b).tsum : ℝ) *
                (2 ^ decayExp (aget pr.blks b) true (4096 * pr.M2))⁻¹ := by
            intro b
            set B := aget pr.blks b with hB
            have hg := gap_pos' (P.fam b) (P.blk b)
            rw [← hB] at hg
            set g := gap (thR B) (thR' B) (S.fam b).band with hgd
            set r := Real.exp (-(π * g / 2)) with hr
            have hr0 : 0 ≤ r := (Real.exp_pos _).le
            have hr1 : r < 1 := by
              rw [hr, Real.exp_lt_one_iff]
              have := Real.pi_pos
              exact neg_neg_of_pos (by positivity)
            have h2n : ∀ n : (S.fam a).Node, ∃ t : ℕ, Family.nval n = (t : ℝ) / 2 := by
              intro n
              obtain ⟨t, -, h⟩ := node_mem (P.fam a) (P.blk a) ⌈Family.nval n⌉₊ n (Nat.le_ceil _)
              exact ⟨t, h⟩
            choose t ht using h2n
            have hexp : ∀ n : (S.fam a).Node,
                Real.exp (-(π * g * Family.nval n)) = r ^ t n := by
              intro n
              rw [hr, ← Real.exp_nat_mul, ht n]
              congr 1; ring
            have hinj3 : Set.InjOn t (s2.image Prod.fst) := by
              intro u _ v _ h
              refine Family.nval_injective ?_
              rw [ht u, ht v, h]
            rw [Finset.sum_congr rfl (fun n _ => hexp n), ← Finset.sum_image hinj3]
            have h8 := sum_exp_half hr0 hr1 (2 * pr.M2) ((s2.image Prod.fst).image t)
              (fun k hk => by
                obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
                have h := hNN n hn
                rw [ht n] at h
                have : ((2 * pr.M2 : ℕ) : ℝ) ≤ (t n : ℝ) := by push_cast; linarith
                exact_mod_cast this)
            have h9 : r ^ (2 * pr.M2) = Real.exp (-(π * g * pr.M2)) := by
              rw [hr, ← Real.exp_nat_mul]
              congr 1; push_cast; ring
            have h10 := tsum_bound (P.fam b) (P.blk b)
            rw [← hB, ← hgd, ← hr] at h10
            have h11 := exp_le_decay (P.fam b) (P.blk b) pr.M2
            rw [← hB, ← hgd] at h11
            refine h8.trans ?_
            rw [h9, mul_comm]
            exact mul_le_mul h10 h11 (Real.exp_pos _).le (Nat.cast_nonneg _)
          set K : Fin m → ℝ := fun b => G b * (((aget pr.blks b).tsum : ℝ) *
            (2 ^ decayExp (aget pr.blks b) true (4096 * pr.M2))⁻¹) with hK
          have hK0 : ∀ b, 0 ≤ K b := fun b => by
            rw [hK]; exact mul_nonneg (hG0 b) (by positivity)
          have h12 : ∑ n ∈ s2.image Prod.fst, (|H 0 (Family.nval n)| + |H 1 (Family.nval n)|) ≤
              ∑ b, |S.coup a b| * K b := by
            refine (Finset.sum_le_sum (fun n _ => hHb n)).trans ?_
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun b _ => ?_)
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsumb b) (hG0 b))
              (abs_nonneg _)
          have h13 := coup_sum_le P a K hK0 (duals a) (hdet a)
          refine (mul_le_mul_of_nonneg_right (h12.trans h13) (by positivity)).trans ?_
          rw [hcast, ← List.sum_map_mul_right]
          refine hsumle _ _ _ (fun tm htm => ?_)
          have hb := (hdmem a tm htm).2
          have hsb : (mkSpec q (aget pr.blks tm.b)).blk = aget pr.blks tm.b :=
            (specOk_env P ⟨tm.b, hb⟩).blk
          unfold ext0
          rw [dif_pos hb, hK, hG]
          dsimp only
          have eq1 : qM pr.M2 tm = decayExp (aget pr.blks tm.b) true (4096 * pr.M2) := by
            rw [hqM]; dsimp only; rw [hsb]
          have emass : massT ⟨true, tm.b, 0⟩ = massT tm := rfl
          have ef : fT tm = tm.c2.natAbs * (aget pr.blks tm.b).wr true *
              (1 + 4 * (aget pr.blks tm.b).zr true) * (aget pr.blks tm.b).tsum := by
            rw [hfT]; dsimp only; rw [hsb]
          rw [eq1, emass]
          set k := decayExp (aget pr.blks tm.b) true (4096 * pr.M2) with hk
          have h14 := natDiv_bound (fT tm * massT tm) (2 ^ k) (by positivity)
          rw [Nat.cast_pow, Nat.cast_ofNat] at h14
          rw [Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_one]
          refine le_trans (le_of_eq ?_) h14
          rw [ef]
          push_cast
          field_simp
        have h15 : ∑ n ∈ s2.image Prod.fst, (|rs a (n, false)| + |rs a (n, true)|) ≤
            W a * ((∑ n ∈ s2.image Prod.fst,
                (|H 0 (Family.nval n)| + |H 1 (Family.nval n)|)) +
              ∑ n ∈ s2.image Prod.fst,
                (|tj a 0 (Family.nval n)| + |tj a 1 (Family.nval n)|)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_le_sum h4
        refine (mul_le_mul_of_nonneg_right (h3.trans h15) (by positivity)).trans ?_
        rw [Nat.cast_mul, Nat.cast_add, mul_assoc, add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hker htgt) (hW0 a)
      rw [hsplit, add_mul, Nat.cast_add]
      exact add_le_add h1 h2
  -- the estimate
  set ρF : ℝ := (rFn : ℝ) / 2 ^ 128 with hρF
  set ρT : ℝ := (rTn : ℝ) / 2 ^ 128 with hρT
  set tlx : Fin m → ℝ := fun a =>
    ∑' p, if Family.nval p.1 ≤ pr.M then 0 else |e a p| with htlx
  set TL : ℝ := ∑ a, tlx a with hTL
  set N1 : ℝ := ∑ a, ‖e a‖ with hN1
  set w := Rx e with hw
  have htlx0 : ∀ a, 0 ≤ tlx a := fun a => by
    rw [htlx]; exact tsum_nonneg (fun p => by split <;> positivity)
  have hTL0 : 0 ≤ TL := Finset.sum_nonneg (fun a _ => htlx0 a)
  have hN10 : 0 ≤ N1 := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hN1eq : N1 = ∑ g, |w g| + TL := by
    have h := hblocksum (fun a p => e a p)
    rw [hN1, hTL, show (∑ g, |w g|) = ∑ a, ∑ p ∈ sa a, |e a p| from h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hnorm e a)
  have heN : ∀ b, ‖e b‖ ≤ N1 := fun b =>
    Finset.single_le_sum (f := fun b => ‖e b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  set et : S.Unknown := e - trunc e with het
  have hetn : ∀ b, ‖et b‖ = tlx b := by
    intro b
    rw [Xsp_norm, htlx]
    refine tsum_congr (fun p => ?_)
    rw [het, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, htr]
    split
    · rw [sub_self, abs_zero]
    · rw [sub_zero]
  have hetTL : ∀ b, ‖et b‖ ≤ TL := fun b => by
    rw [hetn]
    exact Finset.single_le_sum (fun a _ => htlx0 a) (Finset.mem_univ b)
  -- the finite equations
  have hfin_eq : ∀ g, (∑ h, Mg P g h * w h) = Rx rs g - Tp S et (key P g).1 (key P g).2 := by
    intro g
    rw [hMat, hw, hER]
    have h0 : trunc e = e - et := by rw [het]; exact (sub_sub_cancel _ _).symm
    have h1 : S.L (trunc e) = S.L e - S.L et := by rw [h0, map_sub]
    rw [h1, hLe]
    have h2 : Rx (rs - S.L et) g = Rx rs g - Rx (S.L et) g := by
      show ((rs - S.L et) (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
      rw [Pi.sub_apply, lp.coeFn_sub]; rfl
    have h3 : Rx (S.L et) g = Tp S et (key P g).1 (key P g).2 := by
      show (S.L et (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = _
      rw [L_coe]
      have h4 : (et (key P g).1 : (S.fam (key P g).1).Node × Bool → ℝ) (key P g).2 = 0 := by
        rw [het, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, htr, if_pos (key_le P g), sub_self]
      rw [h4, zero_add]
    rw [h2, h3]
  have hsumF : ∑ a : Fin m, ((fin a).1 : ℝ) = (rFn : ℝ) := by
    rw [hrFn, sumNat_eq, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun a => ((fin a).1 : ℝ))]
  have hsumT : ∑ a : Fin m, (((fin a).2 + (tl a).2.2 : ℕ) : ℝ) = (rTn : ℝ) := by
    rw [hrTn, sumNat_eq, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun a => (((fin a).2 + (tl a).2.2 : ℕ) : ℝ))]
  have hsumK : ∑ a : Fin m, ((tl a).1 : ℝ) = κ := by
    rw [hκ, hkapn, sumNat_eq, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun a => ((tl a).1 : ℝ))]
  have hrsF : ∑ g, |Rx rs g| ≤ ρF := by
    rw [show (∑ g, |Rx rs g|) = ∑ a, ∑ p ∈ sa a, |rs a p| from hblocksum (fun a p => rs a p)]
    rw [hρF, ← hsumF, Finset.sum_div]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [le_div_iff₀ (by positivity)]
    exact (hres_bound a).1
  have hTpF : ∑ g, |Tp S et (key P g).1 (key P g).2| ≤ κ * TL := by
    rw [show (∑ g, |Tp S et (key P g).1 (key P g).2|) = ∑ a, ∑ p ∈ sa a, |Tp S et a p| from
      hblocksum (fun a p => Tp S et a p)]
    rw [← hsumK, Finset.sum_mul]
    exact Finset.sum_le_sum (fun a _ => hkapa a et TL hetTL (sa a))
  have hwle : ∑ g, |w g| ≤ L0 * (ρF + κ * TL) := by
    refine (hinv' w).trans (mul_le_mul_of_nonneg_left ?_ hL00)
    refine (Finset.sum_le_sum (g := fun g => |Rx rs g| + |Tp S et (key P g).1 (key P g).2|)
      (fun g _ => by rw [hfin_eq]; exact abs_sub _ _)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add hrsF hTpF
  have hTLle : TL ≤ ρT + δ * N1 := by
    have h : ∀ a : Fin m, tlx a ≤ (((fin a).2 + (tl a).2.2 : ℕ) : ℝ) / 2 ^ 128 +
        ((tl a).2.1 : ℝ) / 2 ^ 128 * N1 := by
      intro a
      rw [htlx]
      refine htsum_le a _ _ (fun p => abs_nonneg _) (fun s hs => ?_)
      have h1 : ∑ p ∈ s, |e a p| ≤ ∑ p ∈ s, |rs a p| + ∑ p ∈ s, |Tp S e a p| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun p _ => ?_)
        have h2 : (e a : (S.fam a).Node × Bool → ℝ) p = rs a p - Tp S e a p := by
          rw [← hecoe]; ring
        rw [h2]; exact abs_sub _ _
      refine h1.trans (add_le_add ?_ (hdela a e N1 heN s (fun p hp => (hs p hp).le)))
      rw [le_div_iff₀ (by positivity)]
      exact (hres_bound a).2 s hs
    refine (Finset.sum_le_sum (fun a _ => h a)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hsumT, ← Finset.sum_mul, hdelsum]
  have hhalf : (L0 * κ + 1) * δ ≤ 1 / 2 := by
    have h : ((2 * ((L0n * kapn + 1) * deln) : ℕ) : ℝ) ≤ (unit.natAbs : ℝ) := by
      exact_mod_cast hdel
    rw [hu] at h
    push_cast at h
    rw [← hL0, ← hκ] at h
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hfinal : 2 * (L0 * ρF + (L0 * κ + 1) * ρT) ≤ (2 ^ pr.etaE)⁻¹ := by
    have h : ((2 * (L0n * rFn + (L0n * kapn + 1) * rTn) : ℕ) : ℝ) ≤
        ((2 ^ (128 - pr.etaE) : ℕ) : ℝ) := by
      exact_mod_cast hres
    push_cast at h
    rw [← hL0, ← hκ, pow_sub₀ (2 : ℝ) two_ne_zero he] at h
    rw [hρF, hρT, ← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ 128 by positivity),
      mul_comm ((2 : ℝ) ^ pr.etaE)⁻¹]
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hN1le : N1 ≤ (2 ^ pr.etaE)⁻¹ := by
    refine le_trans ?_ hfinal
    have h1 : N1 ≤ L0 * ρF + (L0 * κ + 1) * TL := by
      rw [hN1eq]
      have := add_le_add hwle (le_refl TL)
      refine this.trans (le_of_eq ?_)
      ring
    have h2 : (L0 * κ + 1) * TL ≤ (L0 * κ + 1) * ρT + (L0 * κ + 1) * δ * N1 := by
      have := mul_le_mul_of_nonneg_left hTLle
        (show 0 ≤ L0 * κ + 1 by positivity)
      refine this.trans (le_of_eq ?_)
      ring
    have h3 : (L0 * κ + 1) * δ * N1 ≤ 1 / 2 * N1 := mul_le_mul_of_nonneg_right hhalf hN10
    linarith
  exact (heN a0).trans hN1le

end SQC
