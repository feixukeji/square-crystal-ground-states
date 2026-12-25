import SQ.Num.Assemble

/-!
# Invertibility of the system and the distance of the reference from the solution
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-! ### The off diagonal part -/

/-- `∑_b c_ab S_ab x_b` -/
noncomputable def Tp (S : Blocks m) (x : S.Unknown) (a : Fin m) (p : (S.fam a).Node × Bool) : ℝ :=
  ∑ b, S.coup a b * (S.Sop a b (x b) : (S.fam a).Node × Bool → ℝ) p

lemma L_coe (x : S.Unknown) (a : Fin m) (p : (S.fam a).Node × Bool) :
    (S.L x a : (S.fam a).Node × Bool → ℝ) p = x a p + Tp S x a p := by
  rw [S.L_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

lemma Sop_apply (a b : Fin m) (x : (S.fam b).Xsp) (p : (S.fam a).Node × Bool) :
    (S.Sop a b x : (S.fam a).Node × Bool → ℝ) p = S.jet a (S.Kser b x) (S.dKser b x) p := rfl

/-- `ω`, `γ` and the weight of the node of a block -/
noncomputable def om3 (q : Quad) (pr : Prob) (a ri : ℕ) : RB × RB × ℕ × Bool :=
  (omegaData (mkSpec q (aget pr.blks a))).getD ri (RB.zero, RB.zero, 0, false)

lemma wMax_le (o : Array (RB × RB × ℕ × Bool)) {i : ℕ} (hi : i < o.size) :
    (o.getD i (RB.zero, RB.zero, 0, false)).2.2.1 ≤ wMax o := by
  unfold wMax
  rw [← Array.foldl_toList]
  have key : ∀ (l : List (RB × RB × ℕ × Bool)) (a : ℕ),
      a ≤ l.foldl (fun m x => max m x.2.2.1) a ∧
      ∀ x ∈ l, x.2.2.1 ≤ l.foldl (fun m x => max m x.2.2.1) a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, by simp⟩
    | cons y l ih =>
      intro a
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max a y.2.2.1)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  have hm : o.getD i (RB.zero, RB.zero, 0, false) ∈ o.toList := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  exact (key o.toList 0).2 _ hm

lemma omega_size (q : Quad) (B : Blk) : (omegaData (mkSpec q B)).size = B.k := by
  unfold omegaData memo
  dsimp only
  rw [Array.size_ofFn]
  rfl

/-- the bounds for `ω`, `γ` at a node -/
lemma node_omega (P : Setup pr q S)
    (hom : ∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList, x.2.2.2 = true)
    (a : Fin m) (n : (S.fam a).Node) :
    (om3 q pr a (Family.nres n)).1.Mem ((S.fam a).om (Family.nres n))⁻¹ ∧
    (om3 q pr a (Family.nres n)).2.1.Mem ((S.fam a).gam (Family.nres n)) ∧
    (1 + |(S.fam a).gam (Family.nres n)|) / (S.fam a).om (Family.nres n) ≤
      ((om3 q pr a (Family.nres n)).2.2.1 : ℝ) ∧
    (1 + |(S.fam a).gam (Family.nres n)|) / (S.fam a).om (Family.nres n) ≤
      (wMax (omegaData (mkSpec q (aget pr.blks a))) : ℝ) := by
  have hlt : (Family.nres n).val < (omegaData (mkSpec q (aget pr.blks a))).size := by
    rw [omega_size, ← (P.fam a).k_eq]
    exact (Family.nres n).2
  have hpos : ((omegaData (mkSpec q (aget pr.blks a))).getD (Family.nres n).val
      (RB.zero, RB.zero, 0, false)).2.2.2 = true := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    exact hom a _ (Array.getElem_mem_toList hlt)
  obtain ⟨h1, h2, h3⟩ := mem_omegaData (P.fam a) (P.blk a) P.quad (P.den a) (Family.nres n) hpos
  refine ⟨h1, h2, h3, h3.trans ?_⟩
  exact_mod_cast wMax_le _ hlt

/-! ### Decay of the kernel part -/

/-- `20 stot · wr · (1+4Z) · tsum` -/
noncomputable def Gb (q : Quad) (pr : Prob) (b : ℕ) : ℝ :=
  20 * (mkSpec q (aget pr.blks b)).stot * (aget pr.blks b).wr true *
    (1 + 4 * (aget pr.blks b).zr true) * (aget pr.blks b).tsum

lemma Gb_nonneg (b : ℕ) : 0 ≤ Gb q pr b := by unfold Gb; positivity

lemma ser_bounds (P : Setup pr q S) (b : Fin m) (x : (S.fam b).Xsp) {s : ℝ} (hs : 0 ≤ s) :
    |S.Kser b x s| + |S.dKser b x s| ≤
      20 * (mkSpec q (aget pr.blks b)).stot * (aget pr.blks b).wr true *
        (1 + 4 * (aget pr.blks b).zr true) * ‖x‖ *
        Real.exp (-(π * gap (thR (aget pr.blks b)) (thR' (aget pr.blks b)) (S.fam b).band * s)) := by
  set B := aget pr.blks b with hB
  set E := Real.exp (-(π * gap (thR B) (thR' B) (S.fam b).band * s)) with hE
  have hS := specOk_env P b
  rw [← hB] at hS
  have hb := (band_lt_one (P.fam b) (P.blk b)).le
  have h : ∀ i : ℕ, i ≤ 1 → |((serSpec x).app (phi true (S.θ b) (S.θ' b) i s)).re| ≤
      20 * (mkSpec q B).stot * (B.wr true * (π * B.zr true) ^ i * E) * ‖x‖ := by
    intro i hi
    refine (Complex.abs_re_le_norm _).trans (norm_serSpec_le x (fun t ht => ?_) hb hS.stot)
    have h := norm_phi_exp (P.fam b) (P.blk b) i hs ht
    rw [← P.th, ← P.th', ← hB] at h
    refine h.trans (le_of_eq ?_)
    have : (i.factorial : ℝ) = 1 := by interval_cases i <;> simp
    rw [this, div_one, hE, ← P.th, ← P.th']
  have h0 := h 0 zero_le_one
  have h1 := h 1 le_rfl
  rw [phi_kwave] at h0
  rw [phi_dkwave] at h1
  refine (add_le_add h0 h1).trans ?_
  rw [pow_zero, mul_one, pow_one]
  have hπ : π ≤ 4 := Real.pi_lt_four.le
  have h2 : 1 + π * B.zr true ≤ 1 + 4 * B.zr true :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg _))
  have h3 : 0 ≤ 20 * ((mkSpec q B).stot : ℝ) * B.wr true * ‖x‖ * E := by
    have := (Real.exp_pos (-(π * gap (thR B) (thR' B) (S.fam b).band * s))).le
    rw [← hE] at this
    positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_))
  · ring
  · ring

/-- `(|jet₀| + |jet₁|)` of two functions -/
lemma jet_pair (a : Fin m) (u0 u1 : ℝ → ℝ) (n : (S.fam a).Node) {W : ℝ}
    (hW : (1 + |(S.fam a).gam (Family.nres n)|) / (S.fam a).om (Family.nres n) ≤ W) :
    |S.jet a u0 u1 (n, false)| + |S.jet a u0 u1 (n, true)| ≤
      W * (|u0 (Family.nval n)| + |u1 (Family.nval n)|) := by
  have h := jet_le (u0 := u0 (Family.nval n)) (u1 := u1 (Family.nval n))
    ((S.fam a).om_pos (Family.nres n)) hW
  simpa [Blocks.jet] using h

lemma sum_pairs {F : Family} (s : Finset (F.Node × Bool)) (f : F.Node × Bool → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ s, f p ≤ ∑ n ∈ s.image Prod.fst, (f (n, false) + f (n, true)) := by
  have h1 : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 (fun p _ _ => hf p)).trans (le_of_eq ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Fintype.sum_bool, add_comm]

/-- the sum of `|S_ab x|` over coordinates with nodes `≥ c` -/
lemma Sop_sum_le (P : Setup pr q S)
    (hom : ∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList, x.2.2.2 = true)
    (a b : Fin m) (x : (S.fam b).Xsp) (c : ℕ) (s : Finset ((S.fam a).Node × Bool))
    (hs : ∀ p ∈ s, (c : ℝ) ≤ Family.nval p.1) :
    ∑ p ∈ s, |(S.Sop a b x : (S.fam a).Node × Bool → ℝ) p| ≤
      wMax (omegaData (mkSpec q (aget pr.blks a))) * Gb q pr b *
        (2 ^ decayExp (aget pr.blks b) true (4096 * c))⁻¹ * ‖x‖ := by
  set W : ℝ := (wMax (omegaData (mkSpec q (aget pr.blks a))) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  set B := aget pr.blks b with hB
  have hbandb : (S.fam b).band = (S.fam b).band := rfl
  have h1 := sum_pairs s (fun p => |(S.Sop a b x : (S.fam a).Node × Bool → ℝ) p|)
    (fun p => abs_nonneg _)
  refine h1.trans ?_
  set A : ℝ := W * (20 * (mkSpec q B).stot * B.wr true * (1 + 4 * B.zr true) * ‖x‖) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  -- the decay of the kernel of block `b` is measured with the nodes of block `a`
  have hnode : ∀ n ∈ s.image Prod.fst, (c : ℝ) ≤ Family.nval n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact hs p hp
  have hpt : ∀ n ∈ s.image Prod.fst,
      |(S.Sop a b x : (S.fam a).Node × Bool → ℝ) (n, false)| +
        |(S.Sop a b x : (S.fam a).Node × Bool → ℝ) (n, true)| ≤
      A * Real.exp (-(π * gap (thR B) (thR' B) (S.fam b).band * Family.nval n)) := by
    intro n _
    rw [Sop_apply, Sop_apply]
    obtain ⟨-, -, -, hw⟩ := node_omega P hom a n
    refine (jet_pair a _ _ n hw).trans ?_
    have h := ser_bounds P b x (Family.nval_pos n).le
    rw [← hB] at h
    refine (mul_le_mul_of_nonneg_left h hW0).trans (le_of_eq ?_)
    rw [hA]; ring
  -- sum over the half integers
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
  have hexp : ∀ n : (S.fam a).Node, Real.exp (-(π * g * Family.nval n)) = r ^ t n := by
    intro n
    rw [hr, ← Real.exp_nat_mul, ht n]
    congr 1; ring
  have hinj : Set.InjOn t (s.image Prod.fst) := by
    intro u _ v _ h
    refine Family.nval_injective ?_
    rw [ht u, ht v, h]
  have h3 := sum_exp_half hr0 hr1 (2 * c) ((s.image Prod.fst).image t) (fun k hk => by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have h := hnode n hn
    rw [ht n] at h
    have : ((2 * c : ℕ) : ℝ) ≤ (t n : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have h4 : r ^ (2 * c) = Real.exp (-(π * g * c)) := by
    rw [hr, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h5 := tsum_bound (P.fam b) (P.blk b)
  rw [← hB, ← hgd, ← hr] at h5
  have h6 := exp_le_decay (P.fam b) (P.blk b) c
  rw [← hB, ← hgd] at h6
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have h7 : ∑ n ∈ s.image Prod.fst, Real.exp (-(π * g * Family.nval n)) ≤
      (B.tsum : ℝ) * (2 ^ decayExp B true (4096 * c))⁻¹ := by
    rw [Finset.sum_congr rfl (fun n _ => hexp n), ← Finset.sum_image hinj]
    refine h3.trans ?_
    rw [h4, mul_comm]
    exact mul_le_mul h5 h6 (Real.exp_pos _).le (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h7 hA0).trans (le_of_eq ?_)
  unfold Gb
  rw [hA, ← hB]
  ring

/-- the duals of row `a` bound the coupling weights -/
lemma coup_sum_le (P : Setup pr q S) (a : Fin m) (G : Fin m → ℝ) (hG : ∀ b, 0 ≤ G b) :
    ∀ duals : List Term, (aget pr.terms a).toList = ⟨false, a, 2⟩ :: duals →
      ∑ b, |S.coup a b| * G b ≤ (duals.map (fun tm => (tm.c2.natAbs : ℝ) * ext0 G tm.b)).sum := by
  intro duals et
  obtain ⟨duals', et', hd, hnd, hsum⟩ := P.terms a
  have e : duals' = duals := by
    rw [et] at et'
    exact (List.cons.inj et').2.symm
  subst e
  have h1 : ∀ b : Fin m, |S.coup a b| ≤
      (duals'.map (fun tm => if tm.b = (b : ℕ) then (tm.c2.natAbs : ℝ) else 0)).sum := by
    intro b
    have h := hsum (fun c => if c = b then 1 else 0)
    have hr : ∑ c, S.coup a c * (if c = b then (1 : ℝ) else 0) = S.coup a b := by simp
    rw [hr] at h
    rw [← h]
    refine (List.le_sum_of_subadditive abs (le_of_eq abs_zero) abs_add_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum (fun tm htm => ?_)
    have hb := (hd tm htm).2
    have hext : ext0 (fun c : Fin m => if c = b then (1 : ℝ) else 0) tm.b =
        if tm.b = (b : ℕ) then 1 else 0 := by
      unfold ext0; rw [dif_pos hb]; simp [Fin.ext_iff]
    simp only [Function.comp_apply]
    rw [hext]
    split
    · rw [mul_one, abs_div, abs_two, Nat.cast_natAbs, Int.cast_abs]
      exact div_le_self (abs_nonneg _) one_le_two
    · rw [mul_zero, abs_zero]
  have h2 : ∑ b, |S.coup a b| * G b ≤
      ∑ b : Fin m, (duals'.map (fun tm => if tm.b = (b : ℕ) then (tm.c2.natAbs : ℝ) else 0)).sum
        * G b :=
    Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (h1 b) (hG b))
  refine h2.trans (le_of_eq ?_)
  have key : ∀ l : List Term, (∀ tm ∈ l, tm.b < m) →
      ∑ b : Fin m, (l.map (fun tm => if tm.b = (b : ℕ) then (tm.c2.natAbs : ℝ) else 0)).sum * G b
        = (l.map (fun tm => (tm.c2.natAbs : ℝ) * ext0 G tm.b)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro hl
      have ht := hl t (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [Finset.sum_add_distrib, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      congr 1
      have e : ∀ b : Fin m, (if t.b = (b : ℕ) then (t.c2.natAbs : ℝ) else 0) * G b =
          if (⟨t.b, ht⟩ : Fin m) = b then (t.c2.natAbs : ℝ) * G b else 0 := by
        intro b
        simp only [Fin.ext_iff, ite_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_ite_eq]
      unfold ext0
      rw [if_pos (Finset.mem_univ _), dif_pos ht]
  exact key duals' (fun tm htm => (hd tm htm).2)

/-- `∑_{p : node ≥ c} |(∑_b c_ab S_ab x_b) p|` -/
lemma Tp_sum_le (P : Setup pr q S)
    (hom : ∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList, x.2.2.2 = true)
    (x : S.Unknown) {X : ℝ} (hX : ∀ b, ‖x b‖ ≤ X) (a : Fin m) (c : ℕ)
    (duals : List Term) (et : (aget pr.terms a).toList = ⟨false, a, 2⟩ :: duals)
    (s : Finset ((S.fam a).Node × Bool)) (hs : ∀ p ∈ s, (c : ℝ) ≤ Family.nval p.1) :
    ∑ p ∈ s, |Tp S x a p| ≤ wMax (omegaData (mkSpec q (aget pr.blks a))) *
      (duals.map (fun tm => (tm.c2.natAbs : ℝ) * (Gb q pr tm.b *
        (2 ^ decayExp (aget pr.blks tm.b) true (4096 * c))⁻¹))).sum * X := by
  set W : ℝ := (wMax (omegaData (mkSpec q (aget pr.blks a))) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  set G : Fin m → ℝ := fun b => Gb q pr b *
    (2 ^ decayExp (aget pr.blks b) true (4096 * c))⁻¹ with hG
  have hG0 : ∀ b, 0 ≤ G b := fun b => by
    rw [hG]; exact mul_nonneg (Gb_nonneg _) (by positivity)
  rcases isEmpty_or_nonempty (Fin m) with h | ⟨⟨b0⟩⟩
  · exact (h.false a).elim
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX b0)
  have h1 : ∑ p ∈ s, |Tp S x a p| ≤ ∑ b, |S.coup a b| * (W * G b * X) := by
    have h2 : ∑ p ∈ s, |Tp S x a p| ≤
        ∑ p ∈ s, ∑ b, |S.coup a b| * |(S.Sop a b (x b) : (S.fam a).Node × Bool → ℝ) p| := by
      refine Finset.sum_le_sum (fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl (fun b _ => abs_mul _ _))))
    refine h2.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Sop_sum_le P hom a b (x b) c s hs).trans ?_
    have e : W * Gb q pr b * (2 ^ decayExp (aget pr.blks b) true (4096 * c))⁻¹ * ‖x b‖ =
        W * G b * ‖x b‖ := by rw [hG]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hX b) (mul_nonneg hW0 (hG0 b))
  refine h1.trans ?_
  have h3 := coup_sum_le P a G hG0 duals et
  have e : ∑ b, |S.coup a b| * (W * G b * X) = W * (∑ b, |S.coup a b| * G b) * X := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3.trans (le_of_eq ?_)) hW0) hX0
  refine congrArg _ (List.map_congr_left (fun tm htm => ?_))
  obtain ⟨duals', et', hd, -, -⟩ := P.terms a
  have e' : duals' = duals := by
    rw [et] at et'
    exact (List.cons.inj et').2.symm
  have hb := (hd tm (e' ▸ htm)).2
  unfold ext0
  rw [dif_pos hb]

end SQC
