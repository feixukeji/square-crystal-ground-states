import SQ.Num.Jet

/-!
# Semantics of a problem; soundness of `fJet`, `fRem` and of the cell checkers
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

/-! ### The semantic problem -/

variable {m : ℕ}

/-- `G` extended to all indices -/
def ext0 (G : Fin m → ℝ) (b : ℕ) : ℝ := if h : b < m then G ⟨b, h⟩ else 0

/-- The data of a problem `pr` refer to the blocks `S`, the reference solution `xr` and the
parameter `u`. -/
structure Setup (pr : Prob) (q : Quad) (S : Blocks m) where
  size : pr.blks.size = m
  quad : QuadOk q
  blk : ∀ a : Fin m, BlkOk (aget pr.blks a)
  fam : ∀ a : Fin m, FamOk (S.fam a) (aget pr.blks a)
  th : ∀ a, S.θ a = thR (aget pr.blks a)
  th' : ∀ a, S.θ' a = thR' (aget pr.blks a)
  den : ∀ a : Fin m, ∀ r < (mkSpec q (aget pr.blks a)).ntot,
    (den2 (aget pr.blks a) (aget (mkSpec q (aget pr.blks a)).t r)).pos = true
  terms : ∀ a : Fin m, ∃ duals : List Term,
    (aget pr.terms a).toList = ⟨false, a, 2⟩ :: duals ∧
    (∀ tm ∈ duals, tm.dual = true ∧ tm.b < m) ∧
    (duals.map (·.b)).Nodup ∧
    ∀ G : Fin m → ℝ, (duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 G tm.b)).sum =
      ∑ b, S.coup a b * G b
  sgn : ∀ a : Fin m, pr.sgn.getD a 1 = 1 ∨ pr.sgn.getD a 1 = -1
  J_pos : 0 < pr.lists.size
  C : ℕ → Fin m → ℝ
  sl : ℕ → Fin m → List SEnt
  list : ∀ j < pr.lists.size, ∀ a : Fin m,
    ListOk (S.fam a) (aget (aget pr.lists j) a) (C j a) (sl j a)
  xr : S.Unknown
  u : ℝ
  u_le : |u| ≤ 1
  ref : ∀ (a : Fin m) (Φ : ℝ → ℂ), Continuous Φ → val (S.free a) (xr a) Φ =
    ∑ j ∈ Finset.range pr.lists.size, u ^ j * (sval (S.fam a) (C j a) (sl j a) Φ).re

/-- the target and its enclosures -/
structure TgtOk (pr : Prob) (m : ℕ) (T : Tgt) (tj : Fin m → ℕ → ℝ → ℝ) (u : ℝ)
    (lo0 : Fin m → ℕ) : Prop where
  lo0_le : ∀ a, lo0 a ≤ 1024
  isJet : ∀ a, IsJet (tj a)
  jet : ∀ (a : Fin m) (cn rn K : ℕ), 0 < rn → rn ≤ cn → lo0 a ≤ cn - rn → cn < 2 ^ 20 →
    ∃ β : ℕ → ℕ → ℝ,
    (∀ j < pr.lists.size, ∀ i < K, (aget (T.jet j a cn rn K) i).Mem (β j i)) ∧
    ∀ i < K, |tj a i (cn / 4096) * (rn / 4096) ^ i -
      ∑ j ∈ Finset.range pr.lists.size, u ^ j * β j i| * 2 ^ 128 ≤ (T.err a cn rn K : ℝ)
  rem : ∀ (a : Fin m) (cn rn K : ℕ), 0 < rn → rn ≤ cn → lo0 a ≤ cn - rn → cn < 2 ^ 20 →
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096),
      |tj a K y| * (rn / 4096) ^ K * 2 ^ 128 ≤ (T.rem a cn rn K : ℝ)

variable {pr : Prob} {q : Quad} {S : Blocks m} (P : Setup pr q S)
include P

/-- the exact jet of `H_a` at the coefficients `x` -/
noncomputable def Hj (S : Blocks m) (x : S.Unknown) (a : Fin m) (i : ℕ) (s : ℝ) : ℝ :=
  val (S.free a) (x a) (phi false (S.θ a) (S.θ' a) i s) +
    ∑ b, S.coup a b * val (S.free b) (x b) (phi true (S.θ b) (S.θ' b) i s)

omit P in
lemma Hj_zero (S : Blocks m) (x : S.Unknown) (a : Fin m) (s : ℝ) : Hj S x a 0 s = S.H x a s := by
  unfold Hj Blocks.H Blocks.K pv kpv
  simp only [phi_wave, phi_kwave]

omit P in
lemma Hj_one (S : Blocks m) (x : S.Unknown) (a : Fin m) (s : ℝ) : Hj S x a 1 s = S.dH x a s := by
  unfold Hj Blocks.dH Blocks.dK dpv dkpv
  simp only [phi_dwave, phi_dkwave]

omit P in
lemma isJet_Hj (S : Blocks m) (x : S.Unknown) (a : Fin m) : IsJet (Hj S x a) := by
  refine IsJet.add (isJet_val _ _ false (S.θ_pos a) _) (IsJet.sum _ (fun b _ => ?_))
  exact IsJet.const_mul _ (isJet_val _ _ true (S.θ_pos b) _)

noncomputable def Fj (pr : Prob) (S : Blocks m) (tj : Fin m → ℕ → ℝ → ℝ) (x : S.Unknown)
    (a : Fin m) (i : ℕ) (s : ℝ) : ℝ :=
  (pr.sgn.getD a 1 : ℝ) * (Hj S x a i s - tj a i s)

omit P in
lemma isJet_Fj (pr : Prob) (S : Blocks m) {tj : Fin m → ℕ → ℝ → ℝ} (h : ∀ a, IsJet (tj a))
    (x : S.Unknown) (a : Fin m) : IsJet (Fj pr S tj x a) :=
  IsJet.const_mul _ ((isJet_Hj S x a).sub (h a))

/-! ### The environment -/

omit P in
lemma aget_blks_map {α β : Type} [Inhabited α] [Inhabited β] (l : Array α) (f : α → β) {i : ℕ}
    (hi : i < l.size) : aget (l.map f) i = f (aget l i) := by
  unfold aget
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hi]
  rfl

lemma spec_env (a : Fin m) : aget (mkEnv q pr).specs a = mkSpec q (aget pr.blks a) := by
  show aget (pr.blks.map (mkSpec q)) a = _
  exact aget_blks_map _ _ (P.size.symm ▸ a.2)

lemma specOk_env (a : Fin m) :
    SpecOk (S.fam a) (aget pr.blks a) q (mkSpec q (aget pr.blks a)) :=
  specOk q (P.fam a) (P.blk a) (P.den a)

lemma mu_env (j : ℕ) (hj : j < pr.lists.size) (a : Fin m) :
    aget (aget (mkEnv q pr).mu j) a =
      massOf (mkSpec q (aget pr.blks a)) (aget (aget pr.lists j) a) := by
  have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
  show aget (aget (memo pr.lists.size (fun j => memo pr.blks.size (fun b =>
    massOf (aget (mkSpecs q pr.blks) b) (aget (aget pr.lists j) b)))) j) a = _
  rw [aget_memo _ hj, aget_memo _ ha]
  unfold mkSpecs
  rw [aget_blks_map _ _ ha]

lemma G_env (j : ℕ) (hj : j < pr.lists.size) (a : Fin m) :
    aget (aget (mkEnv q pr).G j) a =
      gOf (mkSpec q (aget pr.blks a)) (aget (aget pr.lists j) a) := by
  have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
  show aget (aget (memo pr.lists.size (fun j => memo pr.blks.size (fun b =>
    gOf (aget (mkSpecs q pr.blks) b) (aget (aget pr.lists j) b)))) j) a = _
  rw [aget_memo _ hj, aget_memo _ ha]
  unfold mkSpecs
  rw [aget_blks_map _ _ ha]

lemma mb_env (j : ℕ) (hj : j < pr.lists.size) (a : Fin m) :
    aget (aget (mkEnv q pr).mb j) a =
      massBound (mkSpec q (aget pr.blks a)) (aget (aget pr.lists j) a) := by
  have ha : (a : ℕ) < pr.blks.size := P.size.symm ▸ a.2
  show aget (aget (memo pr.lists.size (fun j => memo pr.blks.size (fun b =>
    massBound (aget (mkSpecs q pr.blks) b) (aget (aget pr.lists j) b)))) j) a = _
  rw [aget_memo _ hj, aget_memo _ ha]
  unfold mkSpecs
  rw [aget_blks_map _ _ ha]

/-! ### Jets of one term -/

/-- the enclosure of one term: `expJet` widened by the quadrature error -/
lemma mem_term (b : Fin m) (j : ℕ) (hj : j < pr.lists.size) (d : Bool) (cn rn K : ℕ)
    (hcn : cn < 2 ^ 20) (i : ℕ) (hi : i < K) :
    ((aget (expJet (mkSpec q (aget pr.blks b)) (aget (aget (mkEnv q pr).mu j) b) d 0 cn rn K)
        i).widen (qErr (mkSpec q (aget pr.blks b)) (aget (aget (mkEnv q pr).G j) b) d cn rn)).Mem
      ((sval (S.fam b) (P.C j b) (P.sl j b)
        (phi d (S.θ b) (S.θ' b) i (cn / 4096 : ℝ))).re * (rn / 4096 : ℝ) ^ i) := by
  set B := aget pr.blks b with hB
  set Sp := mkSpec q B with hSp
  have hS := specOk_env P b
  rw [← hB, ← hSp] at hS
  have hL := P.list j hj b
  rw [mu_env P j hj b, G_env P j hj b, ← hB, ← hSp, P.th, P.th', ← hB]
  have hmu : ∀ r < Sp.ntot, (aget (massOf Sp (aget (aget pr.lists j) b)) r).Mem
      (muS (S.fam b) B q (P.C j b) (P.sl j b) r) :=
    fun r hr => mem_massOf (P.fam b) hS hL hr
  have h := mem_expJet hS _ _ hmu d 0 cn rn K hcn i hi
  simp only [Nat.sub_zero, zero_add] at h
  have herr := quad_err (P.fam b) (P.blk b) P.quad hS hL d i cn rn
  rw [← hB] at herr
  refine RB.mem_widen _ h ?_
  have e : ∑ r ∈ Finset.range Sp.ntot,
        (muS (S.fam b) B q (P.C j b) (P.sl j b) r *
          phi d (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re * (rn / 4096 : ℝ) ^ i =
      (∑ r ∈ Finset.range Sp.ntot, muS (S.fam b) B q (P.C j b) (P.sl j b) r *
          phi d (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re * (rn / 4096 : ℝ) ^ i := by
    rw [Complex.re_sum, Finset.sum_mul]
  rw [e, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rn / 4096) ^ i),
    abs_sub_comm]
  exact herr

/-! ### Jets of a row -/

omit P in
lemma foldl_jet {β : Type} (K : ℕ) (skip : β → Bool) (g : β → ℕ → RB) (v : β → ℕ → ℝ)
    (l : List β) (h : ∀ x ∈ l, skip x = false → ∀ i < K, (g x i).Mem (v x i))
    (acc : Array RB) (a : ℕ → ℝ) (ha : ∀ i < K, (aget acc i).Mem (a i)) :
    ∀ i < K, (aget (l.foldl (fun acc x => if skip x then acc
        else memo K (fun i => aget acc i + g x i)) acc) i).Mem
      (a i + ((l.filter (fun x => !skip x)).map (fun x => v x i)).sum) := by
  induction l generalizing acc a with
  | nil => simpa using ha
  | cons x l ih =>
    intro i hi
    rw [List.foldl_cons]
    by_cases hs : skip x = true
    · rw [if_pos hs, List.filter_cons_of_neg (by simp [hs])]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) acc a ha i hi
    · have hs' : skip x = false := by simpa using hs
      rw [if_neg hs, List.filter_cons_of_pos (by simp [hs']), List.map_cons, List.sum_cons,
        ← add_assoc]
      refine ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ (fun i => a i + v x i)
        (fun i hi => ?_) i hi
      rw [aget_memo _ hi]
      exact RB.mem_add (ha i hi) (h x (List.mem_cons_self ..) hs' i hi)

/-- the value of a term as a real number -/
noncomputable def termV (tm : Term) (j i : ℕ) (s ρ : ℝ) : ℝ :=
  (tm.c2 : ℝ) / 2 * ext0 (fun b => (sval (S.fam b) (P.C j b) (P.sl j b)
    (phi tm.dual (S.θ b) (S.θ' b) i s)).re * ρ ^ i) tm.b

omit P in
lemma mem_half {a : RB} {x : ℝ} (c : ℤ) (h : a.Mem x) :
    ((RB.mulInt c a).divNat 2).Mem ((c : ℝ) / 2 * x) := by
  have := RB.mem_divNat (k := 2) (by norm_num) (RB.mem_mulInt c h)
  refine cast (congrArg _ ?_) this
  push_cast; ring

/-- the term list of a row: all blocks are in range -/
lemma term_b (a : Fin m) : ∀ tm ∈ (aget pr.terms a).toList, tm.b < m := by
  obtain ⟨duals, e, h, -, -⟩ := P.terms a
  intro tm htm
  rw [e] at htm
  rcases List.mem_cons.mp htm with rfl | htm
  · exact a.2
  · exact (h tm htm).2

lemma mem_ordTerm (a : Fin m) (j : ℕ) (hj : j < pr.lists.size) (cn rn K : ℕ) (hcn : cn < 2 ^ 20)
    (tm : Term) (htm : tm ∈ (aget pr.terms a).toList) (i : ℕ) (hi : i < K) :
    ((RB.mulInt tm.c2 ((aget (aget (expJets (aget (mkEnv q pr).specs tm.b)
        (memo pr.lists.size (fun j => aget (aget (mkEnv q pr).mu j) tm.b)) tm.dual cn rn K) j)
          i).widen
      (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
        rn))).divNat 2).Mem (termV P tm j i (cn / 4096) (rn / 4096)) := by
  have hb := term_b P a tm htm
  obtain ⟨b, hbt⟩ : ∃ b : Fin m, tm.b = (b : ℕ) := ⟨⟨tm.b, hb⟩, rfl⟩
  have e0 : ∀ G : Fin m → ℝ, ext0 G (b : ℕ) = G b := fun G => by
    unfold ext0; rw [dif_pos b.2]
  unfold termV
  rw [hbt, spec_env P b, G_env P j hj b, e0]
  refine mem_half tm.c2 ?_
  set B := aget pr.blks b with hB
  set Sp := mkSpec q B with hSp
  have hS := specOk_env P b
  rw [← hB, ← hSp] at hS
  have hL := P.list j hj b
  have hmu : ∀ r < Sp.ntot, (aget (massOf Sp (aget (aget pr.lists j) b)) r).Mem
      (muS (S.fam b) B q (P.C j b) (P.sl j b) r) :=
    fun r hr => mem_massOf (P.fam b) hS hL hr
  set mus := memo pr.lists.size (fun j => aget (aget (mkEnv q pr).mu j) b) with hmusd
  have hmus : aget mus j = massOf Sp (aget (aget pr.lists j) b) := by
    rw [hmusd, aget_memo _ hj, mu_env P j hj b, ← hB, ← hSp]
  have h := mem_expJets hS mus j (by rw [hmusd]; unfold memo; rw [Array.size_ofFn]; exact hj)
    (muS (S.fam b) B q (P.C j b) (P.sl j b)) (fun r hr => by rw [hmus]; exact hmu r hr)
    tm.dual cn rn K hcn i hi
  have herr := quad_err (P.fam b) (P.blk b) P.quad hS hL tm.dual i cn rn
  rw [← hB] at herr
  rw [P.th, P.th', ← hB]
  refine RB.mem_widen _ h ?_
  have e : ∑ r ∈ Finset.range Sp.ntot,
        (muS (S.fam b) B q (P.C j b) (P.sl j b) r *
          phi tm.dual (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re * (rn / 4096 : ℝ) ^ i =
      (∑ r ∈ Finset.range Sp.ntot, muS (S.fam b) B q (P.C j b) (P.sl j b) r *
          phi tm.dual (thR B) (thR' B) i (cn / 4096 : ℝ) (qc0 B q r)).re * (rn / 4096 : ℝ) ^ i := by
    rw [Complex.re_sum, Finset.sum_mul]
  rw [e, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rn / 4096) ^ i),
    abs_sub_comm]
  exact herr

/-- `ordJets` encloses the jets of `H_a - t_a` at the parameter orders -/
lemma mem_ordJets {T : Tgt} (a : Fin m) (j : ℕ) (hj : j < pr.lists.size) (cn rn K : ℕ)
    (hcn : cn < 2 ^ 20) (β : ℕ → ℝ) (hβ : ∀ i < K, (aget (T.jet j a cn rn K) i).Mem (β i)) :
    ∀ i < K, (aget (aget (ordJets pr (mkEnv q pr) T a cn rn K) j) i).Mem
      (((aget pr.terms a).toList.map (fun tm => termV P tm j i (cn / 4096) (rn / 4096))).sum
        - β i) := by
  intro i hi
  unfold ordJets
  dsimp only
  rw [aget_memo _ hj, aget_memo _ hi]
  refine RB.mem_sub ?_ (hβ i hi)
  rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have h := foldl_jet K (fun _ : Term => false)
    (fun tm i => (RB.mulInt tm.c2 ((aget (aget (expJets (aget (mkEnv q pr).specs tm.b)
        (memo pr.lists.size (fun j => aget (aget (mkEnv q pr).mu j) tm.b)) tm.dual cn rn K) j)
          i).widen
      (qErr (aget (mkEnv q pr).specs tm.b) (aget (aget (mkEnv q pr).G j) tm.b) tm.dual cn
        rn))).divNat 2)
    (fun tm i => termV P tm j i (cn / 4096) (rn / 4096)) (aget pr.terms a).toList
    (fun tm htm _ i hi => mem_ordTerm P a j hj cn rn K hcn tm htm i hi)
    (zeroJet K) (fun _ => 0) (fun i hi => by
      unfold zeroJet; rw [aget_memo _ hi]; exact RB.mem_zero) i hi
  simp only [Bool.not_false, List.filter_true, zero_add] at h
  exact h

/-- the sum of the terms of a row is the jet of `H_a` at the reference list -/
lemma sum_terms (a : Fin m) (j i : ℕ) (s ρ : ℝ) :
    ((aget pr.terms a).toList.map (fun tm => termV P tm j i s ρ)).sum =
      ((sval (S.fam a) (P.C j a) (P.sl j a) (phi false (S.θ a) (S.θ' a) i s)).re +
        ∑ b, S.coup a b * (sval (S.fam b) (P.C j b) (P.sl j b)
          (phi true (S.θ b) (S.θ' b) i s)).re) * ρ ^ i := by
  obtain ⟨duals, e, h, -, hsum⟩ := P.terms a
  rw [e, List.map_cons, List.sum_cons, add_mul, Finset.sum_mul]
  congr 1
  · unfold termV ext0
    rw [dif_pos a.2]
    simp
  · have h2 := hsum (fun b => (sval (S.fam b) (P.C j b) (P.sl j b)
      (phi true (S.θ b) (S.θ' b) i s)).re * ρ ^ i)
    have e2 : duals.map (fun tm => termV P tm j i s ρ) = duals.map (fun tm =>
        (tm.c2 : ℝ) / 2 * ext0 (fun b => (sval (S.fam b) (P.C j b) (P.sl j b)
          (phi true (S.θ b) (S.θ' b) i s)).re * ρ ^ i) tm.b) := by
      refine List.map_congr_left (fun tm htm => ?_)
      unfold termV
      rw [(h tm htm).1]
    rw [e2, h2]
    exact Finset.sum_congr rfl (fun b _ => by ring)

/-- the reference jet at all orders sums to the jet at the reference solution -/
lemma sum_orders (a : Fin m) (i : ℕ) (s : ℝ) :
    ∑ j ∈ Finset.range pr.lists.size, P.u ^ j *
      ((sval (S.fam a) (P.C j a) (P.sl j a) (phi false (S.θ a) (S.θ' a) i s)).re +
        ∑ b, S.coup a b * (sval (S.fam b) (P.C j b) (P.sl j b)
          (phi true (S.θ b) (S.θ' b) i s)).re) = Hj S P.xr a i s := by
  unfold Hj
  rw [P.ref a _ (continuous_phi false (S.θ_pos a) _ _ _)]
  have h : ∀ b, val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) i s) =
      ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * (sval (S.fam b) (P.C j b) (P.sl j b)
        (phi true (S.θ b) (S.θ' b) i s)).re :=
    fun b => P.ref b _ (continuous_phi true (S.θ_pos b) _ _ _)
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun b _ => by ring)

/-! ### `fJet` -/

lemma norm_sub_solution {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹)
    (heta : pr.etaE ≤ 128) (b : Fin m) (d : Bool) (i cn rn : ℕ) :
    |((serSpec (x b - P.xr b)).app (phi d (S.θ b) (S.θ' b) i (cn / 4096 : ℝ))).re| *
      (rn / 4096 : ℝ) ^ i * 2 ^ 128 ≤
      (corrErr (aget (mkEnv q pr).specs b) d pr.etaE rn i : ℝ) := by
  set B := aget pr.blks b with hB
  set Sp := mkSpec q B with hSp
  have hS := specOk_env P b
  rw [← hB, ← hSp] at hS
  rw [spec_env P b, ← hB, ← hSp]
  set ρ : ℝ := rn / 4096 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set Φ := phi d (S.θ b) (S.θ' b) i (cn / 4096 : ℝ) with hΦ
  set A : ℝ := B.wr d * ((π * B.zr d * ρ) ^ i / i.factorial) with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := Real.pi_pos
    positivity
  have hsup : ∀ t, |t| ≤ (S.fam b).band → ‖Φ t‖ * ρ ^ i ≤ A := by
    intro t ht
    have h := norm_phi_le (P.fam b) (P.blk b) d i 0 rn (y := (cn / 4096 : ℝ))
      (by rw [Nat.cast_zero, zero_div]; positivity) ht
    rw [← hB, ← P.th, ← P.th', ← hΦ, ← hρ] at h
    have hdec : decayExp B d 0 = 0 := by cases d <;> simp [decayExp]
    unfold supB at h
    rw [hdec, pow_zero, inv_one, mul_one] at h
    exact h
  have hscaled : ∀ t, |t| ≤ (S.fam b).band → ‖((ρ : ℂ) ^ i) * Φ t‖ ≤ A := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm]
    exact hsup t ht
  have happ : (serSpec (x b - P.xr b)).app (fun t => ((ρ : ℂ) ^ i) * Φ t) =
      (ρ : ℂ) ^ i * (serSpec (x b - P.xr b)).app Φ := by
    unfold Family.Spec.app
    rw [← tsum_mul_left]
    refine tsum_congr (fun p => ?_)
    have : ((serSpec (x b - P.xr b)).A p).app (fun t => (ρ : ℂ) ^ i * Φ t) =
        (ρ : ℂ) ^ i * ((serSpec (x b - P.xr b)).A p).app Φ := by
      unfold Family.Atom.app
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    rw [this]; ring
  have h := norm_serSpec_le (x b - P.xr b) hscaled (band_lt_one (P.fam b) (P.blk b)).le hS.stot
  rw [happ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
  have h2 : |((serSpec (x b - P.xr b)).app Φ).re| * ρ ^ i ≤
      20 * Sp.stot * A * (2 ^ pr.etaE)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hρ0 i)).trans ?_
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hx b) (by positivity))
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  have hsb : Sp.blk = B := hS.blk
  unfold corrErr
  rw [hsb, Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_one]
  set N : ℕ := 28 * Sp.stot * B.wr d * powFac (B.zr d) rn i with hN
  have h1 := natDiv_bound N (2 ^ pr.etaE) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  refine le_trans ?_ h1
  have h3 := powFac_bound (B.zr d) rn i
  rw [← hρ] at h3
  have h4 : 20 * (Sp.stot : ℝ) * A * 2 ^ 128 ≤ (N : ℝ) := by
    have e : 20 * (Sp.stot : ℝ) * A * 2 ^ 128 =
        (20 * Sp.stot * B.wr d) * ((π * B.zr d * ρ) ^ i / i.factorial * 2 ^ 128) := by
      rw [hA]; ring
    have e' : (N : ℝ) = (28 * Sp.stot * B.wr d) * (powFac (B.zr d) rn i : ℝ) := by
      rw [hN]; push_cast; ring
    rw [e, e']
    have hq : (0 : ℝ) ≤ (Sp.stot : ℝ) * B.wr d := by positivity
    have hpf : (0 : ℝ) ≤ (π * B.zr d * ρ) ^ i / i.factorial * 2 ^ 128 := by
      have := Real.pi_pos
      positivity
    exact mul_le_mul (by nlinarith) h3 hpf (by positivity)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h4
  have h2e : (2 : ℝ) ^ pr.etaE ≠ 0 := by positivity
  field_simp

omit P in
lemma corrJet_eq (a : Fin m) (rn i : ℕ) : (corrJet pr (mkEnv q pr) a rn i : ℝ) =
    ((aget pr.terms a).toList.map (fun tm => (tm.c2.natAbs : ℝ) *
      (corrErr (aget (mkEnv q pr).specs tm.b) tm.dual pr.etaE rn i : ℝ))).sum := by
  unfold corrJet
  rw [← Array.foldl_toList, foldl_add_nat, zero_add, Nat.cast_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left (fun tm _ => ?_))
  simp

lemma mem_fJet {T : Tgt} {tj : Fin m → ℕ → ℝ → ℝ} {lo0 : Fin m → ℕ}
    (hT : TgtOk pr m T tj P.u lo0)
    {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹) (heta : pr.etaE ≤ 128)
    (a : Fin m) (cn rn K : ℕ) (hr : 0 < rn) (hrc : rn ≤ cn) (hlo : lo0 a ≤ cn - rn)
    (hcn : cn < 2 ^ 20) :
    ∀ i < K, (aget (fJet pr (mkEnv q pr) T a cn rn K) i).Mem
      (Fj pr S tj x a i (cn / 4096) * (rn / 4096 : ℝ) ^ i) := by
  intro i hi
  obtain ⟨β, hβ, herr⟩ := hT.jet a cn rn K hr hrc hlo hcn
  set J := pr.lists.size with hJ
  set ρ : ℝ := rn / 4096 with hρ
  set c : ℝ := cn / 4096 with hc
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set val_ : ℕ → ℝ := fun j => ((aget pr.terms a).toList.map (fun tm => termV P tm j i c ρ)).sum
    - β j i with hval
  set f := ordJets pr (mkEnv q pr) T a cn rn K with hf
  have hord : ∀ j < J, (aget (aget f j) i).Mem (val_ j) := by
    intro j hj
    exact mem_ordJets P a j hj cn rn K hcn (β j) (hβ j hj) i hi
  have e : aget (fJet pr (mkEnv q pr) T a cn rn K) i =
      (RB.mulInt (pr.sgn.getD a 1) (aget (aget f 0) i)).widen
        (sumNat (fun j => (aget (aget f (j + 1)) i).absHi) (J - 1) +
          (corrJet pr (mkEnv q pr) a rn i + T.err a cn rn K)) := by
    unfold fJet
    dsimp only
    rw [aget_memo _ hi]
  rw [e]
  have hJ0 : 0 < J := P.J_pos
  have hbase := RB.mem_mulInt (pr.sgn.getD a 1) (hord 0 hJ0)
  refine RB.mem_widen _ hbase ?_
  -- the error
  have hsgn : |(pr.sgn.getD a 1 : ℝ)| = 1 := by
    rcases P.sgn a with h | h <;> rw [h] <;> simp
  -- decomposition of the exact value
  have hH : Hj S x a i c * ρ ^ i = Hj S P.xr a i c * ρ ^ i +
      (((serSpec (x a - P.xr a)).app (phi false (S.θ a) (S.θ' a) i c)).re +
        ∑ b, S.coup a b *
          ((serSpec (x b - P.xr b)).app (phi true (S.θ b) (S.θ' b) i c)).re) * ρ ^ i := by
    rw [← add_mul]
    congr 1
    unfold Hj
    rw [val_split (S.free a) (x a) (P.xr a) (continuous_phi false (S.θ_pos a) _ _ _)]
    have h : ∀ b, val (S.free b) (x b) (phi true (S.θ b) (S.θ' b) i c) =
        val (S.free b) (P.xr b) (phi true (S.θ b) (S.θ' b) i c) +
          ((serSpec (x b - P.xr b)).app (phi true (S.θ b) (S.θ' b) i c)).re :=
      fun b => val_split _ _ _ (continuous_phi true (S.θ_pos b) _ _ _)
    simp_rw [h, mul_add]
    rw [Finset.sum_add_distrib]
    ring
  have hvals : ∑ j ∈ Finset.range J, P.u ^ j * val_ j =
      Hj S P.xr a i c * ρ ^ i - ∑ j ∈ Finset.range J, P.u ^ j * β j i := by
    rw [← sum_orders P a i c, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hval]
    dsimp only
    rw [sum_terms P a j i c ρ]
    ring
  set E : ℝ := (((serSpec (x a - P.xr a)).app (phi false (S.θ a) (S.θ' a) i c)).re +
    ∑ b, S.coup a b * ((serSpec (x b - P.xr b)).app (phi true (S.θ b) (S.θ' b) i c)).re) * ρ ^ i
    with hE
  have hsplit : ∑ j ∈ Finset.range J, P.u ^ j * val_ j =
      val_ 0 + ∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * val_ (j + 1) := by
    have hJ1 : J = (J - 1) + 1 := by omega
    conv_lhs => rw [hJ1, Finset.sum_range_succ']
    rw [pow_zero, one_mul, add_comm]
  have hdiff : Fj pr S tj x a i c * ρ ^ i - (pr.sgn.getD a 1 : ℝ) * val_ 0 =
      (pr.sgn.getD a 1 : ℝ) * ((∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * val_ (j + 1)) + E -
        (tj a i c * ρ ^ i - ∑ j ∈ Finset.range J, P.u ^ j * β j i)) := by
    unfold Fj
    have h1 : val_ 0 = Hj S P.xr a i c * ρ ^ i - (∑ j ∈ Finset.range J, P.u ^ j * β j i) -
        ∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * val_ (j + 1) := by
      rw [← hvals, hsplit]; ring
    rw [mul_assoc, sub_mul, hH, h1]
    ring
  rw [hdiff, abs_mul, hsgn, one_mul]
  -- the three error terms
  have b1 : |∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * val_ (j + 1)| * 2 ^ 128 ≤
      (sumNat (fun j => (aget (aget f (j + 1)) i).absHi) (J - 1) : ℝ) := by
    rw [sumNat_eq, Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j + 1 < J := by have := Finset.mem_range.mp hj; omega
    have hm := hord (j + 1) hj'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (abs_le_absHi_nat hm)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) P.u_le)
  have b2 : |E| * 2 ^ 128 ≤ (corrJet pr (mkEnv q pr) a rn i : ℝ) := by
    rw [corrJet_eq]
    obtain ⟨duals, et, hd, hnd, hsum⟩ := P.terms a
    set w : ℕ → Bool → ℝ := fun b d => (corrErr (aget (mkEnv q pr).specs b) d pr.etaE rn i : ℝ)
      with hw
    rw [et, List.map_cons, List.sum_cons]
    set V : Fin m → ℝ := fun b =>
      ((serSpec (x b - P.xr b)).app (phi true (S.θ b) (S.θ' b) i c)).re * ρ ^ i with hV
    have hE' : E = ((serSpec (x a - P.xr a)).app (phi false (S.θ a) (S.θ' a) i c)).re * ρ ^ i +
        (duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 V tm.b)).sum := by
      rw [hsum V, hE, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => by rw [hV]; ring)
    have hw0 : ∀ b d, 0 ≤ w b d := fun b d => Nat.cast_nonneg _
    have k1 : |((serSpec (x a - P.xr a)).app (phi false (S.θ a) (S.θ' a) i c)).re * ρ ^ i|
        * 2 ^ 128 ≤ w a false := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 i)]
      exact norm_sub_solution P hx heta a false i cn rn
    have k2 : ∀ tm ∈ duals, |(tm.c2 : ℝ) / 2 * ext0 V tm.b| * 2 ^ 128 ≤
        (tm.c2.natAbs : ℝ) * w tm.b tm.dual := by
      intro tm htm
      obtain ⟨hdu, hb⟩ := hd tm htm
      have h := norm_sub_solution P hx heta ⟨tm.b, hb⟩ true i cn rn
      have hVb : |V ⟨tm.b, hb⟩| * 2 ^ 128 ≤ w tm.b true := by
        rw [hV]
        dsimp only
        rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 i)]
        exact h
      have hc2 : |(tm.c2 : ℝ) / 2| ≤ (tm.c2.natAbs : ℝ) := by
        rw [abs_div, abs_two, Nat.cast_natAbs, Int.cast_abs]
        exact div_le_self (abs_nonneg _) one_le_two
      unfold ext0
      rw [dif_pos hb, hdu, abs_mul, mul_assoc]
      exact mul_le_mul hc2 hVb (by positivity) (Nat.cast_nonneg _)
    have k3 : |(duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 V tm.b)).sum| * 2 ^ 128 ≤
        (duals.map (fun tm => (tm.c2.natAbs : ℝ) * w tm.b tm.dual)).sum := by
      clear hE' hsum hnd et hd
      induction duals with
      | nil => simp
      | cons t l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
        rw [add_mul]
        exact add_le_add (k2 t (List.mem_cons_self ..))
          (ih (fun tm htm => k2 tm (List.mem_cons_of_mem _ htm)))
    have k4 : w a false ≤ ((2 : ℤ).natAbs : ℝ) * w a false := by
      have : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
      rw [this]
      have := hw0 a false
      linarith
    rw [hE']
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (k1.trans k4) k3
  have b3 := herr i hi
  rw [Nat.cast_add, Nat.cast_add, ← add_assoc]
  refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    (by positivity)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add b1 b2) b3

/-! ### `fRem` -/

lemma gen_bound {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹)
    (heta : pr.etaE ≤ 128) (b : Fin m) (d : Bool) (i yn rn : ℕ) {y : ℝ}
    (hy : (yn : ℝ) / 4096 ≤ y) (L : ℕ → CList) (Cf : ℕ → ℝ) (slf : ℕ → List SEnt)
    (hL : ∀ j < pr.lists.size, ListOk (S.fam b) (L j) (Cf j) (slf j)) :
    (|∑ j ∈ Finset.range pr.lists.size, P.u ^ j *
        (sval (S.fam b) (Cf j) (slf j) (phi d (S.θ b) (S.θ' b) i y)).re| +
      |((serSpec (x b - P.xr b)).app (phi d (S.θ b) (S.θ' b) i y)).re|) *
        (rn / 4096 : ℝ) ^ i * 2 ^ 128 ≤
      (termRem (aget (mkEnv q pr).specs b)
        (sumNat (fun j => massBound (aget (mkEnv q pr).specs b) (L j)) pr.lists.size) d pr.etaE
        yn rn i : ℝ) := by
  set B := aget pr.blks b with hB
  set Sp := mkSpec q B with hSp
  have hS := specOk_env P b
  rw [← hB, ← hSp] at hS
  rw [spec_env P b, ← hB, ← hSp]
  set ρ : ℝ := rn / 4096 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set Φ := phi d (S.θ b) (S.θ' b) i y with hΦ
  have hΦc : Continuous Φ := continuous_phi d (S.θ_pos b) _ _ _
  set M := sumNat (fun j => massBound Sp (L j)) pr.lists.size with hM
  set A : ℝ := supB B d i yn rn with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; unfold supB
    have := Real.pi_pos
    positivity
  have hsup : ∀ t, |t| ≤ (S.fam b).band → ‖((ρ : ℂ) ^ i) * Φ t‖ ≤ A := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm]
    have h := norm_phi_le (P.fam b) (P.blk b) d i yn rn hy ht
    rw [← hB, ← P.th, ← P.th', ← hΦ, ← hρ] at h
    exact h
  have hscale : ∀ (A' : (S.fam b).Atom),
      A'.app (fun t => (ρ : ℂ) ^ i * Φ t) = (ρ : ℂ) ^ i * A'.app Φ := by
    intro A'
    unfold Family.Atom.app
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  -- reference part
  have href : |∑ j ∈ Finset.range pr.lists.size, P.u ^ j * (sval (S.fam b) (Cf j) (slf j) Φ).re| *
      ρ ^ i * 2 ^ 128 ≤ (M : ℝ) * A := by
    have hj : ∀ j ∈ Finset.range pr.lists.size,
        |P.u ^ j * (sval (S.fam b) (Cf j) (slf j) Φ).re| * ρ ^ i * 2 ^ 128 ≤
          ((massBound Sp (L j) : ℕ) : ℝ) * A := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsv : sval (S.fam b) (Cf j) (slf j) (fun t => (ρ : ℂ) ^ i * Φ t) =
          (ρ : ℂ) ^ i * sval (S.fam b) (Cf j) (slf j) Φ := by
        unfold sval
        rw [mul_add, hscale]
        congr 1
        · ring
        · rw [← List.sum_map_mul_left]
          refine congrArg _ (List.map_congr_left (fun s _ => ?_))
          rw [hscale, hscale]; ring
      have h := norm_sval_le (P.fam b) (P.blk b) hS.stot (hL j hj') hsup
      rw [hsv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
      refine le_trans ?_ h
      have h1 : |P.u ^ j * (sval (S.fam b) (Cf j) (slf j) Φ).re| ≤
          ‖sval (S.fam b) (Cf j) (slf j) Φ‖ := by
        rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) P.u_le)).trans
          (Complex.abs_re_le_norm _)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm (ρ ^ i)]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0 i)
    rw [hM, sumNat_eq, Nat.cast_sum, Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ0 i)) (by positivity)) ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum hj
  -- correction
  have hcorr : |((serSpec (x b - P.xr b)).app Φ).re| * ρ ^ i * 2 ^ 128 ≤
      (((Sp.m2 + Sp.m1) <<< (128 - pr.etaE) : ℕ) : ℝ) * A := by
    have happ : (serSpec (x b - P.xr b)).app (fun t => ((ρ : ℂ) ^ i) * Φ t) =
        (ρ : ℂ) ^ i * (serSpec (x b - P.xr b)).app Φ := by
      unfold Family.Spec.app
      rw [← tsum_mul_left]
      refine tsum_congr (fun p => ?_)
      rw [hscale]; ring
    have h := norm_serSpec_le (x b - P.xr b) hsup (band_lt_one (P.fam b) (P.blk b)).le hS.stot
    rw [happ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
    have h2 : |((serSpec (x b - P.xr b)).app Φ).re| * ρ ^ i ≤
        20 * Sp.stot * A * (2 ^ pr.etaE)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hρ0 i)).trans ?_
      rw [mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (hx b) (by positivity))
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [Nat.shiftLeft_eq]
    unfold Spec.m2 Spec.m1
    push_cast
    have e1 : (2 : ℝ) ^ (128 - pr.etaE) = 2 ^ 128 * (2 ^ pr.etaE)⁻¹ := by
      rw [pow_sub₀ _ two_ne_zero heta]
    rw [e1]
    have h3 : 0 ≤ (Sp.stot : ℝ) * A * (2 ^ 128 * (2 ^ pr.etaE)⁻¹) := by
      have := hA0
      positivity
    nlinarith [h3]
  have htot : (|∑ j ∈ Finset.range pr.lists.size, P.u ^ j * (sval (S.fam b) (Cf j) (slf j) Φ).re|
      + |((serSpec (x b - P.xr b)).app Φ).re|) * ρ ^ i * 2 ^ 128 ≤
      ((M + (Sp.m2 + Sp.m1) <<< (128 - pr.etaE) : ℕ) : ℝ) * A := by
    rw [Nat.cast_add, add_mul]
    rw [add_mul, add_mul]
    exact add_le_add href hcorr
  refine htot.trans ?_
  have hsb : Sp.blk = B := hS.blk
  unfold termRem
  dsimp only
  rw [hsb]
  set N := M + (Sp.m2 + Sp.m1) <<< (128 - pr.etaE) with hN
  set W := B.wr d with hW
  set p := powFac (B.zr d) rn i with hp
  set e := decayExp B d yn with he
  have hpow := powFac_bound (B.zr d) rn i
  rw [← hp, ← hρ] at hpow
  have h1 : (N : ℝ) * A ≤ (N : ℝ) * W * p / 2 ^ 128 / 2 ^ e := by
    have h2 : A ≤ (W : ℝ) * ((p : ℝ) / 2 ^ 128) * (2 ^ e)⁻¹ := by
      rw [hA]; unfold supB
      rw [← hW, ← he, ← hρ]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (by positivity)
      rw [le_div_iff₀ (by positivity)]
      exact hpow
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    field_simp
  refine h1.trans ?_
  have e2 : ((N * W * p) >>> (128 : ℕ)) >>> e + 1 = N * W * p / 2 ^ 128 / 2 ^ e + 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [e2]
  set X := N * W * p / 2 ^ 128 with hX
  -- the two truncations together lose at most one unit
  have h5 : (N : ℝ) * W * p / 2 ^ 128 / 2 ^ e ≤ ((X / 2 ^ e : ℕ) : ℝ) + 1 := by
    have h6 : (N * W * p : ℕ) < (X / 2 ^ e + 1) * 2 ^ e * 2 ^ 128 := by
      have a1 : N * W * p < (X + 1) * 2 ^ 128 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
      have a2 : X + 1 ≤ (X / 2 ^ e + 1) * 2 ^ e :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
      exact a1.trans_le (Nat.mul_le_mul_right _ a2)
    have h7 : ((N * W * p : ℕ) : ℝ) ≤ ((((X / 2 ^ e : ℕ) : ℝ) + 1) * 2 ^ e) * 2 ^ 128 := by
      have h8 := (Nat.cast_le (α := ℝ)).mpr h6.le
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h8 ⊢
      exact h8
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h7
    push_cast; ring
  exact h5.trans (Nat.cast_succ _).ge

lemma val_bound {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹)
    (heta : pr.etaE ≤ 128) (b : Fin m) (d : Bool) (i yn rn : ℕ) {y : ℝ}
    (hy : (yn : ℝ) / 4096 ≤ y) :
    |val (S.free b) (x b) (phi d (S.θ b) (S.θ' b) i y)| * (rn / 4096 : ℝ) ^ i * 2 ^ 128 ≤
      (termRem (aget (mkEnv q pr).specs b)
        (sumNat (fun j => aget (aget (mkEnv q pr).mb j) b) pr.lists.size) d pr.etaE yn rn i : ℝ) := by
  have hΦc : Continuous (phi d (S.θ b) (S.θ' b) i y) := continuous_phi d (S.θ_pos b) _ _ _
  have h := gen_bound P hx heta b d i yn rn hy (fun j => aget (aget pr.lists j) b)
    (fun j => P.C j b) (fun j => P.sl j b) (fun j hj => P.list j hj b)
  have e : sumNat (fun j => massBound (aget (mkEnv q pr).specs b) (aget (aget pr.lists j) b))
      pr.lists.size = sumNat (fun j => aget (aget (mkEnv q pr).mb j) b) pr.lists.size := by
    rw [sumNat_eq, sumNat_eq]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [mb_env P j (Finset.mem_range.mp hj) b, spec_env P b]
  rw [e] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity)
  rw [val_split (S.free b) (x b) (P.xr b) hΦc, P.ref b _ hΦc]
  exact abs_add_le _ _

omit P in
lemma foldl_add_le {β : Type} (g : β → ℕ) (l : List β) (a : ℕ) :
    l.foldl (fun acc b => acc + g b) a = a + (l.map g).sum := foldl_add_nat g l a

lemma fRem_bound {T : Tgt} {tj : Fin m → ℕ → ℝ → ℝ} {lo0 : Fin m → ℕ}
    (hT : TgtOk pr m T tj P.u lo0)
    {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹) (heta : pr.etaE ≤ 128)
    (a : Fin m) (cn rn K : ℕ) (hr : 0 < rn) (hrc : rn ≤ cn) (hlo : lo0 a ≤ cn - rn)
    (hcn : cn < 2 ^ 20) :
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096),
      |Fj pr S tj x a K y| * (rn / 4096 : ℝ) ^ K * 2 ^ 128 ≤
        (fRem pr (mkEnv q pr) T a cn rn K : ℝ) := by
  intro y hy
  set ρ : ℝ := rn / 4096 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hyn : (((cn - rn : ℕ)) : ℝ) / 4096 ≤ y := by
    rw [Nat.cast_sub hrc, sub_div]; exact hy.1
  set w : Term → ℝ := fun tm => (tm.c2.natAbs : ℝ) * (termRem (aget (mkEnv q pr).specs tm.b)
    (sumNat (fun j => aget (aget (mkEnv q pr).mb j) tm.b) pr.lists.size) tm.dual pr.etaE
    (cn - rn) rn K : ℝ) with hw
  have hrem : (fRem pr (mkEnv q pr) T a cn rn K : ℝ) = (T.rem a cn rn K : ℝ) +
      ((aget pr.terms a).toList.map w).sum := by
    unfold fRem
    dsimp only
    rw [← Array.foldl_toList, foldl_add_nat, Nat.cast_add, Nat.cast_list_sum, List.map_map]
    congr 1
    refine congrArg _ (List.map_congr_left (fun tm _ => ?_))
    simp [hw]
  rw [hrem]
  have hsgn : |(pr.sgn.getD a 1 : ℝ)| = 1 := by
    rcases P.sgn a with h | h <;> rw [h] <;> simp
  have hH : |Hj S x a K y| * ρ ^ K * 2 ^ 128 ≤ ((aget pr.terms a).toList.map w).sum := by
    obtain ⟨duals, et, hd, -, hsum⟩ := P.terms a
    set V : Fin m → ℝ := fun b => val (S.free b) (x b) (phi true (S.θ b) (S.θ' b) K y) with hV
    have e : Hj S x a K y = val (S.free a) (x a) (phi false (S.θ a) (S.θ' a) K y) +
        (duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 V tm.b)).sum := by
      rw [hsum V]; rfl
    rw [et, List.map_cons, List.sum_cons]
    have k1 : |val (S.free a) (x a) (phi false (S.θ a) (S.θ' a) K y)| * ρ ^ K * 2 ^ 128 ≤
        w ⟨false, a, 2⟩ := by
      refine (val_bound P hx heta a false K (cn - rn) rn hyn).trans ?_
      rw [hw]
      dsimp only
      have : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
      rw [this]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two
    have k2 : ∀ tm ∈ duals, |(tm.c2 : ℝ) / 2 * ext0 V tm.b| * ρ ^ K * 2 ^ 128 ≤ w tm := by
      intro tm htm
      obtain ⟨hdu, hb⟩ := hd tm htm
      have h := val_bound P hx heta ⟨tm.b, hb⟩ true K (cn - rn) rn hyn
      have hc2 : |(tm.c2 : ℝ) / 2| ≤ (tm.c2.natAbs : ℝ) := by
        rw [abs_div, abs_two, Nat.cast_natAbs, Int.cast_abs]
        exact div_le_self (abs_nonneg _) one_le_two
      unfold ext0
      rw [dif_pos hb, abs_mul, mul_assoc, mul_assoc, hw]
      dsimp only
      rw [hdu]
      rw [mul_assoc] at h
      exact mul_le_mul hc2 h (by positivity) (Nat.cast_nonneg _)
    have k3 : |(duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 V tm.b)).sum| * ρ ^ K * 2 ^ 128 ≤
        (duals.map w).sum := by
      clear e hsum hd et
      induction duals with
      | nil => simp
      | cons t l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
          (pow_nonneg hρ0 K)) (by positivity)).trans ?_
        rw [add_mul, add_mul]
        exact add_le_add (k2 t (List.mem_cons_self ..))
          (ih (fun tm htm => k2 tm (List.mem_cons_of_mem _ htm)))
    rw [e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (pow_nonneg hρ0 K)) (by positivity)).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add k1 k3
  have ht := hT.rem a cn rn K hr hrc hlo hcn y hy
  rw [← hρ] at ht
  unfold Fj
  rw [abs_mul, hsgn, one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sub _ _)
    (pow_nonneg hρ0 K)) (by positivity)).trans ?_
  rw [add_mul, add_mul, add_comm (T.rem a cn rn K : ℝ)]
  exact add_le_add hH ht

end SQC
