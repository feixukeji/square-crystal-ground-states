import SQ.Num.Assemble
import SQ.A.Final

/-!
# Reference solutions depending polynomially on the parameter

The free data and the reference coefficients of the parameter orders `j < J` are combined with the
weights `u^j`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ SQ.Family

/-- the free nodes of all orders agree with those of order `0` -/
def SameNodes (J : ℕ) (f : ℕ → FQ) : Prop :=
  ∀ j < J, (f j).ent.toList.map (·.1) = (f 0).ent.toList.map (·.1)

lemma SameNodes.size {J : ℕ} {f : ℕ → FQ} (h : SameNodes J f) {j : ℕ} (hj : j < J) :
    (f j).ent.size = (f 0).ent.size := by
  have := congrArg List.length (h j hj)
  simpa using this

lemma SameNodes.node {J : ℕ} {f : ℕ → FQ} (h : SameNodes J f) {j i : ℕ} (hj : j < J)
    (hi : i < (f 0).ent.size) : ((f j).ent.getD i default).1 = ((f 0).ent.getD i default).1 := by
  have hi' : i < (f j).ent.size := h.size hj ▸ hi
  have e := h j hj
  have h1 : ((f j).ent.toList.map (·.1))[i]? = ((f 0).ent.toList.map (·.1))[i]? := by rw [e]
  rw [List.getElem?_map, List.getElem?_map, Array.getElem?_toList, Array.getElem?_toList,
    Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi] at h1
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
    Array.getElem?_eq_getElem hi]
  simpa using h1

/-- the free data at the parameter `u` -/
noncomputable def freeU {F : Family} {B : Blk} (hF : FamOk F B) (hP : 0 < B.P) (J : ℕ)
    (f : ℕ → FQ) (hf : FreeOk B (f 0)) (u : ℝ) : F.FreeData where
  C := ∑ j ∈ Finset.range J, u ^ j * qval (f j).C
  K := (f 0).ent.size
  node i := ((((f 0).ent[i.val]'i.2).1 : ℤ) : ℝ) / 2
  zero i := by
    have h := hf.ent _ (Array.getElem_mem_toList i.2)
    obtain ⟨hk, z, e⟩ := riOfI_spec hF hP h.2.2.1
    exact ⟨⟨_, hk⟩, z, e⟩
  nonpos i := by
    have h := (hf.ent _ (Array.getElem_mem_toList i.2)).1
    have : (((((f 0).ent[i.val]'i.2).1 : ℤ)) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  c i := ∑ j ∈ Finset.range J, u ^ j * qval (((f j).ent.getD i.val default).2.1)
  d i := ∑ j ∈ Finset.range J, u ^ j * qval (((f j).ent.getD i.val default).2.2)

lemma sum_list_eq {α β : Type} [Inhabited α] [AddCommMonoid β] (a : Array α) (g : α → β) (n : ℕ)
    (hn : a.size = n) : (a.toList.map g).sum = ∑ i : Fin n, g (a.getD i.val default) := by
  subst hn
  have h : a.toList = List.ofFn (fun i : Fin a.size => a.getD i.val default) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    rw [List.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h1),
      Option.getD_some, Array.getElem_toList]
  conv_lhs => rw [h]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

lemma fixSpec_freeU {F : Family} {B : Blk} (hF : FamOk F B) (hP : 0 < B.P) {J : ℕ} {f : ℕ → FQ}
    (hf : FreeOk B (f 0)) (hs : SameNodes J f) (u : ℝ) (Φ : ℝ → ℂ) :
    (fixSpec (freeU hF hP J f hf u)).app Φ = ∑ j ∈ Finset.range J, (u : ℂ) ^ j *
      ((qval (f j).C : ℂ) * F.A0.app Φ + ((freeSL (f j)).map (fun s =>
        (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
          + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum) := by
  rw [fixSpec_app]
  have hsum : ∀ j ∈ Finset.range J, ((freeSL (f j)).map (fun s =>
        (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
          + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum =
      ∑ i : Fin (f 0).ent.size,
        ((qval (((f j).ent.getD i.val default).2.1) : ℂ) *
            (F.A2 ((freeU hF hP J f hf u).node i)).app Φ
          + (qval (((f j).ent.getD i.val default).2.2) : ℂ) *
            (F.A1 ((freeU hF hP J f hf u).node i)).app Φ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    unfold freeSL
    rw [List.map_map, sum_list_eq (f j).ent _ (f 0).ent.size (hs.size hj')]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (freeU hF hP J f hf u).node i =
        ((((f j).ent.getD i.val default).1 : ℤ) : ℝ) / 2 := by
      rw [hs.node hj' i.2, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem i.2,
        Option.getD_some]
      rfl
    rw [e]
    rfl
  have key : ∑ j ∈ Finset.range J, (u : ℂ) ^ j *
        ((qval (f j).C : ℂ) * F.A0.app Φ + ((freeSL (f j)).map (fun s =>
          (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
            + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ)).sum) =
      (∑ j ∈ Finset.range J, (u : ℂ) ^ j * ((qval (f j).C : ℂ) * F.A0.app Φ)) +
        ∑ i : Fin (f 0).ent.size, ∑ j ∈ Finset.range J, (u : ℂ) ^ j *
          ((qval (((f j).ent.getD i.val default).2.1) : ℂ) *
              (F.A2 ((freeU hF hP J f hf u).node i)).app Φ
            + (qval (((f j).ent.getD i.val default).2.2) : ℂ) *
              (F.A1 ((freeU hF hP J f hf u).node i)).app Φ) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hsum j hj, mul_add, Finset.mul_sum]
  rw [key]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl (fun i _ => ?_))
  · show ((∑ j ∈ Finset.range J, u ^ j * qval (f j).C : ℝ) : ℂ) * F.A0.app Φ = _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
  · show ((∑ j ∈ Finset.range J, u ^ j * qval (((f j).ent.getD i.val default).2.1) : ℝ) : ℂ) *
            (F.A2 ((freeU hF hP J f hf u).node i)).app Φ
          + ((∑ j ∈ Finset.range J, u ^ j * qval (((f j).ent.getD i.val default).2.2) : ℝ) : ℂ) *
            (F.A1 ((freeU hF hP J f hf u).node i)).app Φ = _
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-- the reference solution built from the lists of all parameter orders -/
theorem exists_setup (size : pr.blks.size = m) (quad : QuadOk q)
    (blk : ∀ a : Fin m, BlkOk (aget pr.blks a))
    (fam : ∀ a : Fin m, FamOk (S.fam a) (aget pr.blks a))
    (th : ∀ a, S.θ a = thR (aget pr.blks a)) (th' : ∀ a, S.θ' a = thR' (aget pr.blks a))
    (den : ∀ a : Fin m, ∀ r < (mkSpec q (aget pr.blks a)).ntot,
      (den2 (aget pr.blks a) (aget (mkSpec q (aget pr.blks a)).t r)).pos = true)
    (terms : ∀ a : Fin m, ∃ duals : List Term,
      (aget pr.terms a).toList = ⟨false, a, 2⟩ :: duals ∧
      (∀ tm ∈ duals, tm.dual = true ∧ tm.b < m) ∧
      (duals.map (·.b)).Nodup ∧
      ∀ G : Fin m → ℝ, (duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 G tm.b)).sum =
        ∑ b, S.coup a b * G b)
    (sgn : ∀ a : Fin m, pr.sgn.getD a 1 = 1 ∨ pr.sgn.getD a 1 = -1)
    (J_pos : 0 < pr.lists.size) (u : ℝ) (u_le : |u| ≤ 1)
    (f : ℕ → Fin m → FQ) (ref : ℕ → Array ℤ)
    (hfree : ∀ j < pr.lists.size, ∀ a : Fin m, FreeOk (aget pr.blks a) (f j a))
    (hsame : ∀ a : Fin m, SameNodes pr.lists.size (fun j => f j a))
    (hlists : ∀ j < pr.lists.size, ∀ a : Fin m,
      aget (aget pr.lists j) a = mkList pr.blks pr.M2 (f j a) (ref j) a)
    (hM2 : pr.M2 ≤ 250)
    (hS : ∀ a : Fin m, ∃ h0 : FreeOk (aget pr.blks a) (f 0 a),
      S.free a = freeU (fam a) (blk a).P_pos pr.lists.size (fun j => f j a) h0 u) :
    ∃ P : Setup pr q S, P.u = u ∧ RefOk P := by
  classical
  set J := pr.lists.size with hJ
  have hnd : ∀ (a : Fin m) (i : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size),
      (nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 ∈ nodeList (aget pr.blks a) pr.M2 := by
    intro a i
    have hi : i.val < (nodeList (aget pr.blks a) pr.M2).length := by simpa using i.2
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact List.getElem_mem _
  set node : ∀ (a : Fin m), Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → (S.fam a).Node :=
    fun a i => (exists_node (fam a) (hnd a i)).choose with hnode
  have hnodev : ∀ a i, Family.nval (node a i) =
      (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) / 2 := fun a i =>
    (exists_node (fam a) (hnd a i)).choose_spec.1
  have hnodeinj : ∀ a, Function.Injective (node a) := by
    intro a i j h
    have h1 := hnodev a i
    have h2 := hnodev a j
    rw [h] at h1
    rw [h1] at h2
    have h3 : (nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 =
        (nodeList (aget pr.blks a) pr.M2).toArray.getD j.val 0 := by
      have : (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) =
          (((nodeList (aget pr.blks a) pr.M2).toArray.getD j.val 0 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hi : i.val < (nodeList (aget pr.blks a) pr.M2).length := by simpa using i.2
    have hj : j.val < (nodeList (aget pr.blks a) pr.M2).length := by simpa using j.2
    have eg : ∀ k : ℕ, ∀ hk : k < (nodeList (aget pr.blks a) pr.M2).length,
        (nodeList (aget pr.blks a) pr.M2).toArray.getD k 0 =
          (nodeList (aget pr.blks a) pr.M2)[k] := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hk,
        Option.getD_some]
    rw [eg _ hi, eg _ hj] at h3
    exact Fin.ext ((nodup_nodeList _ _).getElem_inj_iff.mp h3)
  set cv : ∀ (j : ℕ) (a : Fin m), Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → Bool → ℝ :=
    fun j a i β => ((ref j).getD (refOff pr.blks pr.M2 a + 2 * i.val +
      (if β then 1 else 0)) 0 : ℝ) / 2 ^ 128 with hcv
  set cval : ∀ (a : Fin m), Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → Bool → ℝ :=
    fun a i β => ∑ j ∈ Finset.range J, u ^ j * cv j a i β with hcval
  set xr : S.Unknown := fun a => ∑ i, (lp.single 1 (node a i, false) (cval a i false) +
    lp.single 1 (node a i, true) (cval a i true)) with hxr
  set C : ℕ → Fin m → ℝ := fun j a => qval (f j a).C with hC
  set sl : ℕ → Fin m → List SEnt := fun j a =>
    freeSL (f j a) ++ refSL pr.blks pr.M2 (ref j) a with hsl
  have hlist : ∀ j < J, ∀ a : Fin m, ListOk (S.fam a) (aget (aget pr.lists j) a) (C j a)
      (sl j a) := by
    intro j hj a
    rw [hlists j hj a]
    exact listOk_mkList (fam a) (blk a).P_pos (hfree j hj a) (ref j) hM2
  have href : ∀ (a : Fin m) (Φ : ℝ → ℂ), Continuous Φ → val (S.free a) (xr a) Φ =
      ∑ j ∈ Finset.range J, u ^ j * (sval (S.fam a) (C j a) (sl j a) Φ).re := by
    intro a Φ hΦ
    obtain ⟨h0, hSa⟩ := hS a
    have hfix : (fixSpec (S.free a)).app Φ = ∑ j ∈ Finset.range J, (u : ℂ) ^ j *
        ((C j a : ℂ) * (S.fam a).A0.app Φ + ((freeSL (f j a)).map (fun s =>
          (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
            + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum) := by
      rw [hSa]
      exact fixSpec_freeU (fam a) (blk a).P_pos h0 (hsame a) u Φ
    have hser : (serSpec (xr a)).app Φ = ∑ j ∈ Finset.range J, (u : ℂ) ^ j *
        ((refSL pr.blks pr.M2 (ref j) a).map (fun s =>
          (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
            + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum := by
      have h1 : ∀ (s : Finset (Fin (nodeList (aget pr.blks a) pr.M2).toArray.size))
          (g : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → (S.fam a).Xsp),
          (serSpec (∑ i ∈ s, g i)).app Φ = ∑ i ∈ s, (serSpec (g i)).app Φ := by
        intro s g
        induction s using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          unfold Family.Spec.app
          have h0 : ∀ p, (((serSpec (0 : (S.fam a).Xsp)).c p : ℝ) : ℂ) = 0 := by
            intro p
            show (((0 : (S.fam a).Xsp) p : ℝ) : ℂ) = 0
            rw [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero]
          rw [tsum_congr (fun p => by rw [h0, zero_mul]), tsum_zero]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, serSpec_add _ _ hΦ, ih]
      have e : ∀ j, ((refSL pr.blks pr.M2 (ref j) a).map (fun s =>
            (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
              + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum =
          ∑ i : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size,
            ((cv j a i false : ℂ) * ((S.fam a).A2 (Family.nval (node a i))).app Φ +
              (cv j a i true : ℂ) * ((S.fam a).A1 (Family.nval (node a i))).app Φ) := by
        intro j
        unfold refSL
        rw [List.map_ofFn, List.sum_ofFn]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [Function.comp_def]
        rw [hnodev a i, hcv]
        dsimp only
        simp only [Bool.false_eq_true, if_false, if_true, add_zero, Int.cast_natCast]
        try rfl
      rw [hxr]
      dsimp only
      have key : (∑ j ∈ Finset.range J, (u : ℂ) ^ j *
            ((refSL pr.blks pr.M2 (ref j) a).map (fun s =>
              (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
                + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum) =
          ∑ i : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size, ∑ j ∈ Finset.range J,
            (u : ℂ) ^ j * ((cv j a i false : ℂ) * ((S.fam a).A2 (Family.nval (node a i))).app Φ +
              (cv j a i true : ℂ) * ((S.fam a).A1 (Family.nval (node a i))).app Φ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => by rw [e j, Finset.mul_sum])
      rw [h1, key]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [serSpec_add _ _ hΦ, serSpec_single, serSpec_single]
      have e2 : ((serSpec (F := S.fam a) 0).A (node a i, false)) =
          (S.fam a).A2 (Family.nval (node a i)) := rfl
      have e1 : ((serSpec (F := S.fam a) 0).A (node a i, true)) =
          (S.fam a).A1 (Family.nval (node a i)) := rfl
      rw [e1, e2, hcval]
      dsimp only
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
    unfold val
    rw [← Complex.add_re, hfix, hser, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_add, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    congr 2
    unfold sval
    rw [hsl]
    dsimp only
    rw [List.map_append, List.sum_append, add_assoc]
  refine ⟨{
      size := size, quad := quad, blk := blk, fam := fam, th := th, th' := th', den := den,
      terms := terms, sgn := sgn, J_pos := J_pos, C := C, sl := sl, list := hlist, xr := xr,
      u := u, u_le := u_le, ref := href }, rfl, ?_⟩
  have hnref : ∀ a : Fin m, nref pr a = (nodeList (aget pr.blks a) pr.M2).toArray.size := by
    intro a; rw [List.size_toArray]; rfl
  have hsllen : ∀ j (a : Fin m), (sl j a).length = (freeSL (f j a)).length +
      (nodeList (aget pr.blks a) pr.M2).length := by
    intro j a
    rw [hsl]
    dsimp only
    rw [List.length_append, refSL_length]
  have hxrap : ∀ (a : Fin m) (p : (S.fam a).Node × Bool), (xr a : (S.fam a).Node × Bool → ℝ) p =
      ∑ i, ((if p = (node a i, false) then cval a i false else 0) +
        (if p = (node a i, true) then cval a i true else 0)) := by
    intro a p
    rw [hxr]
    dsimp only
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, lp.coeFn_single, Pi.single_apply,
      Pi.single_apply]
  refine ⟨fun j hj a => ?_, fun a i hi n hn β => ?_, fun a p hp => ?_⟩
  · show nref pr a ≤ (sl j a).length
    rw [hsllen, hnref, List.size_toArray]
    exact Nat.le_add_left _ _
  · have hi' : i < (nodeList (aget pr.blks a) pr.M2).toArray.size := hnref a ▸ hi
    have hn' : n = node a ⟨i, hi'⟩ := by
      refine Family.nval_injective ?_
      rw [hn, hnodev]
      congr 2
      rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    show (xr a : (S.fam a).Node × Bool → ℝ) (n, β) =
      ∑ j ∈ Finset.range J, u ^ j *
        (if β then ((sl j a).getD ((sl j a).length - nref pr a + i) (0, 0, 0)).2.2
          else ((sl j a).getD ((sl j a).length - nref pr a + i) (0, 0, 0)).2.1)
    rw [hxrap]
    have hval : ∑ k, ((if (n, β) = (node a k, false) then cval a k false else 0) +
        (if (n, β) = (node a k, true) then cval a k true else 0)) = cval a ⟨i, hi'⟩ β := by
      rw [Finset.sum_eq_single ⟨i, hi'⟩]
      · rw [hn']
        cases β
        · rw [if_pos rfl, if_neg (by simp), add_zero]
        · rw [if_neg (by simp), if_pos rfl, zero_add]
      · intro k _ hk
        have hne : n ≠ node a k := by
          rw [hn']
          exact fun h => hk (hnodeinj a h).symm
        rw [if_neg (fun h => hne (Prod.ext_iff.mp h).1),
          if_neg (fun h => hne (Prod.ext_iff.mp h).1), add_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hval, hcval]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hidx : (sl j a).length - nref pr a + i = (freeSL (f j a)).length + i := by
      rw [hsllen, hnref, List.size_toArray]; omega
    have hget : (sl j a).getD ((freeSL (f j a)).length + i) (0, 0, 0) =
        ((((nodeList (aget pr.blks a) pr.M2).toArray.getD i 0 : ℕ) : ℤ),
          ((ref j).getD (refOff pr.blks pr.M2 a + 2 * i) 0 : ℝ) / 2 ^ 128,
          ((ref j).getD (refOff pr.blks pr.M2 a + 2 * i + 1) 0 : ℝ) / 2 ^ 128) := by
      rw [hsl]
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      unfold refSL
      rw [List.getElem?_ofFn, dif_pos (show i < (nodeList (aget pr.blks a) pr.M2).toArray.size
        from hi'), Option.getD_some]
    rw [hidx, hget, hcv]
    cases β <;> simp
  · show (xr a : (S.fam a).Node × Bool → ℝ) p = 0
    rw [hxrap]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : p.1 ≠ node a i := by
      intro h
      have h1 := hnodev a i
      rw [← h] at h1
      have h2 := (mem_nodeList.mp (hnd a i)).2.1
      have h3 : (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) ≤
          2 * pr.M2 := by exact_mod_cast h2
      rw [h1] at hp
      linarith
    rw [if_neg (fun h => hne (Prod.ext_iff.mp h).1),
      if_neg (fun h => hne (Prod.ext_iff.mp h).1), add_zero]

end SQC
