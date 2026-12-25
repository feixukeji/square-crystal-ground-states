import SQ.Num.System
import SQ.Num.Tail2

/-!
# From the checks to the certificate: invertibility and sign conditions
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-! ### Coordinates of the finite block -/

lemma mem_coords {blks : Array Blk} {M a m2 : ℕ} {β : Bool} :
    (a, m2, β) ∈ coords blks M ↔ a < blks.size ∧ m2 ∈ nodeList (aget blks a) M := by
  unfold coords
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha', h⟩
    rw [List.mem_flatMap] at h
    obtain ⟨m', hm', h⟩ := h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact ⟨List.mem_range.mp ha', hm'⟩
  · rintro ⟨ha, hm⟩
    refine ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr ⟨m2, hm, ?_⟩⟩
    cases β <;> simp

lemma nodup_coords (blks : Array Blk) (M : ℕ) : (coords blks M).Nodup := by
  unfold coords
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun m2 _ => by simp, ?_⟩
    refine (nodup_nodeList (aget blks a) M).imp (fun {x y} h => ?_)
    intro p hp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with h' | h' <;>
      simp only [Prod.mk.injEq, true_and] at h' <;> exact h h'.1
  · refine List.nodup_range.imp (fun {a b} h => ?_)
    intro p hp hq
    rw [List.mem_flatMap] at hp hq
    obtain ⟨m', _, hp⟩ := hp
    obtain ⟨m'', _, hq⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    apply h
    rcases hp with rfl | rfl <;> rcases hq with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> exact h'.1

/-! ### Reference coefficients -/

/-- number of reference nodes of block `a` -/
def nref (pr : Prob) (a : ℕ) : ℕ := (nodeList (aget pr.blks a) pr.M2).length

/-- the reference coefficient of parameter order `j` at the `i`-th node -/
noncomputable def refC (P : Setup pr q S) (j : ℕ) (a : Fin m) (i : ℕ) (β : Bool) : ℝ :=
  let s := (P.sl j a).getD ((P.sl j a).length - nref pr a + i) (0, 0, 0)
  if β then s.2.2 else s.2.1

/-- the reference solution is given by the last entries of the lists -/
structure RefOk (P : Setup pr q S) : Prop where
  len : ∀ j < pr.lists.size, ∀ a : Fin m, nref pr a ≤ (P.sl j a).length
  node : ∀ (a : Fin m), ∀ i < nref pr a, ∀ n : (S.fam a).Node,
    Family.nval n = ((nodeList (aget pr.blks a) pr.M2).getD i 0 : ℝ) / 2 → ∀ β,
    P.xr a (n, β) = ∑ j ∈ Finset.range pr.lists.size, P.u ^ j * refC P j a i β
  zero : ∀ (a : Fin m) (p : (S.fam a).Node × Bool), (pr.M2 : ℝ) < Family.nval p.1 → P.xr a p = 0

/-- `∑_{n > M2} (|t(n)| + |t'(n)|)` -/
def TailOk (pr : Prob) (T : Tgt) (tj : Fin m → ℕ → ℝ → ℝ) : Prop :=
  ∀ (a : Fin m) (l : List ℕ), l.Nodup → (∀ t ∈ l, 2 * pr.M2 < t) →
    (l.map (fun t : ℕ => |tj a 0 ((t : ℝ) / 2)| + |tj a 1 ((t : ℝ) / 2)|)).sum * 2 ^ 128 ≤
      (T.tail a pr.M2 : ℝ)

/-! ### The data of the finite block -/

section Block
variable (P : Setup pr q S)
include P

lemma coord_mem (g : Fin (coords pr.blks pr.M).length) :
    ((coords pr.blks pr.M)[g]).1 < m ∧
    ((coords pr.blks pr.M)[g]).2.1 ∈ nodeList (aget pr.blks ((coords pr.blks pr.M)[g]).1) pr.M := by
  have h : (coords pr.blks pr.M)[g] ∈ coords pr.blks pr.M := List.getElem_mem _
  set c := (coords pr.blks pr.M)[g] with hc
  obtain ⟨a, m2, β⟩ := c
  rw [mem_coords, P.size] at h
  exact h

noncomputable def ca (g : Fin (coords pr.blks pr.M).length) : Fin m :=
  ⟨((coords pr.blks pr.M)[g]).1, (coord_mem P g).1⟩

noncomputable def cnode (g : Fin (coords pr.blks pr.M).length) : (S.fam (ca P g)).Node :=
  (exists_node (P.fam (ca P g)) (coord_mem P g).2).choose

lemma cnode_spec (g : Fin (coords pr.blks pr.M).length) :
    Family.nval (cnode P g) = (((coords pr.blks pr.M)[g]).2.1 : ℝ) / 2 ∧
    (Family.nres (cnode P g)).val = riOf (aget pr.blks (ca P g)) ((coords pr.blks pr.M)[g]).2.1 :=
  (exists_node (P.fam (ca P g)) (coord_mem P g).2).choose_spec

/-- the unknown addressed by the coordinate `g` -/
noncomputable def key (g : Fin (coords pr.blks pr.M).length) :
    Σ a : Fin m, (S.fam a).Node × Bool :=
  ⟨ca P g, (cnode P g, ((coords pr.blks pr.M)[g]).2.2)⟩

lemma key_injective : Function.Injective (key P) := by
  intro g h e
  have e1 : ca P g = ca P h := congrArg Sigma.fst e
  have e2 : ((coords pr.blks pr.M)[g]).2.2 = ((coords pr.blks pr.M)[h]).2.2 := by
    have := congrArg (fun k : Σ a : Fin m, (S.fam a).Node × Bool => k.2.2) e
    exact this
  have e3 : ((coords pr.blks pr.M)[g]).2.1 = ((coords pr.blks pr.M)[h]).2.1 := by
    have h1 := (cnode_spec P g).1
    have h2 := (cnode_spec P h).1
    have h3 : Family.nval (cnode P g) = Family.nval (cnode P h) := by
      have := congrArg (fun k : Σ a : Fin m, (S.fam a).Node × Bool => Family.nval k.2.1) e
      exact this
    rw [h1, h2] at h3
    have : (((coords pr.blks pr.M)[g]).2.1 : ℝ) = (((coords pr.blks pr.M)[h]).2.1 : ℝ) := by
      linarith
    exact_mod_cast this
  have e4 : (coords pr.blks pr.M)[g] = (coords pr.blks pr.M)[h] :=
    Prod.ext (congrArg Fin.val e1) (Prod.ext e3 e2)
  exact Fin.ext ((nodup_coords pr.blks pr.M).getElem_inj_iff.mp e4)

lemma key_surj (a : Fin m) (p : (S.fam a).Node × Bool) (h : Family.nval p.1 ≤ pr.M) :
    ∃ g, key P g = ⟨a, p⟩ := by
  obtain ⟨m2, hm2, e⟩ := node_mem (P.fam a) (P.blk a) pr.M p.1 h
  have hmem : ((a : ℕ), m2, p.2) ∈ coords pr.blks pr.M := by
    rw [mem_coords, P.size]
    exact ⟨a.2, hm2⟩
  obtain ⟨g, hg, eg⟩ := List.getElem_of_mem hmem
  refine ⟨⟨g, hg⟩, ?_⟩
  have eg' : (coords pr.blks pr.M)[(⟨g, hg⟩ : Fin (coords pr.blks pr.M).length)] =
      ((a : ℕ), m2, p.2) := eg
  have ha : ca P ⟨g, hg⟩ = a := Fin.ext (by unfold ca; simp only [eg'])
  have hn := (cnode_spec P ⟨g, hg⟩).1
  rw [eg'] at hn
  have hk : key P ⟨g, hg⟩ = ⟨ca P ⟨g, hg⟩, (cnode P ⟨g, hg⟩, p.2)⟩ := by
    unfold key; simp only [eg']
  rw [hk]
  clear hk
  generalize cnode P ⟨g, hg⟩ = nd at hn ⊢
  revert nd
  rw [ha]
  intro nd hn
  have : nd = p.1 := Family.nval_injective (by rw [hn, e])
  rw [this]

lemma key_le (g : Fin (coords pr.blks pr.M).length) :
    Family.nval (key P g).2.1 ≤ pr.M := by
  show Family.nval (cnode P g) ≤ pr.M
  rw [(cnode_spec P g).1]
  have h := (mem_nodeList.mp (coord_mem P g).2).2.1
  have : ((((coords pr.blks pr.M)[g]).2.1 : ℕ) : ℝ) ≤ 2 * pr.M := by exact_mod_cast h
  linarith

/-- the value and derivative of the dual kernel of the basis function of the coordinate `h`,
at `s` -/
noncomputable def kval (h : Fin (coords pr.blks pr.M).length) (i : ℕ) (s : ℝ) : ℝ :=
  (((serSpec (F := S.fam (key P h).1) 0).A (key P h).2).app
    (phi true (S.θ (key P h).1) (S.θ' (key P h).1) i s)).re

/-- the jet of `K` of the basis function `h` at the node of `g`, normalised -/
noncomputable def jetK (g h : Fin (coords pr.blks pr.M).length) : ℝ :=
  let F := S.fam (key P g).1
  let n := (key P g).2.1
  if (key P g).2.2 then
    (kval P h 1 (Family.nval n) - F.gam (Family.nres n) * kval P h 0 (Family.nval n)) /
      F.om (Family.nres n)
  else kval P h 0 (Family.nval n) / F.om (Family.nres n)

/-- the matrix `I + C·S` -/
noncomputable def Mg (g h : Fin (coords pr.blks pr.M).length) : ℝ :=
  (if g = h then 1 else 0) + S.coup (key P g).1 (key P h).1 * jetK P g h

/-- the semantic list of the basis function of a coordinate -/
noncomputable def unitS (m2 : ℕ) (β : Bool) : SEnt := ((m2 : ℤ), if β then 0 else 1,
  if β then 1 else 0)

omit P in
lemma listOk_unit {F : Family} {B : Blk} (hF : FamOk F B) {M m2 : ℕ} (β : Bool)
    (h : m2 ∈ nodeList B M) (hM : M ≤ 250) : ListOk F (unitList B m2 β) 0 [unitS m2 β] := by
  obtain ⟨h0, h1, hmem⟩ := mem_nodeList.mp h
  obtain ⟨hk, hr⟩ := riOf_spec hmem
  have hkF : riOf B m2 < F.k := hF.k_eq.symm ▸ hk
  have hone : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  refine ⟨RB.mem_zero, ?_⟩
  unfold unitList
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  refine ⟨rfl, ⟨hkF, ((m2 / (2 * B.P) : ℕ) : ℤ), ?_⟩, ?_, ?_, ?_⟩
  · unfold unitS
    dsimp only
    rw [hF.r_eq ⟨riOf B m2, hkF⟩, hF.P_eq]
    dsimp only
    rw [hr]
    have h2 := Nat.mod_add_div m2 (2 * B.P)
    have h3 : ((m2 % (2 * B.P) : ℕ) : ℝ) + 2 * B.P * ((m2 / (2 * B.P) : ℕ) : ℝ) = m2 := by
      exact_mod_cast h2
    rw [Int.cast_natCast, Int.cast_natCast]
    push_cast at h3 ⊢
    linarith
  · cases β
    exacts [hone, RB.mem_zero]
  · cases β
    exacts [RB.mem_zero, hone]
  · unfold unitS
    simp only [Int.natAbs_natCast]
    omega

/-- the two dot products of an entry of the matrix -/
lemma mem_raw (hM : pr.M ≤ 250) (g h : Fin (coords pr.blks pr.M).length) (i : ℕ) (hi : i ≤ 1) :
    let b := (key P h).1
    let Sp := mkSpec q (aget pr.blks b)
    let col := mkCol pr.blks (mkSpecs q pr.blks) ((coords pr.blks pr.M)[h])
    let cn := 2048 * ((coords pr.blks pr.M)[g]).2.1
    let kv := kvAt Sp cn (decide (i = 1))
    ((dotBall kv col.gv (rowStat kv) (rowStat col.gv) Sp.npt).widen
      (qErr Sp col.G true cn 4096)).Mem (kval P h i (Family.nval (key P g).2.1)) := by
  intro b Sp col cn kv
  set B := aget pr.blks b with hB
  have hF : FamOk (S.fam b) B := P.fam b
  have hS : SpecOk (S.fam b) B q Sp := specOk_env P b
  set c := (coords pr.blks pr.M)[h] with hc
  have hb : c.1 = (b : ℕ) := rfl
  have hspec : aget (mkSpecs q pr.blks) c.1 = Sp := by
    rw [hb]; exact spec_env P b
  have hmem : c.2.1 ∈ nodeList B pr.M := (coord_mem P h).2
  set L := unitList B c.2.1 c.2.2 with hL
  have hLo := listOk_unit hF c.2.2 hmem hM
  set sl : List SEnt := [unitS c.2.1 c.2.2] with hsl
  have hgv : col.gv = memo Sp.npt (fun r => CB.mulRB (aget Sp.wt r)
      (densAt Sp (L.ent.map prepEnt) r)) := by
    show (mkCol pr.blks (mkSpecs q pr.blks) c).gv = _
    unfold mkCol
    dsimp only
    rw [hspec, hb]
  have hG : col.G = gOf Sp L := by
    show (mkCol pr.blks (mkSpecs q pr.blks) c).G = _
    unfold mkCol
    dsimp only
    rw [hspec, hb]
  set s := Family.nval (key P g).2.1 with hs
  have hsn : s = ((cn : ℕ) : ℝ) / 4096 := by
    have : s = (((coords pr.blks pr.M)[g]).2.1 : ℝ) / 2 := (cnode_spec P g).1
    rw [this]
    show _ = (((2048 * ((coords pr.blks pr.M)[g]).2.1 : ℕ)) : ℝ) / 4096
    push_cast; ring
  have hcn : cn < 2 ^ 20 := by
    have h1 := (mem_nodeList.mp (coord_mem P g).2).2.1
    show 2048 * ((coords pr.blks pr.M)[g]).2.1 < 2 ^ 20
    have : ((coords pr.blks pr.M)[g]).2.1 ≤ 1000 := by omega
    omega
  set θ := thR B with hθ
  set θ' := thR' B with hθ'
  set μ := muS (S.fam b) B q 0 sl with hμ
  have hnpt : Sp.npt = B.k * B.sub * nQ := hS.npt
  have hgvm : ∀ r < Sp.npt, (aget col.gv r).Mem (μ r) := by
    intro r hr
    rw [hgv, aget_memo _ hr, hμ]
    unfold muS
    rw [if_pos (hnpt ▸ hr)]
    exact CB.mem_mulRB (hS.wt r hr) (mem_densAt hF hS hLo (hnpt ▸ hr))
  have hkvm : ∀ r < Sp.npt, (aget kv r).Mem (phi true θ θ' i s (qc0 B q r)) := by
    intro r hr
    have hr' : r < Sp.ntot := by rw [hS.ntot]; rw [hnpt] at hr; omega
    have h1 := CB.mem_mul (hS.lam r hr') (hS.pz r hr' cn hcn)
    have h2 := CB.mem_mulI (CB.mem_mul h1 (CB.mem_mulRB mem_piR (hS.z r hr')))
    have hsn' : (((cn : ℕ) : ℝ) / 4096 : ℝ) = s := hsn.symm
    rw [hsn'] at h1 h2
    show (aget (kvAt Sp cn (decide (i = 1))) r).Mem _
    unfold kvAt
    rw [aget_memo _ hr]
    interval_cases i
    · simp only [show decide ((0 : ℕ) = 1) = false by rfl, Bool.false_eq_true, if_false]
      refine cast (congrArg _ ?_) h1
      unfold phi phiC
      rw [← hθ, ← hθ']
      simp
    · simp only [decide_true, if_true]
      refine cast (congrArg _ ?_) h2
      unfold phi phiC
      rw [← hθ, ← hθ']
      simp [Nat.factorial]
      ring
  have hkvs : kv.size = Sp.npt := by
    show (kvAt Sp cn (decide (i = 1))).size = _
    unfold kvAt memo; rw [Array.size_ofFn]
  have hgvs : col.gv.size = Sp.npt := by rw [hgv]; unfold memo; rw [Array.size_ofFn]
  have hdot := mem_dot kv col.gv Sp.npt hkvs hgvs (fun r => phi true θ θ' i s (qc0 B q r)) μ
    hkvm hgvm
  have herr := quad_err hF (P.blk b) P.quad hS hLo true i cn 4096
  rw [← hθ, ← hθ', ← hμ, ← hsn] at herr
  have hρ : ((4096 : ℕ) : ℝ) / 4096 = 1 := by norm_num
  rw [hρ, one_pow, mul_one] at herr
  refine RB.mem_widen _ hdot ?_
  have hsum : ∑ r ∈ Finset.range Sp.npt, (phi true θ θ' i s (qc0 B q r) * μ r).re =
      (∑ r ∈ Finset.range Sp.ntot, μ r * phi true θ θ' i s (qc0 B q r)).re := by
    rw [Complex.re_sum]
    rw [← Finset.sum_range_add_sum_Ico _ (show Sp.npt ≤ Sp.ntot by rw [hS.ntot, hnpt]; omega)]
    have h0 : ∑ r ∈ Finset.Ico Sp.npt Sp.ntot, (μ r * phi true θ θ' i s (qc0 B q r)).re = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have h1 := (Finset.mem_Ico.mp hr).1
      rw [hμ]
      unfold muS atomMu
      rw [if_neg (by rw [hnpt] at h1; omega), mul_zero, ite_self, Complex.ofReal_zero, zero_mul,
        zero_mul, Complex.zero_re]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl (fun r _ => by rw [mul_comm])
  have hsv : (sval (S.fam b) 0 sl (phi true θ θ' i s)).re = kval P h i s := by
    unfold kval sval
    rw [Complex.ofReal_zero, zero_mul, zero_add, hsl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hθa : S.θ (key P h).1 = θ := P.th b
    have hθb : S.θ' (key P h).1 = θ' := P.th' b
    rw [hθa, hθb]
    have hn : Family.nval (key P h).2.1 = ((c.2.1 : ℤ) : ℝ) / 2 := by
      have := (cnode_spec P h).1
      rw [Int.cast_natCast]
      exact this
    have hβ : (key P h).2.2 = c.2.2 := rfl
    have hA : ((serSpec (F := S.fam (key P h).1) 0).A (key P h).2) =
        if c.2.2 then (S.fam b).A1 (Family.nval (key P h).2.1)
        else (S.fam b).A2 (Family.nval (key P h).2.1) := rfl
    rw [hA, hn]
    unfold unitS
    cases c.2.2 <;> simp
  rw [hsum, hG, ← hsv, abs_sub_comm]
  exact herr

lemma coefOf_eq (a b : Fin m) : (coefOf (aget pr.terms a) b : ℝ) / 2 = S.coup a b := by
  obtain ⟨duals, et, hd, hnd, hsum⟩ := P.terms a
  have h := hsum (fun c => if c = b then 1 else 0)
  have hr : ∑ c, S.coup a c * (if c = b then (1 : ℝ) else 0) = S.coup a b := by
    simp
  rw [hr] at h
  have e : coefOf (aget pr.terms a) b = duals.foldl
      (fun acc tm => if tm.dual && tm.b == (b : ℕ) then tm.c2 else acc) 0 := by
    unfold coefOf
    rw [← Array.foldl_toList, et, List.foldl_cons]
    rfl
  have key : ∀ (l : List Term) (acc : ℤ), (∀ tm ∈ l, tm.dual = true ∧ tm.b < m) →
      (l.map (·.b)).Nodup → ((b : ℕ) ∈ l.map (·.b) → acc = 0) →
      ((l.foldl (fun acc tm => if tm.dual && tm.b == (b : ℕ) then tm.c2 else acc) acc : ℤ) : ℝ)
          / 2 =
        (acc : ℝ) / 2 + (l.map (fun tm => (tm.c2 : ℝ) / 2 *
          ext0 (fun c : Fin m => if c = b then (1 : ℝ) else 0) tm.b)).sum := by
    intro l
    induction l with
    | nil => intro acc _ _ _; simp
    | cons t l ih =>
      intro acc hl hn hacc
      have ht := hl t (List.mem_cons_self ..)
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      have hext : ext0 (fun c : Fin m => if c = b then (1 : ℝ) else 0) t.b =
          if t.b = (b : ℕ) then 1 else 0 := by
        unfold ext0
        rw [dif_pos ht.2]
        simp [Fin.ext_iff]
      rw [hext]
      by_cases hb : t.b = (b : ℕ)
      · have h1 : (t.dual && t.b == (b : ℕ)) = true := by rw [ht.1, hb]; simp
        rw [if_pos h1, if_pos hb, mul_one]
        have h0 : acc = 0 := hacc (by rw [List.map_cons, hb]; exact List.mem_cons_self ..)
        rw [ih t.c2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2
          (fun h => absurd (hb ▸ h) hn.1), h0, Int.cast_zero, zero_div, zero_add]
      · have h1 : (t.dual && t.b == (b : ℕ)) = false := by rw [ht.1]; simpa using hb
        rw [h1, if_neg Bool.false_ne_true, if_neg hb, mul_zero, zero_add]
        exact ih acc (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2
          (fun h => hacc (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h))
  rw [e, key duals 0 hd hnd (fun _ => rfl), Int.cast_zero, zero_div, zero_add]
  exact h

/-- soundness of the matrix -/
lemma mem_matrix (hM : pr.M ≤ 250)
    (hom : ∀ a : Fin m, ∀ x ∈ (omegaData (mkSpec q (aget pr.blks a))).toList, x.2.2.2 = true)
    (g h : Fin (coords pr.blks pr.M).length) :
    Mem40 (((mkMatrix q pr).getD g.val #[]).getD h.val RB.zero) (Mg P g h) := by
  set cs := (coords pr.blks pr.M).toArray with hcs
  set specs := mkSpecs q pr.blks with hspecs
  set om := specs.map omegaData with homd
  set cols := cs.map (mkCol pr.blks specs) with hcols
  set cg := (coords pr.blks pr.M)[g] with hcg
  set ch := (coords pr.blks pr.M)[h] with hch
  have hcsn : cs.size = (coords pr.blks pr.M).length := by rw [hcs, List.size_toArray]
  have hcsg : cs.getD g.val (0, 0, false) = cg := by
    rw [hcs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem g.2]
    rfl
  have hrow : (mkMatrix q pr).getD g.val #[] = rowAt pr specs om cols g.val cg := by
    show (memo cs.size (fun i => rowAt pr specs om cols i (cs.getD i (0, 0, false)))).getD g.val #[]
      = _
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (hcsn.symm ▸ g.2),
      Option.getD_some]
    dsimp only
    rw [hcsg]
  have hcolsn : cols.size = (coords pr.blks pr.M).length := by rw [hcols, Array.size_map, hcsn]
  have hcol : aget cols h.val = mkCol pr.blks specs ch := by
    unfold aget
    rw [hcols, Array.getD_eq_getD_getElem?, Array.getElem?_map, hcs, List.getElem?_toArray,
      List.getElem?_eq_getElem h.2]
    rfl
  set a := (key P g).1 with ha
  set b := (key P h).1 with hb
  have hcga : cg.1 = (a : ℕ) := rfl
  have hcha : ch.1 = (b : ℕ) := rfl
  have hsize : specs.size = m := by
    rw [hspecs]; show (pr.blks.map (mkSpec q)).size = m
    rw [Array.size_map, P.size]
  have hsp : ∀ c : Fin m, aget specs c = mkSpec q (aget pr.blks c) := fun c => spec_env P c
  set cn := 2048 * cg.2.1 with hcn
  have hkv : ∀ γ : Bool, (memo specs.size (fun c => if γ then kvAt (aget specs c) cn true
      else #[])).getD b #[] = if γ then kvAt (mkSpec q (aget pr.blks b)) cn true else #[] := by
    intro γ
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (hsize.symm ▸ b.2),
      Option.getD_some]
    dsimp only
    rw [hsp b]
  have hkv0 : (memo specs.size (fun c => kvAt (aget specs c) cn false)).getD b #[] =
      kvAt (mkSpec q (aget pr.blks b)) cn false := by
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (hsize.symm ▸ b.2),
      Option.getD_some]
    dsimp only
    rw [hsp b]
  have hmap : ∀ (f : ℕ → Array CB), ((memo specs.size f).map rowStat).getD b (0, 0) =
      rowStat ((memo specs.size f).getD b #[]) := by
    intro f
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_ofFn, dif_pos (hsize.symm ▸ b.2)]
    rfl
  set o := (aget om a).getD (riOf (aget pr.blks a) cg.2.1) (RB.zero, RB.zero, 0, false) with ho
  have hoa : aget om a = omegaData (mkSpec q (aget pr.blks a)) := by
    rw [homd]
    rw [aget_blks_map specs omegaData (hsize.symm ▸ a.2), hsp a]
  set n := (key P g).2.1 with hn
  have hres := (cnode_spec P g).2
  have hres' : (Family.nres n).val = riOf (aget pr.blks a) cg.2.1 := hres
  have homg := mem_omegaData (P.fam a) (P.blk a) P.quad (P.den a) (Family.nres n)
  have hposo : ((omegaData (mkSpec q (aget pr.blks a))).getD (Family.nres n).val
      (RB.zero, RB.zero, 0, false)).2.2.2 = true := by
    have hlt : (Family.nres n).val < (omegaData (mkSpec q (aget pr.blks a))).size := by
      have e : (omegaData (mkSpec q (aget pr.blks a))).size = (aget pr.blks a).k := by
        unfold omegaData memo
        dsimp only
        rw [Array.size_ofFn]
        rfl
      rw [e, ← (P.fam a).k_eq]
      exact (Family.nres n).2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    exact hom a _ (Array.getElem_mem_toList hlt)
  obtain ⟨hiv, hga, -⟩ := homg hposo
  have eo : (omegaData (mkSpec q (aget pr.blks a))).getD (Family.nres n).val
      (RB.zero, RB.zero, 0, false) = o := by rw [ho, hoa, hres']
  rw [eo] at hiv hga
  have hr0 := mem_raw P hM g h 0 zero_le_one
  have hr1 := mem_raw P hM g h 1 le_rfl
  simp only [show decide ((0 : ℕ) = 1) = false by rfl, decide_true] at hr0 hr1
  have hc2 := coefOf_eq P a b
  have hr00 := RB.mem_mulInt (coefOf (aget pr.terms a) b) hr0
  have hr10 := RB.mem_mulInt (coefOf (aget pr.terms a) b) hr1
  rw [← hspecs, ← hch, ← hcg, ← hcn, ← hb, ← hn] at hr00 hr10
  have hβ : (key P g).2.2 = cg.2.2 := rfl
  set v : RB := if cg.2.2 then
      ((RB.mulInt (coefOf (aget pr.terms a) b) ((dotBall (kvAt (mkSpec q (aget pr.blks b)) cn true)
          (mkCol pr.blks specs ch).gv (rowStat (kvAt (mkSpec q (aget pr.blks b)) cn true))
          (rowStat (mkCol pr.blks specs ch).gv) (mkSpec q (aget pr.blks b)).npt).widen
          (qErr (mkSpec q (aget pr.blks b)) (mkCol pr.blks specs ch).G true cn 4096)) -
        o.2.1 * RB.mulInt (coefOf (aget pr.terms a) b)
          ((dotBall (kvAt (mkSpec q (aget pr.blks b)) cn false) (mkCol pr.blks specs ch).gv
            (rowStat (kvAt (mkSpec q (aget pr.blks b)) cn false))
            (rowStat (mkCol pr.blks specs ch).gv) (mkSpec q (aget pr.blks b)).npt).widen
            (qErr (mkSpec q (aget pr.blks b)) (mkCol pr.blks specs ch).G true cn 4096))) *
        o.1).divNat 2
    else (RB.mulInt (coefOf (aget pr.terms a) b)
        ((dotBall (kvAt (mkSpec q (aget pr.blks b)) cn false) (mkCol pr.blks specs ch).gv
          (rowStat (kvAt (mkSpec q (aget pr.blks b)) cn false))
          (rowStat (mkCol pr.blks specs ch).gv) (mkSpec q (aget pr.blks b)).npt).widen
          (qErr (mkSpec q (aget pr.blks b)) (mkCol pr.blks specs ch).G true cn 4096)) *
        o.1).divNat 2 with hv
  have hvm : v.Mem (S.coup a b * jetK P g h) := by
    have hjet : jetK P g h = if cg.2.2 then
          (kval P h 1 (Family.nval n) - (S.fam a).gam (Family.nres n) *
            kval P h 0 (Family.nval n)) / (S.fam a).om (Family.nres n)
        else kval P h 0 (Family.nval n) / (S.fam a).om (Family.nres n) := rfl
    rw [hjet, hv]
    cases cg.2.2
    · simp only [Bool.false_eq_true, if_false]
      have h1 := RB.mem_divNat (k := 2) (by norm_num) (RB.mem_mul hr00 hiv)
      refine cast (congrArg _ ?_) h1
      rw [← hc2, div_eq_mul_inv (kval P h 0 (Family.nval n))]
      push_cast; ring
    · simp only [if_true]
      have h1 := RB.mem_divNat (k := 2) (by norm_num)
        (RB.mem_mul (RB.mem_sub hr10 (RB.mem_mul hga hr00)) hiv)
      refine cast (congrArg _ ?_) h1
      rw [← hc2, div_eq_mul_inv (kval P h 1 (Family.nval n) - _)]
      push_cast; ring
  set w : RB := ⟨v.mid >>> (88 : ℕ), (v.rad >>> (88 : ℕ)) + 2⟩ with hw
  have hwm : Mem40 w (S.coup a b * jetK P g h) := mem40_shift hvm
  have hentry : ((mkMatrix q pr).getD g.val #[]).getD h.val RB.zero =
      if h.val = g.val then w + ⟨1099511627776, 0⟩ else w := by
    rw [hrow]
    unfold rowAt
    dsimp only
    unfold memo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (hcolsn.symm ▸ h.2),
      Option.getD_some]
    dsimp only
    simp only [hcol, show (mkCol pr.blks specs ch).b = (b : ℕ) from rfl, hsp b, ← hcn]
    have e1 := hkv0
    have e2 := hkv cg.2.2
    have e3 := hmap (fun c => kvAt (aget specs c) cn false)
    have e4 := hmap (fun c => if cg.2.2 then kvAt (aget specs c) cn true else #[])
    unfold memo at e1 e2 e3 e4
    simp only [hcga, e3, e4, e1, e2, ← ho]
    rw [hw, hv]
    clear hv hvm hwm hw
    cases hγ : cg.2.2 <;> simp [hγ]
  rw [hentry]
  unfold Mg
  by_cases e : g = h
  · rw [if_pos (congrArg Fin.val e).symm, if_pos e, ← ha, ← hb]
    unfold Mem40 at hwm ⊢
    have h1 : (w + ⟨1099511627776, 0⟩ : RB).mid = w.mid + 1099511627776 := rfl
    have h2 : (w + ⟨1099511627776, 0⟩ : RB).rad = w.rad + 0 := rfl
    rw [h1, h2, add_zero]
    have h3 : ((1099511627776 : ℤ) : ℝ) = 2 ^ 40 := by norm_num
    rw [Int.cast_add, h3]
    have e4 : (1 + S.coup a b * jetK P g h) * 2 ^ 40 - ((w.mid : ℝ) + 2 ^ 40) =
        S.coup a b * jetK P g h * 2 ^ 40 - (w.mid : ℝ) := by ring
    rw [e4]; exact hwm
  · rw [if_neg (fun h' => e (Fin.ext h'.symm)), if_neg e, zero_add, ← ha, ← hb]
    exact hwm

end Block

end SQC
