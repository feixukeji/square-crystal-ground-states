import SQ.Num.Tail

/-!
# Soundness of the tail check
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {F : Family} {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-! ### Low and high lists -/

def lowS (nlow : ℕ) (sl : List SEnt) : List SEnt := sl.filter (fun s => decide (s.1 ≤ 2 * (nlow : ℤ)))
def highS (nlow : ℕ) (sl : List SEnt) : List SEnt := sl.filter (fun s => decide (2 * (nlow : ℤ) < s.1))

lemma forall₂_filter {β γ : Type} {R : β → γ → Prop} {p : β → Bool} {p' : γ → Bool}
    (h : ∀ b c, R b c → p b = p' c) {l : List β} {l' : List γ} (hl : List.Forall₂ R l l') :
    List.Forall₂ R (l.filter p) (l'.filter p') := by
  induction hl with
  | nil => simp
  | cons hbc _ ih =>
    rw [List.filter_cons, List.filter_cons, h _ _ hbc]
    split
    · exact List.Forall₂.cons hbc ih
    · exact ih

lemma listOk_high {L : CList} {C : ℝ} {sl : List SEnt} (h : ListOk F L C sl) (nlow : ℕ) :
    ListOk F (highList L nlow) 0 (highS nlow sl) := by
  refine ⟨RB.mem_zero, ?_⟩
  unfold highList highS
  rw [Array.toList_filter]
  exact forall₂_filter (fun b c hbc => by rw [hbc.m2]) h.ent

lemma sval_split (C : ℝ) (sl : List SEnt) (nlow : ℕ) (Φ : ℝ → ℂ) :
    sval F C sl Φ = sval F C (lowS nlow sl) Φ + sval F 0 (highS nlow sl) Φ := by
  unfold sval lowS highS
  set g : SEnt → ℂ := fun s => (s.2.1 : ℂ) * (F.A2 ((s.1 : ℝ) / 2)).app Φ
    + (s.2.2 : ℂ) * (F.A1 ((s.1 : ℝ) / 2)).app Φ with hg
  have h : (sl.map g).sum = ((sl.filter (fun s => decide (s.1 ≤ 2 * (nlow : ℤ)))).map g).sum +
      ((sl.filter (fun s => decide (2 * (nlow : ℤ) < s.1))).map g).sum := by
    induction sl with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a.1 ≤ 2 * (nlow : ℤ)
      · rw [List.filter_cons_of_pos (by simpa using ha),
          List.filter_cons_of_neg (by simpa using ha), List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons]
        ring
      · rw [List.filter_cons_of_neg (by simpa using ha),
          List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons]
        ring
  rw [h]
  push_cast
  ring

/-- `R(u) = C + ∑ c z² + d z`, `z = u/(1 - n u)` -/
noncomputable def Ru (C : ℝ) (sl : List SEnt) (u : ℝ) : ℝ :=
  C + (sl.map (fun s => s.2.1 * (u / (1 - (s.1 : ℝ) / 2 * u)) ^ 2
    + s.2.2 * (u / (1 - (s.1 : ℝ) / 2 * u)))).sum

noncomputable def dRu (sl : List SEnt) (u : ℝ) : ℝ :=
  (sl.map (fun s => 2 * (s.2.1 * (u * ((1 - (s.1 : ℝ) / 2 * u)⁻¹) ^ 3))
    + s.2.2 * ((1 - (s.1 : ℝ) / 2 * u)⁻¹) ^ 2)).sum

lemma hasDerivAt_Ru (C : ℝ) (sl : List SEnt) {u : ℝ} (h : ∀ s ∈ sl, 1 - (s.1 : ℝ) / 2 * u ≠ 0) :
    HasDerivAt (Ru C sl) (dRu sl u) u := by
  unfold Ru dRu
  refine HasDerivAt.const_add C ?_
  induction sl with
  | nil => simpa using hasDerivAt_const u (0 : ℝ)
  | cons a l ih =>
    have hne := h a (List.mem_cons_self ..)
    set n : ℝ := (a.1 : ℝ) / 2 with hn
    have hz : HasDerivAt (fun u : ℝ => u / (1 - n * u)) (((1 - n * u)⁻¹) ^ 2) u := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - n * u) (-n) u := by
        simpa using ((hasDerivAt_id u).const_mul n).const_sub 1
      refine ((hasDerivAt_id u).div h1 hne).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have h1 := ((hz.pow 2).const_mul a.2.1).add (hz.const_mul a.2.2)
    have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have e : (fun u => (List.map (fun s : SEnt => s.2.1 * (u / (1 - (s.1 : ℝ) / 2 * u)) ^ 2 +
          s.2.2 * (u / (1 - (s.1 : ℝ) / 2 * u))) (a :: l)).sum) =
        fun u => (a.2.1 * (u / (1 - n * u)) ^ 2 + a.2.2 * (u / (1 - n * u))) +
          (l.map (fun s : SEnt => s.2.1 * (u / (1 - (s.1 : ℝ) / 2 * u)) ^ 2 +
            s.2.2 * (u / (1 - (s.1 : ℝ) / 2 * u)))).sum := by
      funext v; rw [List.map_cons, List.sum_cons]
    rw [e, List.map_cons, List.sum_cons]
    refine (h1.add h2).congr_deriv ?_
    rw [← hn]
    congr 1
    congr 1
    rw [div_eq_mul_inv]
    push_cast
    ring

/-! ### One piece of the `R` check -/

set_option maxHeartbeats 1000000 in
lemma rPiece_sound (P : Setup pr q S) (a : Fin m) (Sstar nlow : ℕ) (hS : 0 < Sstar)
    (rmin : RB) (vlo vhi : ℕ) (hc : rPiece pr a Sstar nlow rmin vlo vhi = true)
    {ρmin : ℝ} (hrm : rmin.Mem ρmin) :
    ∀ u ∈ Icc ((vlo : ℝ) / (Sstar * 1048576)) ((vhi : ℝ) / (Sstar * 1048576)),
      ρmin ≤ (pr.sgn.getD a 1 : ℝ) * ∑ j ∈ Finset.range pr.lists.size,
        P.u ^ j * Ru (P.C j a) (lowS nlow (P.sl j a)) u := by
  unfold rPiece at hc
  dsimp only at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hok, hc⟩ := hc
  set J := pr.lists.size with hJ
  set den : ℕ := Sstar * 1048576 with hden
  have hden0 : 0 < den := Nat.mul_pos hS (by norm_num)
  intro u hu
  have hdenR : ((den : ℕ) : ℝ) = (Sstar : ℝ) * 1048576 := by rw [hden]; push_cast; ring
  rw [← hdenR] at hu
  have hdpos : (0 : ℝ) < den := by exact_mod_cast hden0
  set u0 : ℝ := ((vlo + vhi : ℕ) : ℝ) / (2 * den) with hu0d
  set h : ℝ := ((vhi : ℝ) - vlo) / (2 * den) with hhd
  have hlohi : vlo ≤ vhi := by
    have := (div_le_div_iff_of_pos_right hdpos).mp (hu.1.trans hu.2)
    exact_mod_cast this
  have hh0 : 0 ≤ h := by
    rw [hhd]
    have : (vlo : ℝ) ≤ vhi := by exact_mod_cast hlohi
    have h1 : 0 ≤ (vhi : ℝ) - vlo := by linarith
    positivity
  have hu0m : (RB.ofFrac ((vlo + vhi : ℕ) : ℤ) (2 * den)).Mem u0 := by
    have h1 := RB.mem_ofFrac ((vlo + vhi : ℕ) : ℤ) (q := 2 * den) (by omega)
    refine cast (congrArg _ ?_) h1
    rw [hu0d, Int.cast_natCast]; push_cast; ring
  have hhm : (RB.ofFrac ((vhi - vlo : ℕ) : ℤ) (2 * den)).Mem h := by
    have h1 := RB.mem_ofFrac ((vhi - vlo : ℕ) : ℤ) (q := 2 * den) (by omega)
    refine cast (congrArg _ ?_) h1
    rw [hhd, Int.cast_natCast, Nat.cast_sub hlohi]; push_cast; ring
  set u0b := RB.ofFrac ((vlo + vhi : ℕ) : ℤ) (2 * den) with hu0b
  set hb := RB.ofFrac ((vhi - vlo : ℕ) : ℤ) (2 * den) with hhb
  set box : RB := ⟨u0b.mid, u0b.rad + hb.absHi⟩ with hbox
  have hboxm : ∀ ξ, |ξ - u0| ≤ h → box.Mem ξ := by
    intro ξ hξ
    have h1 := hu0m
    have h2 := abs_le_absHi_nat hhm
    rw [abs_of_nonneg hh0] at h2
    unfold RB.Mem at h1 ⊢
    rw [hbox]
    dsimp only
    have e : ξ * 2 ^ 128 - (u0b.mid : ℝ) = (ξ - u0) * 2 ^ 128 + (u0 * 2 ^ 128 - u0b.mid) := by ring
    rw [e, Nat.cast_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), add_comm (u0b.rad : ℝ)]
    exact add_le_add ((mul_le_mul_of_nonneg_right hξ (by positivity)).trans h2) h1
  have huu0 : |u - u0| ≤ h := by
    have h1 := hu.1
    have h2 := hu.2
    have e1 : u0 - h = (vlo : ℝ) / den := by rw [hu0d, hhd]; push_cast; field_simp; ring
    have e2 : u0 + h = (vhi : ℝ) / den := by rw [hu0d, hhd]; push_cast; field_simp; ring
    rw [abs_le]; constructor <;> linarith
  -- the values of one parameter order
  set vals := memo J (fun j => (aget (aget pr.lists j) a).ent.foldl (rStep nlow u0b box)
    ((aget (aget pr.lists j) a).C, RB.zero, true)) with hvals
  have hentry : ∀ j < J, (aget vals j).2.2 = true →
      (aget vals j).1.Mem (Ru (P.C j a) (lowS nlow (P.sl j a)) u0) ∧
      ∀ ξ, |ξ - u0| ≤ h → (aget vals j).2.1.Mem (dRu (lowS nlow (P.sl j a)) ξ) ∧
        ∀ s ∈ lowS nlow (P.sl j a), 1 - (s.1 : ℝ) / 2 * ξ ≠ 0 := by
    intro j hj
    have hL := P.list j hj a
    rw [hvals, aget_memo _ hj, ← Array.foldl_toList]
    set step := rStep nlow u0b box with hstep
    have key : ∀ (l : List Ent) (sl : List SEnt), List.Forall₂ (EntOk (S.fam a)) l sl →
        ∀ (acc : RB × RB × Bool) (v : ℝ) (dv : ℝ → ℝ), acc.1.Mem v →
          (∀ ξ, |ξ - u0| ≤ h → acc.2.1.Mem (dv ξ)) → (l.foldl step acc).2.2 = true →
          acc.2.2 = true ∧
          (l.foldl step acc).1.Mem (v + ((lowS nlow sl).map (fun s =>
            s.2.1 * (u0 / (1 - (s.1 : ℝ) / 2 * u0)) ^ 2
              + s.2.2 * (u0 / (1 - (s.1 : ℝ) / 2 * u0)))).sum) ∧
          (∀ ξ, |ξ - u0| ≤ h → (l.foldl step acc).2.1.Mem (dv ξ + dRu (lowS nlow sl) ξ) ∧
            ∀ s ∈ lowS nlow sl, 1 - (s.1 : ℝ) / 2 * ξ ≠ 0) := by
      intro l sl hF
      induction hF with
      | nil =>
        intro acc v dv hv hd hp
        refine ⟨hp, by simpa [lowS] using hv, fun ξ hξ => ⟨by simpa [lowS, dRu] using hd ξ hξ,
          by simp [lowS]⟩⟩
      | @cons e s l sl he _ ih =>
        intro acc v dv hv hd hp
        rw [List.foldl_cons] at hp ⊢
        by_cases hlow : e.m2 ≤ 2 * (nlow : ℤ)
        · have hlow' : s.1 ≤ 2 * (nlow : ℤ) := he.m2 ▸ hlow
          have els : lowS nlow (s :: sl) = s :: lowS nlow sl := by
            unfold lowS; rw [List.filter_cons_of_pos (by simpa using hlow')]
          set n : ℝ := (s.1 : ℝ) / 2 with hn
          have hnm : (RB.ofFrac e.m2 2).Mem n := by
            have h1 := RB.mem_ofFrac e.m2 (q := 2) (by norm_num)
            refine cast (congrArg _ ?_) h1
            rw [hn, he.m2]; push_cast; ring
          have hone : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
          have hw0 : (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b).Mem (1 - n * u0) :=
            RB.mem_sub hone (RB.mem_mul hnm hu0m)
          have hw1 : ∀ ξ, |ξ - u0| ≤ h →
              (RB.ofInt 1 - RB.ofFrac e.m2 2 * box).Mem (1 - n * ξ) :=
            fun ξ hξ => RB.mem_sub hone (RB.mem_mul hnm (hboxm ξ hξ))
          -- positivity of both denominators follows from the final flag
          have hstepped : step acc e = (acc.1 + e.c * (u0b * RB.inv (RB.ofInt 1 -
                  RB.ofFrac e.m2 2 * u0b) * (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b)))
                + e.d * (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b)),
              acc.2.1 + RB.mulInt 2 (e.c * (box * (RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box))))
                + e.d * (RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box)),
              acc.2.2 && (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b).pos &&
                (RB.ofInt 1 - RB.ofFrac e.m2 2 * box).pos) := by
            show rStep nlow u0b box acc e = _
            unfold rStep
            rw [if_pos hlow]
          -- the flag of the new accumulator
          have hflag : (step acc e).2.2 = true := by
            have mono : ∀ (l : List Ent) (acc : RB × RB × Bool),
                (l.foldl step acc).2.2 = true → acc.2.2 = true := by
              intro l
              induction l with
              | nil => exact fun _ h => h
              | cons x l ih =>
                intro acc h
                have h1 := ih _ h
                change (rStep nlow u0b box acc x).2.2 = true at h1
                unfold rStep at h1
                split at h1
                · dsimp only at h1
                  simp only [Bool.and_eq_true] at h1
                  exact h1.1.1
                · exact h1
            exact mono _ _ hp
          rw [hstepped] at hflag
          dsimp only at hflag
          simp only [Bool.and_eq_true] at hflag
          obtain ⟨⟨hacc, hp0⟩, hp1⟩ := hflag
          have hpos0 := RB.pos_of_mem hw0 hp0
          have hinv0 := RB.mem_inv hw0 hp0
          have hz0 : (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b)).Mem
              (u0 / (1 - n * u0)) := by
            rw [div_eq_mul_inv]; exact RB.mem_mul hu0m hinv0
          have hv' : (acc.1 + e.c * (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b) *
                (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b)))
              + e.d * (u0b * RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * u0b))).Mem
              (v + s.2.1 * (u0 / (1 - n * u0)) ^ 2 + s.2.2 * (u0 / (1 - n * u0))) := by
            rw [sq]
            exact RB.mem_add (RB.mem_add hv (RB.mem_mul he.c (RB.mem_mul hz0 hz0)))
              (RB.mem_mul he.d hz0)
          set dv' : ℝ → ℝ := fun ξ => dv ξ + (2 * (s.2.1 * (ξ * ((1 - n * ξ)⁻¹) ^ 3))
            + s.2.2 * ((1 - n * ξ)⁻¹) ^ 2) with hdv'
          have hd' : ∀ ξ, |ξ - u0| ≤ h → (acc.2.1 + RB.mulInt 2 (e.c * (box *
                (RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box))))
              + e.d * (RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box) *
                  RB.inv (RB.ofInt 1 - RB.ofFrac e.m2 2 * box))).Mem (dv' ξ) := by
            intro ξ hξ
            have hi := RB.mem_inv (hw1 ξ hξ) hp1
            rw [hdv']
            dsimp only
            rw [← add_assoc]
            have e3 : ((1 - n * ξ)⁻¹) ^ 3 = (1 - n * ξ)⁻¹ * (1 - n * ξ)⁻¹ * (1 - n * ξ)⁻¹ := by
              ring
            have e2 : ((1 - n * ξ)⁻¹) ^ 2 = (1 - n * ξ)⁻¹ * (1 - n * ξ)⁻¹ := by ring
            rw [e3, e2]
            refine RB.mem_add (RB.mem_add (hd ξ hξ) ?_) (RB.mem_mul he.d (RB.mem_mul hi hi))
            have h2 := RB.mem_mulInt 2 (RB.mem_mul he.c (RB.mem_mul (hboxm ξ hξ)
              (RB.mem_mul (RB.mem_mul hi hi) hi)))
            refine cast (congrArg _ ?_) h2
            push_cast; ring
          have hne : ∀ ξ, |ξ - u0| ≤ h → 1 - n * ξ ≠ 0 :=
            fun ξ hξ => (RB.pos_of_mem (hw1 ξ hξ) hp1).ne'
          have hv'' : (step acc e).1.Mem
              (v + s.2.1 * (u0 / (1 - n * u0)) ^ 2 + s.2.2 * (u0 / (1 - n * u0))) := by
            rw [hstepped]; exact hv'
          have hd'' : ∀ ξ, |ξ - u0| ≤ h → (step acc e).2.1.Mem (dv' ξ) := by
            intro ξ hξ
            rw [hstepped]; exact hd' ξ hξ
          obtain ⟨-, r1, r2⟩ := ih (step acc e) _ dv' hv'' hd'' hp
          refine ⟨hacc, ?_, fun ξ hξ => ?_⟩
          · rw [els, List.map_cons, List.sum_cons]
            refine cast (congrArg _ ?_) r1
            rw [← hn]; ring
          · obtain ⟨s1, s2⟩ := r2 ξ hξ
            refine ⟨?_, ?_⟩
            · rw [els]
              refine cast (congrArg _ ?_) s1
              unfold dRu
              rw [List.map_cons, List.sum_cons, hdv']
              dsimp only
              rw [← hn]; ring
            · rw [els]
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hne ξ hξ
              · exact s2 t ht
        · have hlow' : ¬ s.1 ≤ 2 * (nlow : ℤ) := he.m2 ▸ hlow
          have els : lowS nlow (s :: sl) = lowS nlow sl := by
            unfold lowS; rw [List.filter_cons_of_neg (by simpa using hlow')]
          have hstepped : step acc e = acc := by
            show rStep nlow u0b box acc e = acc
            unfold rStep
            rw [if_neg hlow]
          rw [hstepped] at hp ⊢
          rw [els]
          exact ih acc v dv hv hd hp
    intro hp
    obtain ⟨-, r1, r2⟩ := key _ _ hL.ent ((aget (aget pr.lists j) a).C, RB.zero, true)
      (P.C j a) (fun _ => 0) hL.C (fun _ _ => RB.mem_zero) hp
    refine ⟨r1, fun ξ hξ => ?_⟩
    obtain ⟨s1, s2⟩ := r2 ξ hξ
    exact ⟨by simpa using s1, s2⟩
  have hflags : ∀ j < J, (aget vals j).2.2 = true := fun j hj => allUpto_spec hok j hj
  -- mean value theorem for every order
  have hmv : ∀ j < J, ∃ D : ℝ, (aget vals j).2.1.Mem D ∧
      Ru (P.C j a) (lowS nlow (P.sl j a)) u =
        Ru (P.C j a) (lowS nlow (P.sl j a)) u0 + D * (u - u0) := by
    intro j hj
    obtain ⟨-, h2⟩ := hentry j hj (hflags j hj)
    have hder : ∀ ξ, |ξ - u0| ≤ h → HasDerivAt (Ru (P.C j a) (lowS nlow (P.sl j a)))
        (dRu (lowS nlow (P.sl j a)) ξ) ξ :=
      fun ξ hξ => hasDerivAt_Ru _ _ (h2 ξ hξ).2
    have hseg : ∀ ξ, ξ ∈ uIcc u0 u → |ξ - u0| ≤ h := by
      intro ξ hξ
      exact (abs_sub_left_of_mem_uIcc hξ).trans huu0
    rcases lt_trichotomy u0 u with hlt | heq | hlt
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (Ru (P.C j a) (lowS nlow (P.sl j a)))
        (dRu (lowS nlow (P.sl j a))) hlt
        (fun t ht => (hder t (hseg t (by rw [uIcc_of_le hlt.le]; exact ht))).continuousAt
          |>.continuousWithinAt)
        (fun t ht => hder t (hseg t (by
          rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self ht)))
      have hξm := hseg ξ (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ)
      refine ⟨_, (h2 ξ hξm).1, ?_⟩
      rw [e, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; ring
    · refine ⟨dRu (lowS nlow (P.sl j a)) u0, (h2 u0 (by simpa using hh0)).1, ?_⟩
      rw [← heq, sub_self, mul_zero, add_zero]
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (Ru (P.C j a) (lowS nlow (P.sl j a)))
        (dRu (lowS nlow (P.sl j a))) hlt
        (fun t ht => (hder t (hseg t (by rw [uIcc_of_ge hlt.le]; exact ht))).continuousAt
          |>.continuousWithinAt)
        (fun t ht => hder t (hseg t (by
          rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self ht)))
      have hξm := hseg ξ (by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hξ)
      refine ⟨_, (h2 ξ hξm).1, ?_⟩
      rw [e]
      have : u0 - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp
      ring
  choose! D hD hDe using hmv
  set sg := pr.sgn.getD a 1 with hsg
  have hsg1 : |(sg : ℝ)| = 1 := by rcases P.sgn a with e | e <;> rw [hsg, e] <;> simp
  set other := sumNat (fun j => (aget vals (j + 1)).1.absHi +
    ((aget vals (j + 1)).2.1 * hb).absHi) (J - 1) with hother
  set base := aget vals 0 with hbase
  have hc' : (rmin.hi : ℤ) ≤ (RB.mulInt sg base.1).lo - ((base.2.1 * hb).absHi : ℤ) - other := hc
  have hJ0 : 0 < J := P.J_pos
  set R : ℕ → ℝ := fun j => Ru (P.C j a) (lowS nlow (P.sl j a)) u with hR
  have hb0 := hentry 0 hJ0 (hflags 0 hJ0)
  have hsplit : ∑ j ∈ Finset.range J, P.u ^ j * R j =
      R 0 + ∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * R (j + 1) := by
    have hJ1 : J = (J - 1) + 1 := by omega
    conv_lhs => rw [hJ1, Finset.sum_range_succ']
    rw [pow_zero, one_mul, add_comm]
  have huh : |u - u0| ≤ |h| := by rwa [abs_of_nonneg hh0]
  have hDh : ∀ j < J, |D j * (u - u0)| * 2 ^ 128 ≤ (((aget vals j).2.1 * hb).absHi : ℝ) := by
    intro j hj
    have h1 := abs_le_absHi_nat (RB.mem_mul (hD j hj) hhm)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left huh (abs_nonneg _)
  have hrest : |∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * R (j + 1)| * 2 ^ 128 ≤ (other : ℝ) := by
    rw [hother, sumNat_eq, Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j + 1 < J := by have := Finset.mem_range.mp hj; omega
    have h1 := abs_le_absHi_nat (hentry (j + 1) hj' (hflags _ hj')).1
    have h2 := hDh (j + 1) hj'
    rw [Nat.cast_add]
    have key : |P.u ^ (j + 1) * R (j + 1)| ≤
        |Ru (P.C (j + 1) a) (lowS nlow (P.sl (j + 1) a)) u0| + |D (j + 1) * (u - u0)| := by
      rw [abs_mul, abs_pow]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) P.u_le)).trans ?_
      rw [hR]
      dsimp only
      rw [hDe (j + 1) hj']
      exact abs_add_le _ _
    refine (mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ 2 ^ 128)).trans ?_
    rw [add_mul]; exact add_le_add h1 h2
  have hmain := RB.lo_le (RB.mem_mulInt sg hb0.1)
  rw [← hbase] at hmain
  have hrh := RB.le_hi hrm
  have h0 := hDh 0 hJ0
  have hcR : (rmin.hi : ℝ) ≤ ((RB.mulInt sg base.1).lo : ℝ) - ((base.2.1 * hb).absHi : ℝ) -
      (other : ℝ) := by exact_mod_cast hc'
  have hfin : ρmin * 2 ^ 128 ≤ ((sg : ℝ) * ∑ j ∈ Finset.range J, P.u ^ j * R j) * 2 ^ 128 := by
    rw [hsplit]
    have hR0 : R 0 = Ru (P.C 0 a) (lowS nlow (P.sl 0 a)) u0 + D 0 * (u - u0) := hDe 0 hJ0
    set X := ∑ j ∈ Finset.range (J - 1), P.u ^ (j + 1) * R (j + 1) with hX
    have k1 : -((base.2.1 * hb).absHi : ℝ) ≤ (sg : ℝ) * (D 0 * (u - u0)) * 2 ^ 128 := by
      have : |(sg : ℝ) * (D 0 * (u - u0)) * 2 ^ 128| ≤ ((base.2.1 * hb).absHi : ℝ) := by
        rw [abs_mul, abs_mul, hsg1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
        exact h0
      exact (abs_le.mp this).1
    have k2 : -(other : ℝ) ≤ (sg : ℝ) * X * 2 ^ 128 := by
      have : |(sg : ℝ) * X * 2 ^ 128| ≤ (other : ℝ) := by
        rw [abs_mul, abs_mul, hsg1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
        exact hrest
      exact (abs_le.mp this).1
    rw [hR0]
    nlinarith [hrh, hcR, hmain, k1, k2]
  exact le_of_mul_le_mul_right hfin (by positivity)

lemma rCheck_sound (P : Setup pr q S) (a : Fin m) (Sstar nlow : ℕ) (hS : 0 < Sstar)
    (rmin : RB) {ρmin : ℝ} (hrm : rmin.Mem ρmin) (fu vlo vhi : ℕ)
    (hc : rCheck pr a Sstar nlow rmin fu vlo vhi = true) :
    ∀ u ∈ Icc ((vlo : ℝ) / (Sstar * 1048576)) ((vhi : ℝ) / (Sstar * 1048576)),
      ρmin ≤ (pr.sgn.getD a 1 : ℝ) * ∑ j ∈ Finset.range pr.lists.size,
        P.u ^ j * Ru (P.C j a) (lowS nlow (P.sl j a)) u := by
  induction fu generalizing vlo vhi with
  | zero => simp [rCheck] at hc
  | succ fu ih =>
    rw [rCheck] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro u hu
    rcases hc with h | ⟨⟨_, h1⟩, h2⟩
    · exact rPiece_sound P a Sstar nlow hS rmin vlo vhi h hrm u hu
    · rcases le_total u ((((vlo + vhi) / 2 : ℕ) : ℝ) / (Sstar * 1048576)) with hm | hm
      · exact ih vlo _ h1 u ⟨hu.1, hm⟩
      · exact ih _ vhi h2 u ⟨hm, hu.2⟩

/-! ### The tail -/

lemma sval_low_eq {C : ℝ} {sl : List SEnt} {s : ℝ} {nlow : ℕ} (hs : (nlow : ℝ) < s)
    (hz : ∀ t ∈ lowS nlow sl, F.IsZero ((t.1 : ℝ) / 2)) :
    (sval F C (lowS nlow sl) (wave s)).re = F.Pi s * Ru C (lowS nlow sl) (1 / s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  have hle : ∀ t ∈ lowS nlow sl, (t.1 : ℝ) / 2 ≤ nlow := by
    intro t ht
    unfold lowS at ht
    have h := (List.mem_filter.mp ht).2
    rw [decide_eq_true_eq] at h
    have h' : (t.1 : ℝ) ≤ 2 * nlow := by exact_mod_cast h
    linarith
  unfold Ru sval
  rw [F.app_A0, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm C]
  congr 1
  generalize lowS nlow sl = l at hz hle ⊢
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, Complex.add_re, List.map_cons, List.sum_cons, mul_add,
      ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))
        (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
    congr 1
    set n : ℝ := (t.1 : ℝ) / 2 with hn
    have hmz := hz t (List.mem_cons_self ..)
    have hns : s - n ≠ 0 := by
      have := hle t (List.mem_cons_self ..)
      exact sub_ne_zero.mpr (by linarith)
    have hu : (1 / s) / (1 - n * (1 / s)) = (s - n)⁻¹ := by
      field_simp
    have h2 := F.app_A2_identity hmz s
    have h1 := F.app_A1_identity hmz s
    have hc : ((s - n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hns
    have e2 : (F.A2 n).app (wave s) = (F.Pi s : ℂ) * (((s - n)⁻¹ : ℝ) : ℂ) ^ 2 := by
      rw [← h2, Complex.ofReal_inv, mul_comm (((s - n : ℝ) : ℂ) ^ 2), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hc, one_pow, mul_one]
    have e1 : (F.A1 n).app (wave s) = (F.Pi s : ℂ) * (((s - n)⁻¹ : ℝ) : ℂ) := by
      rw [← h1, Complex.ofReal_inv, mul_comm (((s - n : ℝ) : ℂ)), mul_assoc, mul_inv_cancel₀ hc,
        mul_one]
    rw [e1, e2, hu]
    have e3 : (t.2.1 : ℂ) * ((F.Pi s : ℂ) * (((s - n)⁻¹ : ℝ) : ℂ) ^ 2) +
        (t.2.2 : ℂ) * ((F.Pi s : ℂ) * (((s - n)⁻¹ : ℝ) : ℂ)) =
        ((F.Pi s * (t.2.1 * ((s - n)⁻¹) ^ 2 + t.2.2 * (s - n)⁻¹) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e3, Complex.ofReal_re]

theorem tail_sound (P : Setup pr q S) {T : Tgt} {tj : Fin m → ℕ → ℝ → ℝ}
    {lo0 : Fin m → ℕ} (hT : TgtOk pr m T tj P.u lo0)
    (hsup2 : ∀ (a : Fin m) (yn : ℕ) (y : ℝ), 4096 ≤ yn → (yn : ℝ) / 4096 ≤ y →
      |2 * tj a 2 y| * 2 ^ 128 ≤ (T.sup2 a yn : ℝ))
    {x : S.Unknown} (hx : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹) (heta : pr.etaE ≤ 128)
    (a : Fin m)
    (hnodes : ∀ n : (S.fam a).Node, Fj pr S tj x a 0 (Family.nval n) = 0 ∧
      Fj pr S tj x a 1 (Family.nval n) = 0)
    {Sstar nlow kn kd rn rd : ℕ} (hc : checkTail q pr T a Sstar nlow kn kd rn rd = true)
    (hbar : ∀ s : ℝ, ∃ mz : ℝ, (S.fam a).IsZero mz ∧ |s - mz| ≤ (aget pr.blks a).hgap ∧
      (kn : ℝ) / kd * (s - mz) ^ 2 ≤ (S.fam a).Pi s) :
    ∀ s : ℝ, (Sstar : ℝ) ≤ s → 0 ≤ Fj pr S tj x a 0 s ∧
      (Fj pr S tj x a 0 s = 0 → ∃ n : (S.fam a).Node, s = Family.nval n) := by
  unfold checkTail at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hnl, hkd⟩, hrd⟩, hkn⟩, hrn⟩, hJ⟩, hR⟩, hZ⟩ := hc
  set B := aget pr.blks a with hB
  set F := S.fam a with hFd
  have hF : FamOk F B := P.fam a
  have hFP : F.P = (B.P : ℝ) := hF.P_eq
  intro s hs
  set κ : ℝ := (kn : ℝ) / kd with hκ
  set rm : ℝ := (rn : ℝ) / rd with hrm
  have hκ0 : 0 < κ := by
    have h1 : (0 : ℝ) < kn := by exact_mod_cast hkn
    have h2 : (0 : ℝ) < kd := by exact_mod_cast hkd
    positivity
  have hrm0 : 0 < rm := by
    have h1 : (0 : ℝ) < rn := by exact_mod_cast hrn
    have h2 : (0 : ℝ) < rd := by exact_mod_cast hrd
    positivity
  have hsnl : (nlow : ℝ) + B.hgap < Sstar := by exact_mod_cast hnl
  have hBP : (0 : ℝ) ≤ B.hgap := Nat.cast_nonneg _
  have hs0 : 0 < s := by
    have : (0 : ℝ) ≤ nlow := Nat.cast_nonneg _
    linarith
  have hS0 : 0 < Sstar := by omega
  obtain ⟨mz, hzm, hdist, hPi⟩ := hbar s
  have hdist' := abs_le.mp hdist
  have hmz : (nlow : ℝ) < mz := by linarith
  have hmz0 : 0 < mz := lt_of_le_of_lt (Nat.cast_nonneg _) hmz
  obtain ⟨node, hnode⟩ : ∃ n : F.Node, Family.nval n = mz := by
    obtain ⟨j, z, e⟩ := hzm
    have hz0 : 0 ≤ z := by
      by_contra hcon
      have h1 : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
      have h2 := F.r_lt j
      have h3 := mul_le_mul_of_nonneg_right h1 F.hP.le
      linarith
    have hzn : (z.toNat : ℝ) = (z : ℝ) := by
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      exact_mod_cast this
    refine ⟨⟨(j, z.toNat), by rw [hzn, ← e]; exact hmz0⟩, ?_⟩
    unfold Family.nval
    push_cast
    rw [hzn, e]
  set sg : ℝ := (pr.sgn.getD a 1 : ℝ) with hsg
  have hsg1 : |sg| = 1 := by rcases P.sgn a with e | e <;> rw [hsg, e] <;> simp
  set J := pr.lists.size with hJd
  have hθ := S.θ_pos a
  set θ := S.θ a with hθd
  set θ' := S.θ' a with hθ'd
  -- the low part
  set low : ℕ → ℝ → ℝ := fun i y => ∑ j ∈ Finset.range J, P.u ^ j *
    (sval F (P.C j a) (lowS nlow (P.sl j a)) (phi false θ θ' i y)).re with hlow
  have hlowjet : IsJet low := by
    have h := IsJet.sum (Finset.range J)
      (F := fun j i y => P.u ^ j *
        (sval F (P.C j a) (lowS nlow (P.sl j a)) (phi false θ θ' i y)).re)
      (fun j _ => IsJet.const_mul _ (isJet_sval _ _ false hθ θ'))
    exact h
  have hzlow : ∀ j < J, ∀ t ∈ lowS nlow (P.sl j a), F.IsZero ((t.1 : ℝ) / 2) := by
    intro j hj t ht
    have hL := (P.list j hj a).ent
    have htm : t ∈ P.sl j a := (List.mem_filter.mp ht).1
    have key : ∀ (l : List Ent) (sl : List SEnt), List.Forall₂ (EntOk F) l sl →
        ∀ t ∈ sl, F.IsZero ((t.1 : ℝ) / 2) := by
      intro l sl h
      induction h with
      | nil => simp
      | cons he _ ih =>
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · obtain ⟨hri, z, hz⟩ := he.ri
          exact ⟨⟨_, hri⟩, z, hz⟩
        · exact ih t ht
    exact key _ _ hL t htm
  -- the value of the low part
  have hlow0 : ∀ y : ℝ, (nlow : ℝ) < y → low 0 y = F.Pi y *
      ∑ j ∈ Finset.range J, P.u ^ j * Ru (P.C j a) (lowS nlow (P.sl j a)) (1 / y) := by
    intro y hy
    rw [hlow]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [phi_wave, sval_low_eq hy (hzlow j (Finset.mem_range.mp hj))]
    ring
  -- the remainder `Z`
  set Z : ℕ → ℝ → ℝ := fun i y => Fj pr S tj x a i y - sg * low i y with hZd
  have hZjet : IsJet Z :=
    (isJet_Fj pr S hT.isJet x a).sub (IsJet.const_mul _ hlowjet)
  have hZ0 : Z 0 mz = 0 ∧ Z 1 mz = 0 := by
    have hn := hnodes node
    rw [hnode] at hn
    have hPiz := F.Pi_zero_deriv hzm
    have h0 : ∀ j < J, sval F (P.C j a) (lowS nlow (P.sl j a)) (wave mz) = 0 ∧
        sval F (P.C j a) (lowS nlow (P.sl j a)) (dwave mz) = 0 := by
      intro j hj
      have hA0 : F.A0.app (wave mz) = 0 := by rw [F.app_A0, hPiz.1, Complex.ofReal_zero]
      have hA0' : F.A0.app (dwave mz) = 0 := by
        rw [F.app_A0_dwave]; exact F.sum_coef_deriv_zero hzm
      have hent : ∀ t ∈ lowS nlow (P.sl j a),
          ((F.A2 ((t.1 : ℝ) / 2)).app (wave mz) = 0 ∧ (F.A2 ((t.1 : ℝ) / 2)).app (dwave mz) = 0) ∧
          ((F.A1 ((t.1 : ℝ) / 2)).app (wave mz) = 0 ∧ (F.A1 ((t.1 : ℝ) / 2)).app (dwave mz) = 0) := by
        intro t ht
        have hzt := hzlow j hj t ht
        have hne : mz ≠ (t.1 : ℝ) / 2 := by
          have h := (List.mem_filter.mp ht).2
          rw [decide_eq_true_eq] at h
          have h' : (t.1 : ℝ) ≤ 2 * nlow := by exact_mod_cast h
          exact ne_of_gt (by linarith)
        have h2 := F.jets_A2 hzt hzm hne
        have h1 := F.jets_A1 hzt mz
        refine ⟨h2, ?_, ?_⟩
        · rw [h1.1, h2.1, mul_zero]
        · rw [h1.2, h2.1, h2.2, mul_zero, add_zero]
      constructor
      · unfold sval
        rw [hA0, mul_zero, zero_add]
        refine List.sum_eq_zero (fun v hv => ?_)
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        rw [(hent t ht).1.1, (hent t ht).2.1, mul_zero, mul_zero, add_zero]
      · unfold sval
        rw [hA0', mul_zero, zero_add]
        refine List.sum_eq_zero (fun v hv => ?_)
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        rw [(hent t ht).1.2, (hent t ht).2.2, mul_zero, mul_zero, add_zero]
    have l0 : low 0 mz = 0 := by
      rw [hlow]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [phi_wave, (h0 j (Finset.mem_range.mp hj)).1, Complex.zero_re, mul_zero]
    have l1 : low 1 mz = 0 := by
      rw [hlow]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [phi_dwave, (h0 j (Finset.mem_range.mp hj)).2, Complex.zero_re, mul_zero]
    rw [hZd]
    dsimp only
    rw [hn.1, hn.2, l0, l1, mul_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  -- bound for the second derivative
  set yn : ℕ := (Sstar - B.hgap) * 4096 with hyn
  set Bz : ℝ := (z2Bound q pr T a nlow yn : ℝ) / 2 ^ 128 with hBz
  have hynR : (yn : ℝ) / 4096 = (Sstar : ℝ) - B.hgap := by
    have h1 : B.hgap ≤ Sstar := by omega
    rw [hyn]; push_cast [h1]; ring
  have hZ2 : ∀ y : ℝ, (Sstar : ℝ) - B.hgap ≤ y → |2 * Z 2 y| ≤ Bz := by
    intro y hy
    rw [hBz, le_div_iff₀ (by positivity)]
    have hy' : (yn : ℝ) / 4096 ≤ y := by rw [hynR]; exact hy
    obtain ⟨duals, et, hd, -, hsum⟩ := P.terms a
    set w : Term → ℝ := fun tm => (tm.c2.natAbs : ℝ) *
      (termRem (aget (mkSpecs q pr.blks) tm.b) (sumNat (fun j =>
        massBound (aget (mkSpecs q pr.blks) tm.b)
          (if tm.dual then aget (aget pr.lists j) tm.b
            else highList (aget (aget pr.lists j) tm.b) nlow)) J) tm.dual pr.etaE yn 4096 2 : ℝ)
      with hw
    have hz2 : (z2Bound q pr T a nlow yn : ℝ) = (T.sup2 a yn : ℝ) +
        ((aget pr.terms a).toList.map w).sum := by
      unfold z2Bound
      dsimp only
      rw [← Array.foldl_toList, foldl_add_nat, Nat.cast_add, Nat.cast_list_sum, List.map_map]
      congr 1
      refine congrArg _ (List.map_congr_left (fun tm _ => ?_))
      simp only [Function.comp_apply, Nat.cast_mul, hw, hJd]
    have hspecs : ∀ b : Fin m, aget (mkSpecs q pr.blks) b = aget (mkEnv q pr).specs b :=
      fun b => rfl
    have hρ1 : ((4096 : ℕ) : ℝ) / 4096 = 1 := by norm_num
    -- the direct term, without the low part
    set Edir := val (S.free a) (x a) (phi false θ θ' 2 y) - low 2 y with hEdir
    have hdir : |2 * Edir| * 2 ^ 128 ≤ w ⟨false, a, 2⟩ := by
      have h := gen_bound P hx heta a false 2 yn 4096 hy'
        (fun j => highList (aget (aget pr.lists j) a) nlow) (fun _ => 0)
        (fun j => highS nlow (P.sl j a)) (fun j hj => listOk_high (P.list j hj a) nlow)
      rw [hρ1, one_pow, mul_one] at h
      have e : Edir = (∑ j ∈ Finset.range J, P.u ^ j *
            (sval F 0 (highS nlow (P.sl j a)) (phi false θ θ' 2 y)).re) +
          ((serSpec (x a - P.xr a)).app (phi false θ θ' 2 y)).re := by
        have hΦ : Continuous (phi false θ θ' 2 y) := continuous_phi false hθ θ' _ _
        rw [hEdir, val_split (S.free a) (x a) (P.xr a) hΦ, P.ref a _ hΦ, hlow]
        dsimp only
        rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_sub, sval_split (P.C j a) (P.sl j a) nlow, Complex.add_re, add_sub_cancel_left]
      rw [hw]
      dsimp only
      simp only [Bool.false_eq_true, if_false]
      rw [hspecs a, abs_mul, abs_two]
      have h2 : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
      rw [h2, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) zero_le_two
      rw [e]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    set V : Fin m → ℝ := fun b => val (S.free b) (x b) (phi true (S.θ b) (S.θ' b) 2 y) with hV
    have hH : Hj S x a 2 y - low 2 y = Edir +
        (duals.map (fun tm => (tm.c2 : ℝ) / 2 * ext0 V tm.b)).sum := by
      rw [hsum V, hEdir]
      unfold Hj
      rw [← hθd, ← hθ'd]
      ring
    have hdual : ∀ tm ∈ duals, |2 * ((tm.c2 : ℝ) / 2 * ext0 V tm.b)| * 2 ^ 128 ≤ w tm := by
      intro tm htm
      obtain ⟨hdu, hb⟩ := hd tm htm
      have h := val_bound P hx heta ⟨tm.b, hb⟩ true 2 yn 4096 hy'
      rw [hρ1, one_pow, mul_one] at h
      have e : sumNat (fun j => aget (aget (mkEnv q pr).mb j) tm.b) J =
          sumNat (fun j => massBound (aget (mkSpecs q pr.blks) tm.b)
            (if tm.dual then aget (aget pr.lists j) tm.b
              else highList (aget (aget pr.lists j) tm.b) nlow)) J := by
        rw [sumNat_eq, sumNat_eq]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [hdu, if_pos rfl, mb_env P j (Finset.mem_range.mp hj) ⟨tm.b, hb⟩, hspecs ⟨tm.b, hb⟩,
          spec_env P ⟨tm.b, hb⟩]
      have e2 : 2 * ((tm.c2 : ℝ) / 2 * ext0 V tm.b) = (tm.c2 : ℝ) * V ⟨tm.b, hb⟩ := by
        unfold ext0; rw [dif_pos hb]; ring
      rw [e2, abs_mul, mul_assoc, hw]
      dsimp only
      rw [hdu] at e ⊢
      rw [← e, hspecs ⟨tm.b, hb⟩]
      have h1 : |(tm.c2 : ℝ)| = (tm.c2.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [h1]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    have htot : |2 * (Hj S x a 2 y - low 2 y)| * 2 ^ 128 ≤
        ((aget pr.terms a).toList.map w).sum := by
      rw [hH, et, List.map_cons, List.sum_cons, mul_add]
      refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
      rw [add_mul]
      refine add_le_add hdir ?_
      clear hH hsum hd et
      induction duals with
      | nil => simp
      | cons t l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
        refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
        rw [add_mul]
        exact add_le_add (hdual t (List.mem_cons_self ..))
          (ih (fun tm htm => hdual tm (List.mem_cons_of_mem _ htm)))
    have ht := hsup2 a yn y (by omega) hy'
    have e : |2 * Z 2 y| = |2 * (Hj S x a 2 y - low 2 y) - 2 * tj a 2 y| := by
      have : 2 * Z 2 y = sg * (2 * (Hj S x a 2 y - low 2 y) - 2 * tj a 2 y) := by
        rw [hZd]; dsimp only; unfold Fj; rw [← hsg]; ring
      rw [this, abs_mul, hsg1, one_mul]
    rw [e, hz2]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
    rw [add_mul, add_comm (T.sup2 a yn : ℝ)]
    exact add_le_add htot ht
  -- the Taylor estimate for `Z`
  have hseg : ∀ y ∈ uIcc mz s, (Sstar : ℝ) - B.hgap ≤ y := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1]
  have hZ1b : ∀ y ∈ uIcc mz s, ‖Z 1 y‖ ≤ Bz * |s - mz| := by
    intro y hy
    have h := (convex_uIcc mz s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Z 1) (f' := fun t => 2 * Z 2 t) (C := Bz)
      (fun t _ => by
        have h := hZjet 1 t
        have e : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
        rw [e] at h
        exact h.hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hZ2 t (hseg t ht))
      (left_mem_uIcc) hy
    rw [hZ0.2, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hBz]; positivity))
    rw [Real.norm_eq_abs]
    exact abs_sub_left_of_mem_uIcc hy
  have hZs : |Z 0 s| ≤ Bz * (s - mz) ^ 2 := by
    have h := (convex_uIcc mz s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Z 0) (f' := Z 1) (C := Bz * |s - mz|)
      (fun t _ => by
        have h := hZjet 0 t
        rw [Nat.cast_zero, zero_add, one_mul] at h
        exact h.hasDerivWithinAt) hZ1b left_mem_uIcc right_mem_uIcc
    rw [hZ0.1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    rwa [mul_assoc, ← sq, sq_abs] at h
  -- the leading term
  have hu : 1 / s ∈ Icc (((0 : ℕ) : ℝ) / (Sstar * 1048576))
      (((1048576 : ℕ) : ℝ) / (Sstar * 1048576)) := by
    have hSr : (0 : ℝ) < Sstar := by exact_mod_cast hS0
    refine ⟨by rw [Nat.cast_zero, zero_div]; positivity, ?_⟩
    have e : ((1048576 : ℕ) : ℝ) / (Sstar * 1048576) = 1 / Sstar := by push_cast; field_simp
    rw [e]
    exact one_div_le_one_div_of_le hSr hs
  have hrmin : (RB.ofFrac rn rd).Mem rm := by
    have h := RB.mem_ofFrac (rn : ℤ) hrd
    simpa [hrm] using h
  have hR1 := rCheck_sound P a Sstar nlow hS0 (RB.ofFrac rn rd) hrmin 40 0 1048576 hR (1 / s) hu
  have hsn : (nlow : ℝ) < s := by linarith
  have hlead : κ * rm * (s - mz) ^ 2 ≤ sg * low 0 s := by
    rw [hlow0 s hsn]
    set Rv := ∑ j ∈ Finset.range J, P.u ^ j * Ru (P.C j a) (lowS nlow (P.sl j a)) (1 / s) with hRv
    have h1 : rm ≤ sg * Rv := hR1
    have h2 : sg * (F.Pi s * Rv) = F.Pi s * (sg * Rv) := by ring
    rw [h2]
    have h3 : κ * (s - mz) ^ 2 * rm ≤ F.Pi s * (sg * Rv) :=
      mul_le_mul hPi h1 hrm0.le (le_trans (by positivity) hPi)
    linarith
  have hcond : Bz < κ * rm := by
    have hkm : (RB.ofFrac kn kd).Mem κ := by
      have h := RB.mem_ofFrac (kn : ℤ) hkd
      simpa [hκ] using h
    have h1 := RB.lo_le (RB.mem_mul hkm hrmin)
    have h2 : (z2Bound q pr T a nlow yn : ℝ) < ((RB.ofFrac kn kd * RB.ofFrac rn rd).lo : ℝ) := by
      exact_mod_cast hZ
    rw [hBz, div_lt_iff₀ (by positivity)]
    exact lt_of_lt_of_le h2 h1
  have hF0 : (κ * rm - Bz) * (s - mz) ^ 2 ≤ Fj pr S tj x a 0 s := by
    have e : Fj pr S tj x a 0 s = sg * low 0 s + Z 0 s := by rw [hZd]; ring
    rw [e, sub_mul]
    have := (abs_le.mp hZs).1
    linarith
  have hgap : 0 < κ * rm - Bz := by linarith
  refine ⟨le_trans (mul_nonneg hgap.le (sq_nonneg _)) hF0, fun h0 => ⟨node, ?_⟩⟩
  rw [h0] at hF0
  have h1 : (s - mz) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hF0 hgap
  have h2 : s - mz = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  rw [hnode]; linarith

end SQC
