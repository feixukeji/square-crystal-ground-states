import SQ.Num.Final

/-!
# Sign conditions from the cell, barrier and tail checks
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family

variable {m : ℕ} {pr : Prob} {q : Quad} {S : Blocks m}

/-- The function `F_a = sgn_a (H_a - t_a)` of the solution is nonnegative on `[lo/2048, ∞)` and
vanishes there only at nodes. -/
theorem signs (P : Setup pr q S) (T : S.Target) {Tg : Tgt} {tj : Fin m → ℕ → ℝ → ℝ}
    {lo0 : Fin m → ℕ} (hT : TgtOk pr m Tg tj P.u lo0)
    (htj : ∀ (a : Fin m) (n : (S.fam a).Node), T.t a (Family.nval n) = tj a 0 (Family.nval n) ∧
      T.t' a (Family.nval n) = tj a 1 (Family.nval n))
    (hsup2 : ∀ (a : Fin m) (yn : ℕ) (y : ℝ), 4096 ≤ yn → (yn : ℝ) / 4096 ≤ y →
      |2 * tj a 2 y| * 2 ^ 128 ≤ (Tg.sup2 a yn : ℝ))
    {x : S.Unknown} (hx : S.L x = T.rhs) (hclose : ∀ a, ‖x a - P.xr a‖ ≤ (2 ^ pr.etaE)⁻¹)
    (heta : pr.etaE ≤ 128) (a : Fin m) {lo Sstar nlow kn kd rn rd : ℕ}
    (hcells : checkCells q pr Tg a lo (Sstar * 2048) = true)
    (hbar : checkBarrier q (aget pr.blks a) kn kd = true)
    (htail : checkTail q pr Tg a Sstar nlow kn kd rn rd = true) (hlo0 : lo0 a ≤ 2 * lo) :
    ∀ s : ℝ, (lo : ℝ) / 2048 ≤ s → 0 ≤ Fj pr S tj x a 0 s ∧
      (Fj pr S tj x a 0 s = 0 → ∃ n : (S.fam a).Node, s = Family.nval n) := by
  have hnodes : ∀ n : (S.fam a).Node, Fj pr S tj x a 0 (Family.nval n) = 0 ∧
      Fj pr S tj x a 1 (Family.nval n) = 0 := by
    intro n
    have h := Blocks.interpolation T hx a n
    unfold Fj
    rw [Hj_zero, Hj_one, h.1, h.2, (htj a n).1, (htj a n).2]
    simp
  have hjf : JfOk (lo0 a) (jfOf pr (mkEnv q pr) Tg a) (Fj pr S tj x a) := by
    refine ⟨isJet_Fj pr S hT.isJet x a, fun cn rn hc hl i hi => ?_, fun cn rn hc hl y hy => ?_⟩
    · obtain ⟨hr, hle, -, hsum⟩ := cellOk_spec hc
      have hcn : cn < 2 ^ 20 := by
        have : cn ≤ 1048575 := by omega
        exact lt_of_le_of_lt this (by norm_num)
      exact mem_fJet P hT hclose heta a cn rn KT hr hle hl hcn i hi
    · obtain ⟨hr, hle, -, hsum⟩ := cellOk_spec hc
      have hcn : cn < 2 ^ 20 := by
        have : cn ≤ 1048575 := by omega
        exact lt_of_le_of_lt this (by norm_num)
      exact fRem_bound P hT hclose heta a cn rn KT hr hle hl hcn y hy
  have hkd : 0 < kd := by
    have h := htail
    unfold checkTail at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.2
  have htl := tail_sound P hT hsup2 hclose heta a hnodes htail
    (barrier_sound (P.fam a) (P.blk a) P.quad (P.den a) hkd hbar)
  unfold checkCells at hcells
  dsimp only at hcells
  have hz : ∀ m2 ∈ (nodeList (aget pr.blks a) pr.M).filter
        (fun m2 => decide (lo + 512 ≤ 1024 * m2) && decide (1024 * m2 + 512 ≤ Sstar * 2048)),
      Fj pr S tj x a 0 ((m2 : ℝ) / 2) = 0 ∧ Fj pr S tj x a 1 ((m2 : ℝ) / 2) = 0 := by
    intro m2 hm2
    obtain ⟨n, hn, -⟩ := exists_node (P.fam a) (List.mem_filter.mp hm2).1
    rw [← hn]
    exact hnodes n
  have hcov := checkCover_sound hjf _ hz lo (Sstar * 2048) hcells hlo0
  intro s hs
  rcases le_total s (Sstar : ℝ) with h | h
  · have e : ((Sstar * 2048 : ℕ) : ℝ) / 2048 = (Sstar : ℝ) := by push_cast; ring
    have hc := hcov s ⟨hs, by rw [e]; exact h⟩
    refine ⟨hc.1, fun h0 => ?_⟩
    obtain ⟨m2, hm2, es⟩ := hc.2 h0
    obtain ⟨n, hn, -⟩ := exists_node (P.fam a) (List.mem_filter.mp hm2).1
    exact ⟨n, es.trans hn.symm⟩
  · exact htl s h

end SQC
