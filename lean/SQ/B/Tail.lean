import SQ.B.TargetOk
import SQ.A.Final

/-!
# The tail of the targets of theorem B
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ

/-- `∑_{t ≥ 2 M2} e^{-π(1-θ)t/2}` times a constant, in units -/
lemma geom_tail (tn td M2 : ℕ) (htd : 0 < td) (htn : tn < td) {C : ℝ} (hC : 0 ≤ C) {Cn : ℕ}
    (hCn : C * 2 ^ 128 ≤ (Cn : ℝ)) (F : ℕ → ℝ) (l : List ℕ) (hnd : l.Nodup)
    (hl : ∀ t ∈ l, 2 * M2 < t)
    (hF : ∀ t ∈ l, F t ≤ C * Real.exp (-(π * (1 - (tn : ℝ) / td) / 2)) ^ t) :
    (l.map F).sum * 2 ^ 128 ≤
      ((((Cn * (4 * (2 * td / (9 * (td - tn)) + 1) + 4)) >>>
        ((9 * (td - tn) * M2) / (2 * td))) + 1 : ℕ) : ℝ) := by
  set θ : ℝ := (tn : ℝ) / td with hθ
  set r := π * (1 - θ) with hr
  have htdR : (0 : ℝ) < td := by exact_mod_cast htd
  have htnR : (tn : ℝ) < td := by exact_mod_cast htn
  have h1θ : 0 < 1 - θ := by
    rw [hθ, sub_pos, div_lt_one htdR]; exact htnR
  have hr0 : 0 < r := mul_pos Real.pi_pos h1θ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hr4 : r ≤ 4 := by
    have h1 : 1 - θ ≤ 1 := by linarith
    have := mul_le_mul Real.pi_lt_four.le h1 h1θ.le (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  set s := Real.exp (-(r / 2)) with hs
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; linarith
  have hsum : (l.map F).sum ≤ C * (s ^ (2 * M2) * (1 - s)⁻¹) := by
    rw [← List.sum_toFinset _ hnd]
    refine (Finset.sum_le_sum (fun t ht => hF t (List.mem_toFinset.mp ht))).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact sum_exp_half hs0 hs1 (2 * M2) l.toFinset
      (fun t ht => (hl t (List.mem_toFinset.mp ht)).le)
  set dec := (9 * (td - tn) * M2) / (2 * td) with hdec
  set T := 4 * (2 * td / (9 * (td - tn)) + 1) + 4 with hT
  have hgeom : (1 - s)⁻¹ ≤ (T : ℝ) := by
    have h2 := Real.add_one_le_exp (r / 2)
    have h3 : s ≤ (1 + r / 2)⁻¹ := by
      rw [hs, Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith)
    have h4 : r / 2 / (1 + r / 2) ≤ 1 - s := by
      have e : r / 2 / (1 + r / 2) = 1 - (1 + r / 2)⁻¹ := by
        have : (1 : ℝ) + r / 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [e]; linarith
    have h5 : (1 - s)⁻¹ ≤ 1 + 2 / r := by
      have h6 : 0 < r / 2 / (1 + r / 2) := div_pos (by linarith) (by linarith)
      refine (inv_anti₀ h6 h4).trans (le_of_eq ?_)
      rw [inv_div]; field_simp; ring
    have h7 : 2 / r ≤ 2 / (3 * (1 - θ)) := by
      refine div_le_div_of_nonneg_left zero_le_two (by linarith) ?_
      exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le h1θ.le
    have h8 : ((2 * td : ℕ) : ℝ) / ((9 * (td - tn) : ℕ) : ℝ) ≤
        (((2 * td) / (9 * (td - tn)) : ℕ) : ℝ) + 1 := le_div_succ _ _ (by omega)
    have e9 : ((2 * td : ℕ) : ℝ) / ((9 * (td - tn) : ℕ) : ℝ) = 2 / (9 * (1 - θ)) := by
      have : (td : ℝ) - tn ≠ 0 := by linarith
      rw [hθ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub htn.le]
      push_cast
      field_simp
    rw [e9] at h8
    have h9 : 2 / (3 * (1 - θ)) = 3 * (2 / (9 * (1 - θ))) := by field_simp; ring
    have h10 : 0 ≤ 2 / (9 * (1 - θ)) := div_nonneg zero_le_two (by linarith)
    rw [hT, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [h9] at h7
    linarith
  have hexp : s ^ (2 * M2) ≤ (2 ^ dec)⁻¹ := by
    have e : s ^ (2 * M2) = Real.exp (-(r * M2)) := by
      rw [hs, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    refine exp_neg_le_two_pow ?_
    have h1 : dec * (2 * td) ≤ 9 * (td - tn) * M2 := Nat.div_mul_le_self _ _
    have h2 : (dec : ℝ) * (2 * td) ≤ 9 * ((td : ℝ) - tn) * M2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub htn.le] at this
      exact this
    have h3 : (dec : ℝ) ≤ 9 / 2 * (1 - θ) * M2 := by
      have e3 : 9 / 2 * (1 - θ) * M2 = 9 * ((td : ℝ) - tn) * M2 / (2 * td) := by
        rw [hθ]; field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      exact h2
    have h4 : 3.14 * ((1 - θ) * M2) ≤ π * ((1 - θ) * M2) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (mul_nonneg h1θ.le (Nat.cast_nonneg _))
    have h5 : 0 ≤ (1 - θ) * M2 := mul_nonneg h1θ.le (Nat.cast_nonneg _)
    rw [hr]
    nlinarith
  have htot : (l.map F).sum * 2 ^ 128 ≤ ((Cn * T : ℕ) : ℝ) / 2 ^ dec := by
    refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
    have h1 : s ^ (2 * M2) * (1 - s)⁻¹ ≤ (2 ^ dec)⁻¹ * T :=
      mul_le_mul hexp hgeom (inv_nonneg.mpr (by linarith)) (by positivity)
    have h2 : (C * 2 ^ 128) * (s ^ (2 * M2) * (1 - s)⁻¹) ≤ (Cn : ℝ) * ((2 ^ dec)⁻¹ * T) :=
      mul_le_mul hCn h1 (mul_nonneg (pow_nonneg hs0 _) (inv_nonneg.mpr (by linarith)))
        (Nat.cast_nonneg _)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    rw [div_eq_mul_inv, Nat.cast_mul]
    ring
  refine htot.trans ?_
  have h := natDiv_bound (Cn * T) (2 ^ dec) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_one]
  exact h

variable {D : DataB}

lemma tail_B (h : DataOk D) (pr : Prob) (hM : pr.M2 = D.M2) (d : ℝ) :
    TailOk (m := 4) pr (tgtB D) (tjB (thB D) (d ^ 2)) := by
  intro a l hnd hl
  rw [hM] at hl ⊢
  have hπ := Real.pi_pos
  have hδ0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hθ := h.thB_mem a
  set θ := thB D a with hθd
  have hsh0 : 0 ≤ shT (d ^ 2) a := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by fin_cases a <;> simp) with ha | ha | ha | ha <;>
      subst ha
    · exact le_of_eq rfl
    · exact hδ0
    · exact le_of_eq rfl
    · exact le_of_eq rfl
  -- the constant
  set y : RB := RB.ofFrac D.M2 1 with hy
  have hM100 : (100 : ℝ) ≤ D.M2 := by exact_mod_cast h.M2
  have hyok : YOk y (D.M2 : ℝ) := by
    refine ⟨?_, le_trans (by norm_num) hM100, by show (1 : ℕ) ≤ 16; norm_num⟩
    simpa using RB.mem_ofFrac (D.M2 : ℤ) one_pos
  have hM2le : (D.M2 : ℝ) ≤ 2 ^ 20 := by
    have h1 : (D.M2 : ℝ) ≤ 250 := by exact_mod_cast h.M2'
    exact h1.trans (by norm_num)
  set g0 : ℝ := gm 0 D.M2 0 with hg0
  set g1 : ℝ := gm 1 D.M2 0 with hg1
  set C : ℝ := 2 * (g0 * (1 + π * θ) + π * g1) with hC
  have hC0 : 0 ≤ C := by
    have := gm_nonneg 0 D.M2 0
    have := gm_nonneg 1 D.M2 0
    have := hθ.1.le
    rw [hC, hg0, hg1]; positivity
  set Cb : RB := ((g0B y * (RB.ofInt 1 + (piR.mulInt (D.th a).1).divNat (D.th a).2) +
    piR * ((g0B y).divNat 2 + RB.ofInt 1) * RB.inv (piR * y)).mulInt 2) with hCb
  have hg0b := hyok.g0
  have hg1b : (((g0B y).divNat 2 + RB.ofInt 1) * RB.inv (piR * y)).Mem g1 := by
    have hz := RB.mem_mul mem_piR hyok.mem
    have hinv := RB.mem_inv hz (pos_piR_mul hyok.mem hyok.lo hM2le hyok.rad)
    have h2 := RB.mem_mul (RB.mem_add (RB.mem_divNat two_pos hg0b) mem_ofInt_one) hinv
    refine cast (congrArg _ ?_) h2
    rw [hg1, show (1 : ℤ) = 0 + 1 by norm_num, gm_succ 0 hyok.eta_pos le_rfl]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, Real.exp_zero, Int.cast_zero, zero_add,
      zero_sub]
    rw [← hg0]
    push_cast
    field_simp
  have hθb : ((piR.mulInt (D.th a).1).divNat (D.th a).2).Mem (π * θ) := by
    obtain ⟨t1, -, -⟩ := h.th_pos a
    have h2 := RB.mem_divNat t1 (RB.mem_mulInt ((D.th a).1 : ℤ) mem_piR)
    refine cast (congrArg _ ?_) h2
    rw [hθd]; unfold thB; push_cast; ring
  have hCm : ((g0B y * (RB.ofInt 1 + (piR.mulInt (D.th a).1).divNat (D.th a).2) +
      piR * (((g0B y).divNat 2 + RB.ofInt 1) * RB.inv (piR * y))).mulInt 2).Mem C := by
    have h2 := RB.mem_mulInt 2 (RB.mem_add (RB.mem_mul hg0b (RB.mem_add mem_ofInt_one hθb))
      (RB.mem_mul mem_piR hg1b))
    refine cast (congrArg _ ?_) h2
    rw [hC]; push_cast; ring
  have habs := abs_le_absHi_nat hCm
  rw [abs_of_nonneg hC0] at habs
  have e : (tgtB D).tail a D.M2 =
      ((((g0B y * (RB.ofInt 1 + (piR.mulInt (D.th a).1).divNat (D.th a).2) +
        piR * (((g0B y).divNat 2 + RB.ofInt 1) * RB.inv (piR * y))).mulInt 2).absHi *
          (4 * (2 * (D.th a).2 / (9 * ((D.th a).2 - (D.th a).1)) + 1) + 4)) >>>
        ((9 * ((D.th a).2 - (D.th a).1) * D.M2) / (2 * (D.th a).2))) + 1 := rfl
  rw [e]
  obtain ⟨t1, -, t3⟩ := h.th_pos a
  refine geom_tail (D.th a).1 (D.th a).2 D.M2 t1 t3 hC0 habs _ l hnd hl (fun t ht => ?_)
  have htM : (D.M2 : ℝ) ≤ (t : ℝ) / 2 := by
    have h1 : ((2 * D.M2 : ℕ) : ℝ) ≤ t := by exact_mod_cast (hl t ht).le
    push_cast at h1
    linarith
  set n : ℝ := (t : ℝ) / 2 with hn
  have hn0 : 0 < n := by linarith
  have hsh : 1 / 256 < n + shT (d ^ 2) a := by
    have : (1 : ℝ) / 256 < 100 := by norm_num
    linarith
  have hraw : ∀ k, |tjB (thB D) (d ^ 2) a k n| ≤
      2 * (Real.exp (π * θ * n) * ∑ i ∈ Finset.range (k + 1),
        (π * θ) ^ i / i.factorial *
          (π ^ (k - i) / (k - i).factorial * Iint ((k - i : ℕ) : ℤ) n 0)) := by
    intro k
    rw [tjB_eq _ hδ0 a k hsh]
    have h1 := (abs_rawJ_le (D := D) hδ0 a k (y := n) (z := n) (y' := n) hn0 (by linarith)
      le_rfl 1 zero_le_one).resolve_right (not_lt.mpr hθ.1.le)
    rw [one_pow, mul_one, ← hθd] at h1
    simpa only [mul_one] using h1
  have h0 := hraw 0
  have h1 := hraw 1
  rw [zero_add, Finset.sum_range_one] at h0
  rw [show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, one_mul, Nat.cast_zero] at h0 h1
  have gb : ∀ m : ℤ, Iint m n 0 ≤ Real.exp (-(π * n)) * gm m D.M2 0 := by
    intro m
    rw [Iint_eq_gm]
    exact mul_le_mul_of_nonneg_left (gm_anti m hyok.eta_pos htM le_rfl) (Real.exp_pos _).le
  have es : Real.exp (-(π * (1 - ((D.th a).1 : ℝ) / (D.th a).2) / 2)) ^ t =
      Real.exp (π * θ * n) * Real.exp (-(π * n)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hθd, hn]
    unfold thB
    congr 1; ring
  rw [es]
  have hE := Real.exp_pos (π * θ * n)
  have b0 : |tjB (thB D) (d ^ 2) a 0 n| ≤
      2 * (Real.exp (π * θ * n) * (Real.exp (-(π * n)) * g0)) := by
    refine h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) (by norm_num))
    exact gb 0
  have b1 : |tjB (thB D) (d ^ 2) a 1 n| ≤
      2 * (Real.exp (π * θ * n) * (π * (Real.exp (-(π * n)) * g1) +
        π * θ * (Real.exp (-(π * n)) * g0))) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
      hE.le) (by norm_num))
    · exact mul_le_mul_of_nonneg_left (gb 1) hπ.le
    · exact mul_le_mul_of_nonneg_left (gb 0) (mul_nonneg hπ.le hθ.1.le)
  refine (add_le_add b0 b1).trans (le_of_eq ?_)
  rw [hC]; ring

/-- the targets satisfy the interface of the sign checker -/
noncomputable def lo0B : Fin 4 → ℕ := ![40, 0, 80, 80]

lemma tgtOk_B (h : DataOk D) (pr : Prob) (hJ : pr.lists.size = D.J + 1) {d : ℝ}
    (hd : dminR D ^ 2 ≤ d ^ 2) (hd' : d ^ 2 ≤ dmaxR D ^ 2) :
    TgtOk pr 4 (tgtB D) (tjB (thB D) (d ^ 2)) ((d ^ 2 - dcR D) / wR D) lo0B := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.dc_bounds
  have hδ0 : 0 ≤ d ^ 2 := sq_nonneg d
  have h17 : ∀ a : Fin 4, a ≠ 1 → 17 ≤ lo0B a := by
    intro a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by fin_cases a <;> simp) with h | h | h | h <;>
      subst h
    · show 17 ≤ 40; norm_num
    · exact absurd rfl ha
    · show 17 ≤ 80; norm_num
    · show 17 ≤ 80; norm_num
  refine ⟨fun a => ?_, isJet_tjB _ hδ0, fun a cn rn K hr hrc hlo hcn => ?_,
    fun a cn rn K hr hrc hlo hcn y hy => ?_⟩
  · rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by fin_cases a <;> simp) with h | h | h | h <;>
      subst h
    · show 40 ≤ 1024; norm_num
    · show 0 ≤ 1024; norm_num
    · show 80 ≤ 1024; norm_num
    · show 80 ≤ 1024; norm_num
  · have h0 : 0 < cn := by omega
    set β : ℕ → ℕ → ℝ := fun j i =>
      βR D a j i ((cn : ℝ) / 4096) ((rn : ℝ) / 4096) with hβ
    refine ⟨β, fun j hj i hi => ?_, fun i hi => ?_⟩
    · exact mem_jetB h a (by omega) h0 hcn i hi
    · set y0 : ℝ := (cn : ℝ) / 4096 with hy0
      set ρ : ℝ := (rn : ℝ) / 4096 with hρ
      have hρ0 : 0 ≤ ρ := by positivity
      have hy00 : 0 < y0 := by
        have : (0 : ℝ) < cn := by exact_mod_cast h0
        positivity
      have hsh : 1 / 256 < y0 + shT (d ^ 2) a := by
        by_cases ha : a = 1
        · subst ha
          have s1 : shT (d ^ 2) 1 = d ^ 2 := rfl
          have : 1 / 16 ≤ d ^ 2 := le_trans b4 hd
          rw [s1]; linarith
        · have h1 : 17 ≤ cn := by have := h17 a ha; omega
          have h2 : (17 : ℝ) ≤ cn := by exact_mod_cast h1
          have h3 : 0 ≤ shT (d ^ 2) a := by
            rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by fin_cases a <;> simp) with h | h | h | h <;>
              subst h
            · exact le_of_eq rfl
            · exact absurd rfl ha
            · exact le_of_eq rfl
            · exact le_of_eq rfl
          have h4 : 1 / 256 < y0 := by
            rw [hy0, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]; linarith
          linarith
      set x : ℝ := y0 + shT (d ^ 2) a with hx
      set u : ℝ := (d ^ 2 - dcR D) / wR D with hu
      -- value of the jet
      have hval : tjB (thB D) (d ^ 2) a i y0 * ρ ^ i =
          Real.exp (π * thB D a * y0) * ∑ i' ∈ Finset.range (i + 1), exR D a ρ i' *
            (sgT a * (inJ (d ^ 2) a (i - i') x * ρ ^ (i - i'))) := by
        rw [tjB_eq _ hδ0 a i hsh, ← hx]
        unfold rawJ jmul
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i' hi' => ?_)
        have hii : i' ≤ i := by have := Finset.mem_range.mp hi'; omega
        have e : ρ ^ i = ρ ^ i' * ρ ^ (i - i') := by
          rw [← pow_add, Nat.add_sub_cancel' hii]
        unfold exJ exR
        rw [hx, add_sub_cancel_right, ← hx, e, mul_pow (π * thB D a)]
        ring
      have hE0 : E0 D a y0 = Real.exp (π * thB D a * y0) * Real.exp (-(π * y0)) := by
        unfold E0
        rw [← Real.exp_add]; congr 1; ring
      have hsum : ∑ j ∈ Finset.range pr.lists.size, u ^ j * β j i =
          Real.exp (π * thB D a * y0) * ∑ i' ∈ Finset.range (i + 1), exR D a ρ i' *
            (Real.exp (-(π * y0)) * ∑ j ∈ Finset.range (D.J + 1),
              u ^ j * fR D a j (i - i') y0 ρ) := by
        rw [hJ, hβ]
        unfold βR
        rw [hE0]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      set W : ℝ := wjR D (D.J + 1) with hW
      have hdiff : |tjB (thB D) (d ^ 2) a i y0 * ρ ^ i -
            ∑ j ∈ Finset.range pr.lists.size, u ^ j * β j i| ≤
          Real.exp (π * thB D a * y0) * ∑ i' ∈ Finset.range (i + 1), exR D a ρ i' *
            (Real.exp (-(π * y0)) * (W * HR (D := D) a (i - i') y0 ρ)) := by
        rw [hval, hsum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun i' _ => ?_))) (Real.exp_pos _).le
        have hex0 : 0 ≤ exR D a ρ i' := by
          unfold exR
          have := (h.thB_mem a).1.le
          positivity
        rw [← mul_sub, abs_mul, abs_of_nonneg hex0]
        exact mul_le_mul_of_nonneg_left
          (param_bound h a (i - i') hy00 hρ0 hd hd') hex0
      -- the computed bound
      have herr : (errB D a cn rn K : ℝ) ≥ (Real.exp (π * thB D a * y0) *
          ∑ i' ∈ Finset.range (i + 1), exR D a ρ i' *
            (Real.exp (-(π * y0)) * (W * HR (D := D) a (i - i') y0 ρ))) * 2 ^ 128 := by
        by_cases ha0 : a = 0
        · have z : ∀ m, HR (D := D) a m y0 ρ = 0 := fun m => by rw [HR, if_pos ha0]
          have zz : ∑ i' ∈ Finset.range (i + 1), exR D a ρ i' *
              (Real.exp (-(π * y0)) * (W * HR (D := D) a (i - i') y0 ρ)) = 0 :=
            Finset.sum_eq_zero (fun i' _ => by rw [z]; ring)
          rw [zz, mul_zero, zero_mul]
          exact Nat.cast_nonneg _
        have han : ¬ (a : ℕ) = 0 := fun e => ha0 (Fin.ext e)
        set c := cellB D a rn K with hc
        set f : Array RB := if (a : ℕ) = 1 then
            eUp (D.J + 1) (gUp (RB.ofFrac cn 4096 + D.dlo) (D.J + 1))
              (ratioB rn (RB.ofFrac cn 4096 + D.dlo)) c.t K
          else h0B c (RB.ofFrac cn 4096) (ratioB rn (RB.ofFrac cn 4096)) K with hf
        set e0 : RB := if (a : ℕ) = 1 then expB D a cn * rbexp (-(piR * D.dlo))
          else expB D a cn with he0
        set wj : RB := aget (powDiv (piR * D.wd) (D.J + 1)) (D.J + 1) with hwj
        set sl : ℝ := if a = 1 then Real.exp (-(π * dminR D ^ 2)) else 1 with hsl
        set H : ℕ → ℝ := fun m => if a = 1 then
            gm ((m + (D.J + 1) : ℕ) : ℤ) (y0 + dminR D ^ 2) 0 * ((π * ρ) ^ m / m.factorial)
          else hR y0 ρ m with hH
        have hHR : ∀ m, HR (D := D) a m y0 ρ = H m * sl := by
          intro m
          rw [HR, if_neg ha0, hH, hsl]
          dsimp only
          split
          · rfl
          · rw [mul_one]
        have hfm : ∀ m < K, (aget f m).Mem (H m) := by
          intro m hm
          rw [hf, hH]
          dsimp only
          by_cases ha : a = 1
          · rw [if_pos (show (a : ℕ) = 1 by rw [ha]; rfl), if_pos ha]
            have hy1 := h.yok_dlo h0
            rw [← hy0] at hy1
            have hhi : y0 + dminR D ^ 2 ≤ 2 ^ 20 := by
              have h3 : y0 ≤ 2 ^ 19 := y0_le hcn
              have : (2 : ℝ) ^ 19 + 1 ≤ 2 ^ 20 := by norm_num
              have h4 : dminR D ^ 2 ≤ 1 := b1.trans b2
              linarith
            exact mem_eUp (j := D.J + 1) (K := K) hy1.eta_pos (hy1.gUp hhi (D.J + 1))
              (ratio_mem (rn := rn) hy1) (fun k hk => DataOk.t_mem (D := D) a rn K k (by omega)) m hm
          · rw [if_neg (show ¬ (a : ℕ) = 1 from fun e => ha (Fin.ext e)), if_neg ha]
            have hyy := yok_y0 h0
            rw [← hy0] at hyy
            exact hyy.h0B (D := D) (a := a) (rn := rn) (K' := K) (by omega) m hm
        have he0m : e0.Mem (E0 D a y0 * sl) := by
          rw [he0, hsl]
          by_cases ha : a = 1
          · rw [if_pos (show (a : ℕ) = 1 by rw [ha]; rfl), if_pos ha]
            exact RB.mem_mul (h.expB_mem a cn)
              (mem_rbexp (RB.mem_neg (RB.mem_mul mem_piR h.dlo_mem)))
          · rw [if_neg (show ¬ (a : ℕ) = 1 from fun e => ha (Fin.ext e)), if_neg ha, mul_one]
            exact h.expB_mem a cn
        have hwm : wj.Mem W := h.wj_mem _ _ le_rfl
        have hex : ∀ i' < K, (aget c.ex i').Mem (exR D a ρ i') := fun i' hi' =>
          h.ex_mem a rn K i' hi'.le
        have hg := mem_cauchyEx hex hfm i hi
        have hb := abs_le_absHi_nat (RB.mem_mul (RB.mem_mul hg hwm) he0m)
        have e : (errB D a cn rn K : ℝ) = ∑ k ∈ Finset.range K,
            (((aget (cauchyEx c.ex f K) k * wj) * e0).absHi : ℝ) := by
          rw [hc, hwj, he0, hf, hc]
          unfold errB
          rw [if_neg han]
          dsimp only
          rw [sumNat_eq, Nat.cast_sum]
        rw [e]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k => (((aget (cauchyEx c.ex f K) k * wj) * e0).absHi : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hi))
        refine le_trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity))
          (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hb)
        rw [hE0, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        rw [hHR]; ring
      refine le_trans (mul_le_mul_of_nonneg_right hdiff (by positivity)) herr
  · exact rem_bound h a hr hrc (fun ha => by have := h17 a ha; omega) hd hy

end SQC
