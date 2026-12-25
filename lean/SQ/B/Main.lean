import SQ.B.Ewald
import SQ.B.Rigidity

/-!
# Theorems B and 1B from auxiliary functions

`AuxB d` lists the properties of the two auxiliary radial pairs `f₁ = f - V_L`, `h₁ = h - W_L`
that the proof uses.  They are constructed from the numerical certificate in
`SQ/B/Certificate.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

namespace SQ

structure AuxB (d : ℝ) where
  F : RadialPair
  H : RadialPair
  /-- `q = V_S - f₁ ≥ 0`. -/
  q_nonneg : ∀ s, 0 < s → F.f s ≤ VS s
  /-- `s_W = W_S - h₁ ≥ 0`. -/
  s_nonneg : ∀ s, 0 ≤ s → H.f s ≤ VS (s + d ^ 2)
  /-- `μ₊ = f̂ + ĥ ≥ 0` away from the origin. -/
  mup_nonneg : ∀ y, 0 < y → 0 ≤ Lh 0 0 y + Lh 0 (d ^ 2) y + F.g y + H.g y
  /-- `μ₋ = f̂ - ĥ ≥ 0` away from the origin. -/
  mum_nonneg : ∀ y, 0 < y → 0 ≤ Lh 0 0 y - Lh 0 (d ^ 2) y + F.g y - H.g y
  /-- `μ₋(0) > 0`. -/
  mu0_pos : 0 < Zz d + F.g 0 - H.g 0
  /-- Zeros of `q` are integers. -/
  q_zero : ∀ s, 0 < s → F.f s = VS s → ∃ n : ℕ, s = n
  /-- Zeros of `s_W` lie in `1/2 + 2ℕ`. -/
  s_zero : ∀ s, 0 ≤ s → H.f s = VS (s + d ^ 2) → ∃ n : ℕ, s = 1 / 2 + 2 * n
  q_contact : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 →
    F.f ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = VS ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
  s_contact : ∀ a b : ℤ,
    H.f (((a : ℝ) + 1 / 2) ^ 2 + ((b : ℝ) + 1 / 2) ^ 2) =
      VS (((a : ℝ) + 1 / 2) ^ 2 + ((b : ℝ) + 1 / 2) ^ 2 + d ^ 2)
  mup_contact : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → Even (a + b) →
    Lh 0 0 ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + Lh 0 (d ^ 2) ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
      + F.g ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + H.g ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = 0
  mum_contact : ∀ a b : ℤ, Odd (a + b) →
    Lh 0 0 ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - Lh 0 (d ^ 2) ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
      + F.g ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - H.g ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = 0

namespace AuxB

variable {d : ℝ} (A : AuxB d)

/-- `μ₋(0)`, the constant of Theorem B for unequal numbers of points. -/
noncomputable def mu0 : ℝ := Zz d + A.F.g 0 - A.H.g 0

/-- `-(f(0) + q̂(0) + ŝ(0))`. -/
noncomputable def B0 : ℝ := A.F.g 0 + A.H.g 0 - A.F.f 0 - VLt 0 0 - SI 0 - SI (d ^ 2)

/-- `q(|x_i - x_j + λ_k|²)`, omitting a point with itself. -/
noncomputable def qTerm (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (i j : Fin n) (k : Fin 2 → ℤ) : ℝ :=
  if i = j ∧ k = 0 then 0 else
    VS (‖x i - x j + lvec B k‖ ^ 2) - A.F.f (‖x i - x j + lvec B k‖ ^ 2)

/-- `s_W(|x_i - y_j + λ_k|²)`. -/
noncomputable def sTerm (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) (i : Fin n) (j : Fin n') (k : Fin 2 → ℤ) : ℝ :=
  VS (‖x i - y j + lvec B k‖ ^ 2 + d ^ 2) - A.H.f (‖x i - y j + lvec B k‖ ^ 2)

noncomputable def Qsum (C : Bilayer) : ℝ :=
  (1 / 2) * (∑ i, ∑ j, ∑' k, A.qTerm C.basis C.X i j k)
  + (1 / 2) * (∑ i, ∑ j, ∑' k, A.qTerm C.basis C.Y i j k)
  + ∑ i, ∑ j, ∑' k, A.sTerm C.basis C.X C.Y i j k

/-- `μ₊ |S_X + S_Y|² + μ₋ |S_X - S_Y|²` at a nonzero dual vector. -/
noncomputable def muTerm (C : Bilayer) (m : Fin 2 → ℤ) : ℝ :=
  if m = 0 then 0 else
    (Lh 0 0 (‖dvec C.basis m‖ ^ 2) + Lh 0 (d ^ 2) (‖dvec C.basis m‖ ^ 2)
        + A.F.g (‖dvec C.basis m‖ ^ 2) + A.H.g (‖dvec C.basis m‖ ^ 2))
      * Complex.normSq (SF C.basis C.X m + SF C.basis C.Y m)
    + (Lh 0 0 (‖dvec C.basis m‖ ^ 2) - Lh 0 (d ^ 2) (‖dvec C.basis m‖ ^ 2)
        + A.F.g (‖dvec C.basis m‖ ^ 2) - A.H.g (‖dvec C.basis m‖ ^ 2))
      * Complex.normSq (SF C.basis C.X m - SF C.basis C.Y m)

lemma incongruent_lvec {C : Bilayer} {n : ℕ} {x : Fin n → Plane}
    (hx : ∀ i j k, x i - x j = latVec C.basis k → i = j) {i j : Fin n} {k : Fin 2 → ℤ}
    (h : ¬(i = j ∧ k = 0)) : x i - x j + lvec C.basis k ≠ 0 := by
  intro h0
  have h1 : x i - x j = latVec C.basis (-k) := by
    have h2 : latVec C.basis (-k) = -lvec C.basis k := by rw [latVec_eq_lvec]; simp [lvec]
    rw [h2]; exact eq_neg_of_add_eq_zero_left h0
  have hij := hx i j (-k) h1
  refine h ⟨hij, ?_⟩
  rw [hij, sub_self, zero_add] at h0
  have h3 := Fintype.linearIndependent_iff.mp C.basis.linearIndependent (fun l => (k l : ℝ)) h0
  funext l
  exact_mod_cast h3 l

lemma qTerm_nonneg {C : Bilayer} {n : ℕ} {x : Fin n → Plane}
    (hx : ∀ i j k, x i - x j = latVec C.basis k → i = j) (i j : Fin n) (k : Fin 2 → ℤ) :
    0 ≤ A.qTerm C.basis x i j k := by
  unfold qTerm
  split
  · exact le_rfl
  · rename_i h
    have hne := incongruent_lvec hx h
    have hpos : 0 < ‖x i - x j + lvec C.basis k‖ ^ 2 := by
      have := norm_pos_iff.mpr hne; positivity
    exact sub_nonneg.mpr (A.q_nonneg _ hpos)

lemma sTerm_nonneg (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) (i : Fin n) (j : Fin n') (k : Fin 2 → ℤ) : 0 ≤ A.sTerm B x y i j k :=
  sub_nonneg.mpr (A.s_nonneg _ (sq_nonneg _))

lemma summable_F_ite (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (i j : Fin n) : Summable (fun k : Fin 2 → ℤ =>
      if i = j ∧ k = 0 then A.F.f 0 else 0) := by
  refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
  rw [Finset.mem_singleton] at hk
  exact if_neg (fun h => hk h.2)

lemma qTerm_eq (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (i j : Fin n) (k : Fin 2 → ℤ) :
    A.qTerm B x i j k =
      (if i = j ∧ k = 0 then 0 else VS (‖x i - x j + lvec B k‖ ^ 2))
      - A.F.f (‖x i - x j + lvec B k‖ ^ 2) + (if i = j ∧ k = 0 then A.F.f 0 else 0) := by
  unfold qTerm
  by_cases h : i = j ∧ k = 0
  · have h0 : lvec B (0 : Fin 2 → ℤ) = 0 := by simp [lvec]
    obtain ⟨rfl, rfl⟩ := h
    simp [h0]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma summable_qTerm (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane)
    (i j : Fin n) : Summable (A.qTerm B x i j) := by
  have h := ((summable_shortSelf_term B x i j).sub (A.F.summable_shift B (x i - x j))).add
    (A.summable_F_ite B x i j)
  exact h.congr (fun k => (A.qTerm_eq B x i j k).symm)

lemma summable_sTerm (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) (i : Fin n) (j : Fin n') : Summable (A.sTerm B x y i j) :=
  (summable_lattice_VS B (x i - y j) (sq_nonneg d)).sub (A.H.summable_shift B (x i - y j))

lemma shortSelf_eq (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane) :
    shortSelf 0 B x = (∑ i, ∑ j, ∑' k, A.qTerm B x i j k)
      + (covol B)⁻¹ * ∑' m, A.F.g (‖dvec B m‖ ^ 2) * cr B x x m - n * A.F.f 0 := by
  rw [← lattice_pairs A.F B x x]
  have hn : (n : ℝ) * A.F.f 0 = ∑ i : Fin n, ∑ j : Fin n, if i = j then A.F.f 0 else 0 := by
    simp
  rw [hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  unfold shortSelf
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 := A.summable_qTerm B x i j
  have h2 := A.F.summable_shift B (x i - x j)
  have h3 := A.summable_F_ite B x i j
  have h4 : (∑' k : Fin 2 → ℤ, if i = j ∧ k = 0 then A.F.f 0 else 0) =
      if i = j then A.F.f 0 else 0 := by
    rw [tsum_eq_single 0 (fun k hk => if_neg (fun h => hk h.2))]
    simp
  rw [← h4, ← h1.tsum_add h2, ← (h1.add h2).tsum_sub h3]
  refine tsum_congr (fun k => ?_)
  rw [A.qTerm_eq]
  split
  · rename_i h
    have h0 : lvec B (0 : Fin 2 → ℤ) = 0 := by simp [lvec]
    obtain ⟨rfl, rfl⟩ := h
    simp [h0]
  · simp

lemma shortCross_eq (B : Module.Basis (Fin 2) ℝ Plane) {n n' : ℕ} (x : Fin n → Plane)
    (y : Fin n' → Plane) :
    shortCross 0 d B x y = (∑ i, ∑ j, ∑' k, A.sTerm B x y i j k)
      + (covol B)⁻¹ * ∑' m, A.H.g (‖dvec B m‖ ^ 2) * cr B x y m := by
  rw [← lattice_pairs A.H B x y, ← Finset.sum_add_distrib]
  unfold shortCross
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← (A.summable_sTerm B x y i j).tsum_add (A.H.summable_shift B (x i - y j))]
  refine tsum_congr (fun k => ?_)
  unfold sTerm
  simp

lemma muTerm_eq (C : Bilayer) (m : Fin 2 → ℤ) :
    A.muTerm C m = 2 * dualTerm 0 d C m +
      (if m = 0 then 0 else
        4 * (A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m) / 2
        + 4 * (A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m) / 2
        + 4 * (A.H.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)) := by
  unfold muTerm dualTerm
  split
  · simp
  · rw [cr_self, cr_self]
    unfold cr
    rw [Complex.normSq_add, Complex.normSq_sub]
    ring

lemma summable_dualTerm0 (C : Bilayer) : Summable (dualTerm 0 d C) := by
  obtain ⟨c0, hc0, hlow⟩ := dvec_norm_lower C.basis
  set K : ℝ := (∫ τ in Ioc 0 π, wgt τ) * (π * (2 / (π ^ 2 * c0))) with hK
  have hI : 0 ≤ ∫ τ in Ioc 0 π, wgt τ :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => wgt_nonneg _
  have hEs : Summable (fun m : Fin 2 → ℤ =>
      Real.exp (-(π ^ 2 / (2 * (π + 1))) * ‖dvec C.basis m‖ ^ 2)) := by
    have hk : 0 < π ^ 2 / (2 * (π + 1)) := by have := Real.pi_pos; positivity
    obtain ⟨D, hD⟩ := exp_le_quad hk
    refine Complex.summable_ofReal.mp (summable_dvec C.basis
      (quadDecay_radial (f := fun s => Real.exp (-(π ^ 2 / (2 * (π + 1))) * s)) ⟨D, fun s hs => ?_⟩))
    rw [abs_of_pos (Real.exp_pos _)]; exact hD s hs
  have hbound : ∀ c : ℝ, 0 ≤ c → ∀ m : Fin 2 → ℤ, m ≠ 0 →
      |Lh 0 c (‖dvec C.basis m‖ ^ 2)| ≤
        K * Real.exp (-(π ^ 2 / (2 * (π + 1))) * ‖dvec C.basis m‖ ^ 2) := by
    intro c hc m hm
    have hy : 0 < ‖dvec C.basis m‖ ^ 2 := hc0.trans_le (hlow m hm)
    refine (abs_Lh_le le_rfl zero_le_one hc hy).trans ?_
    have h1 : 2 / (π ^ 2 * ‖dvec C.basis m‖ ^ 2) ≤ 2 / (π ^ 2 * c0) := by
      have := Real.pi_pos
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hlow m hm) (sq_nonneg _))
    have h2 : Real.exp (-(π ^ 2 * ‖dvec C.basis m‖ ^ 2) / (2 * (π + 1))) =
        Real.exp (-(π ^ 2 / (2 * (π + 1))) * ‖dvec C.basis m‖ ^ 2) := by
      congr 1; ring
    rw [h2, hK]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) Real.pi_pos.le) hI).trans (le_of_eq ?_)
    ring
  refine Summable.of_norm_bounded ((hEs.mul_left K).mul_right
    ((C.n₁ : ℝ) * C.n₁ + C.n₂ * C.n₂ + 2 * (C.n₁ * C.n₂))) (fun m => ?_)
  unfold dualTerm
  have hKE : 0 ≤ K * Real.exp (-(π ^ 2 / (2 * (π + 1))) * ‖dvec C.basis m‖ ^ 2) :=
    mul_nonneg (mul_nonneg hI (by positivity)) (Real.exp_pos _).le
  split
  · rw [norm_zero]
    exact mul_nonneg hKE (by positivity)
  · rename_i hm
    have h1 := hbound 0 le_rfl m hm
    have h2 := hbound _ (sq_nonneg d) m hm
    have a1 := abs_cr_le C.basis C.X C.X m
    have a2 := abs_cr_le C.basis C.Y C.Y m
    have a3 := abs_cr_le C.basis C.X C.Y m
    rw [Real.norm_eq_abs, mul_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← mul_add, abs_mul]
      exact mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add a1 a2)) (abs_nonneg _) hKE
    · rw [abs_mul, abs_mul, abs_two, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 a3 (abs_nonneg _) hKE)
        zero_le_two).trans (le_of_eq ?_)
      ring

lemma summable_muTerm (C : Bilayer) : Summable (A.muTerm C) := by
  have h1 := summable_pair_cr A.F C.basis C.X C.X
  have h2 := summable_pair_cr A.F C.basis C.Y C.Y
  have h3 := summable_pair_cr A.H C.basis C.X C.Y
  have h := (((h1.mul_left 4).div_const 2).add ((h2.mul_left 4).div_const 2)).add (h3.mul_left 4)
  have h' := h.update 0 0
  refine ((summable_dualTerm0 (d := d) C).mul_left 2 |>.add h').congr (fun m => ?_)
  rw [A.muTerm_eq]
  congr 1
  by_cases hm : m = 0
  · simp [hm]
  · rw [Function.update_of_ne hm, if_neg hm]

lemma tsum_muTerm (C : Bilayer) :
    ∑' m, A.muTerm C m = 2 * ∑' m, dualTerm 0 d C m
      + 2 * ((∑' m, A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m)
          + (∑' m, A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m)
          + 2 * (∑' m, A.H.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)
          - (A.F.g 0 * ((C.n₁ : ℝ) * C.n₁ + C.n₂ * C.n₂) + 2 * A.H.g 0 * (C.n₁ * C.n₂))) := by
  have h1 := summable_pair_cr A.F C.basis C.X C.X
  have h2 := summable_pair_cr A.F C.basis C.Y C.Y
  have h3 := summable_pair_cr A.H C.basis C.X C.Y
  have h := (h1.add h2).add (h3.mul_left 2)
  have hsum : ∑' m, A.muTerm C m = 2 * ∑' m, dualTerm 0 d C m
      + 2 * ∑' m, (if m = 0 then 0 else
        A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m
        + A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m
        + 2 * (A.H.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)) := by
    have hu : Summable (fun m : Fin 2 → ℤ => if m = 0 then (0 : ℝ) else
        A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.X m
        + A.F.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.Y C.Y m
        + 2 * (A.H.g (‖dvec C.basis m‖ ^ 2) * cr C.basis C.X C.Y m)) := by
      refine (h.update 0 0).congr (fun m => ?_)
      by_cases hm : m = 0
      · simp [hm]
      · rw [Function.update_of_ne hm, if_neg hm]
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_dualTerm0 (d := d) C).mul_left 2).tsum_add (hu.mul_left 2)]
    refine tsum_congr (fun m => ?_)
    rw [A.muTerm_eq]
    congr 1
    split
    · simp
    · ring
  rw [hsum]
  congr 2
  have e := h.tsum_eq_add_tsum_ite 0
  rw [h1.add h2 |>.tsum_add (h3.mul_left 2), h1.tsum_add h2, tsum_mul_left] at e
  rw [e]
  simp only [dvec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    cr_zero]
  ring

/-- **The energy identity** (Proposition 3.3). -/
lemma ewald_identity (C : Bilayer) :
    ewald C d = A.Qsum C + (4 * cellArea C.basis)⁻¹ * ∑' m, A.muTerm C m
      + C.dn ^ 2 / cellArea C.basis * A.mu0 + cellArea C.basis * A.B0 := by
  rw [A.tsum_muTerm]
  unfold ewald Qsum mu0 B0
  rw [A.shortSelf_eq, A.shortSelf_eq, A.shortCross_eq, ← cellArea_eq_covol]
  have hA := (cellArea_pos C.basis).ne'
  have hn : (C.n₁ : ℝ) + C.n₂ = 2 * cellArea C.basis := C.filling
  have h1 : (C.n₁ : ℝ) = cellArea C.basis + C.dn := by unfold Bilayer.dn; linarith
  have h2 : (C.n₂ : ℝ) = cellArea C.basis - C.dn := by unfold Bilayer.dn; linarith
  rw [h1, h2]
  field_simp
  ring

/-! ### The reference configuration -/

lemma dvec_square (m : Fin 2 → ℤ) : dvec squareBilayer.basis m = intVec m := by
  have h : bmat squareBilayer.basis = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bmat, squareBilayer]
  unfold dvec
  rw [h, inv_one, Matrix.transpose_one, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp [intVec, icast]

lemma lvec_square (k : Fin 2 → ℤ) : lvec squareBilayer.basis k = intVec k := by
  rw [← latVec_eq_lvec]
  ext i; fin_cases i <;> simp [latVec, intVec, squareBilayer]

lemma norm_sq_intVec (k : Fin 2 → ℤ) : ‖intVec k‖ ^ 2 = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  simp [intVec, sq]

lemma cellArea_square : cellArea squareBilayer.basis = 1 := by
  have h := squareBilayer.filling
  have h1 : squareBilayer.n₁ = 1 := rfl
  have h2 : squareBilayer.n₂ = 1 := rfl
  rw [h1, h2] at h
  push_cast at h
  linarith

lemma Qsum_square : A.Qsum squareBilayer = 0 := by
  have hq : ∀ (x : Fin 1 → Plane) (i j : Fin 1) (k : Fin 2 → ℤ),
      A.qTerm squareBilayer.basis x i j k = 0 := by
    intro x i j k
    unfold qTerm
    split
    · rfl
    · rename_i h
      have hk : k ≠ 0 := fun h0 => h ⟨Subsingleton.elim i j, h0⟩
      have hk' : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hk
        funext l; fin_cases l
        exacts [h0.1, h0.2]
      rw [Subsingleton.elim i j, sub_self, zero_add, lvec_square, norm_sq_intVec,
        A.q_contact _ _ hk', sub_self]
  have hs : ∀ (i j : Fin 1) (k : Fin 2 → ℤ),
      A.sTerm squareBilayer.basis squareBilayer.X squareBilayer.Y i j k = 0 := by
    intro i j k
    unfold sTerm
    have e : ‖squareBilayer.X i - squareBilayer.Y j + lvec squareBilayer.basis k‖ ^ 2 =
        (((k 0 - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 + (((k 1 - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 := by
      have h1 : squareBilayer.X i = 0 := rfl
      have h2 : squareBilayer.Y j = halfVec := rfl
      rw [h1, h2, zero_sub, lvec_square, ← real_inner_self_eq_norm_sq, inner_plane]
      simp [halfVec, intVec]
      ring
    rw [e, A.s_contact, sub_self]
  unfold Qsum
  have z : ∀ (x : Fin 1 → Plane) (i j : Fin 1),
      ∑' k, A.qTerm squareBilayer.basis x i j k = 0 := fun x i j => by
    rw [tsum_congr (hq x i j), tsum_zero]
  have z' : ∀ (i j : Fin 1),
      ∑' k, A.sTerm squareBilayer.basis squareBilayer.X squareBilayer.Y i j k = 0 := fun i j => by
    rw [tsum_congr (hs i j), tsum_zero]
  have e1 : ∀ x : Fin squareBilayer.n₁ → Plane,
      ∑ i, ∑ j, ∑' k, A.qTerm squareBilayer.basis x i j k = 0 := fun x =>
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => z x i j))
  have e2 : ∀ x : Fin squareBilayer.n₂ → Plane,
      ∑ i, ∑ j, ∑' k, A.qTerm squareBilayer.basis x i j k = 0 := fun x =>
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => z x i j))
  have e3 : ∑ i, ∑ j, ∑' k,
      A.sTerm squareBilayer.basis squareBilayer.X squareBilayer.Y i j k = 0 :=
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => z' i j))
  rw [e1, e2, e3]
  ring

lemma SF_square_X (m : Fin 2 → ℤ) : SF squareBilayer.basis squareBilayer.X m = 1 := by
  unfold SF
  have : ∀ i : Fin squareBilayer.n₁, Complex.exp (2 * π * Complex.I *
      (inner ℝ (squareBilayer.X i) (dvec squareBilayer.basis m) : ℝ)) = 1 := by
    intro i
    have h : squareBilayer.X i = 0 := rfl
    rw [h, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  have h1 : squareBilayer.n₁ = 1 := rfl
  simp [h1]

lemma exp_pi_int (n : ℤ) : Complex.exp (π * Complex.I * n) = (-1 : ℂ) ^ n := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma inner_half (m : Fin 2 → ℤ) :
    (inner ℝ halfVec (intVec m) : ℝ) = ((m 0 + m 1 : ℤ) : ℝ) / 2 := by
  rw [inner_plane]
  simp [halfVec, intVec]
  ring

lemma SF_square_Y (m : Fin 2 → ℤ) :
    SF squareBilayer.basis squareBilayer.Y m = (-1 : ℂ) ^ (m 0 + m 1) := by
  unfold SF
  have : ∀ i : Fin squareBilayer.n₂, Complex.exp (2 * π * Complex.I *
      (inner ℝ (squareBilayer.Y i) (dvec squareBilayer.basis m) : ℝ)) =
      (-1 : ℂ) ^ (m 0 + m 1) := by
    intro i
    have h : squareBilayer.Y i = halfVec := rfl
    rw [h, dvec_square, inner_half, ← exp_pi_int]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  have h1 : squareBilayer.n₂ = 1 := rfl
  simp [h1]

lemma muTerm_square (m : Fin 2 → ℤ) : A.muTerm squareBilayer m = 0 := by
  unfold muTerm
  split
  · rfl
  · rename_i hm
    have hm' : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hm
      funext l; fin_cases l
      exacts [h0.1, h0.2]
    rw [SF_square_X, SF_square_Y, dvec_square, norm_sq_intVec]
    rcases Int.even_or_odd (m 0 + m 1) with he | ho
    · rw [he.neg_one_zpow, sub_self, map_zero, mul_zero, add_zero,
        A.mup_contact _ _ hm' he, zero_mul]
    · rw [ho.neg_one_zpow, add_neg_cancel, map_zero, mul_zero, zero_add,
        A.mum_contact _ _ ho, zero_mul]

lemma ewald_square : ewald squareBilayer d = A.B0 := by
  rw [A.ewald_identity, A.Qsum_square, tsum_congr A.muTerm_square, tsum_zero, cellArea_square]
  have : squareBilayer.dn = 0 := by simp [Bilayer.dn, squareBilayer]
  rw [this]
  ring

include A in
lemma hasEnergy_square (hd : d ≠ 0) : HasEnergy squareBilayer d (eSq d) := by
  have h := hasEnergy_ewald squareBilayer hd
  have e : eSq d = ewald squareBilayer d := h.limUnder_eq
  rw [e]; exact h

lemma eSq_eq (hd : d ≠ 0) : eSq d = A.B0 := by
  rw [← A.ewald_square]
  exact (hasEnergy_ewald squareBilayer hd).limUnder_eq

/-! ### The inequality and the equality case -/

lemma Qsum_nonneg (C : Bilayer) : 0 ≤ A.Qsum C := by
  unfold Qsum
  have h1 : 0 ≤ ∑ i, ∑ j, ∑' k, A.qTerm C.basis C.X i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      tsum_nonneg (A.qTerm_nonneg C.X_incongruent i j)
  have h2 : 0 ≤ ∑ i, ∑ j, ∑' k, A.qTerm C.basis C.Y i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      tsum_nonneg (A.qTerm_nonneg C.Y_incongruent i j)
  have h3 : 0 ≤ ∑ i, ∑ j, ∑' k, A.sTerm C.basis C.X C.Y i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      tsum_nonneg (A.sTerm_nonneg _ _ _ i j)
  positivity

lemma muTerm_nonneg (C : Bilayer) (m : Fin 2 → ℤ) : 0 ≤ A.muTerm C m := by
  unfold muTerm
  split
  · exact le_rfl
  · rename_i hm
    obtain ⟨c0, hc0, hlow⟩ := dvec_norm_lower C.basis
    have hy : 0 < ‖dvec C.basis m‖ ^ 2 := hc0.trans_le (hlow m hm)
    exact add_nonneg (mul_nonneg (A.mup_nonneg _ hy) (Complex.normSq_nonneg _))
      (mul_nonneg (A.mum_nonneg _ hy) (Complex.normSq_nonneg _))

lemma ewald_ge (C : Bilayer) (hd : d ≠ 0) :
    cellArea C.basis * eSq d + C.dn ^ 2 / cellArea C.basis * A.mu0 ≤ ewald C d ∧
    (ewald C d = cellArea C.basis * eSq d + C.dn ^ 2 / cellArea C.basis * A.mu0 →
      A.Qsum C = 0) := by
  rw [A.ewald_identity, A.eSq_eq hd]
  have hA := cellArea_pos C.basis
  have h1 := A.Qsum_nonneg C
  have h2 : 0 ≤ (4 * cellArea C.basis)⁻¹ * ∑' m, A.muTerm C m :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (tsum_nonneg (A.muTerm_nonneg C))
  exact ⟨by linarith, fun h => by linarith⟩

lemma contacts_of_Qsum_eq_zero (C : Bilayer) (h : A.Qsum C = 0) :
    Contacts C.basis C.X C.Y := by
  have hq : ∀ {n : ℕ} (x : Fin n → Plane), (∀ i j k, x i - x j = latVec C.basis k → i = j) →
      0 ≤ ∑ i, ∑ j, ∑' k, A.qTerm C.basis x i j k := fun x hx =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => tsum_nonneg (A.qTerm_nonneg hx i j)
  have h1 := hq C.X C.X_incongruent
  have h2 := hq C.Y C.Y_incongruent
  have h3 : 0 ≤ ∑ i, ∑ j, ∑' k, A.sTerm C.basis C.X C.Y i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      tsum_nonneg (A.sTerm_nonneg _ _ _ i j)
  unfold Qsum at h
  have z1 : ∑ i, ∑ j, ∑' k, A.qTerm C.basis C.X i j k = 0 := by linarith
  have z2 : ∑ i, ∑ j, ∑' k, A.qTerm C.basis C.Y i j k = 0 := by linarith
  have z3 : ∑ i, ∑ j, ∑' k, A.sTerm C.basis C.X C.Y i j k = 0 := by linarith
  have zero_of : ∀ {n n' : ℕ} (t : Fin n → Fin n' → (Fin 2 → ℤ) → ℝ),
      (∀ i j k, 0 ≤ t i j k) → (∀ i j, Summable (t i j)) → ∑ i, ∑ j, ∑' k, t i j k = 0 →
      ∀ i j k, t i j k = 0 := by
    intro n n' t h0 hs hz i j k
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => tsum_nonneg (h0 i j))).mp hz i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => tsum_nonneg (h0 i j))).mp a j
      (Finset.mem_univ _)
    have c := (hs i j).le_tsum k (fun k' _ => h0 i j k')
    rw [b] at c
    exact le_antisymm c (h0 i j k)
  have self : ∀ {n : ℕ} (x : Fin n → Plane), (∀ i j k, x i - x j = latVec C.basis k → i = j) →
      (∑ i, ∑ j, ∑' k, A.qTerm C.basis x i j k = 0) →
      ∀ i j k, ∃ m : ℕ, ‖x i - x j + latVec C.basis k‖ ^ 2 = m := by
    intro n x hx hz i j k
    have h0 := zero_of (A.qTerm C.basis x) (A.qTerm_nonneg hx) (A.summable_qTerm C.basis x) hz i j k
    rw [latVec_eq_lvec]
    by_cases hc : i = j ∧ k = 0
    · have h00 : lvec C.basis (0 : Fin 2 → ℤ) = 0 := by simp [lvec]
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨0, by simp [h00]⟩
    · unfold qTerm at h0
      rw [if_neg hc] at h0
      have hne := incongruent_lvec hx hc
      have hpos : 0 < ‖x i - x j + lvec C.basis k‖ ^ 2 := by
        have := norm_pos_iff.mpr hne; positivity
      exact A.q_zero _ hpos (by linarith)
  refine ⟨C.X_incongruent, C.Y_incongruent, self C.X C.X_incongruent z1,
    self C.Y C.Y_incongruent z2, fun i j k => ?_⟩
  have h0 := zero_of (A.sTerm C.basis C.X C.Y) (A.sTerm_nonneg _ _ _)
    (A.summable_sTerm C.basis C.X C.Y) z3 i j k
  rw [latVec_eq_lvec]
  unfold sTerm at h0
  exact A.s_zero _ (sq_nonneg _) (by linarith)

/-! ### Staggered square lattices attain the bound -/

lemma summable_coulomb {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    Summable (fun k : Fin 2 → ℤ => coulomb t (‖x + lvec B k‖ ^ 2 + c)) := by
  obtain ⟨D, hD⟩ := exp_le_quad ht
  have h := summable_lattice_decay B x (f := fun s => Real.exp (-t * s))
    ⟨D, fun s hs => by rw [abs_of_pos (Real.exp_pos _)]; exact hD s hs⟩
  refine Summable.of_norm_bounded_eventually h ?_
  refine eventually_cofinite.mpr ((finite_lattice_ball B x).subset (fun k hk => ?_))
  simp only [mem_setOf_eq] at hk ⊢
  by_contra h1
  apply hk
  have hs : 1 < ‖x + lvec B k‖ ^ 2 + c := by linarith [not_le.mp h1]
  unfold coulomb
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
  have h2 : 1 ≤ Real.sqrt (‖x + lvec B k‖ ^ 2 + c) := by
    rw [Real.one_le_sqrt]; exact hs.le
  refine (div_le_self (Real.exp_pos _).le h2).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- One row of a lattice sum over a layer which is a translate of `ℤ²`. -/
lemma row_sum (C : Bilayer) (φ : Plane ≃ₗᵢ[ℝ] Plane) (x₀ : Plane) {n : ℕ} (y : Fin n → Plane)
    (hy : ∀ i j k, y i - y j = latVec C.basis k → i = j) (c₁ c₂ : Plane)
    (hset : {q | ∃ i k, q = y i + latVec C.basis k} = {q | ∃ m, q = x₀ + φ (intVec m + c₂)})
    (p : Plane) (a : Fin 2 → ℤ) (hp : p = x₀ + φ (intVec a + c₁)) (F : ℝ → ℝ)
    (hF : Summable (fun m : Fin 2 → ℤ => F (‖intVec m - (c₂ - c₁)‖ ^ 2))) :
    ∑ j, ∑' k, F (‖p - y j + latVec C.basis k‖ ^ 2) =
      ∑' m : Fin 2 → ℤ, F (‖intVec m - (c₂ - c₁)‖ ^ 2) := by
  have hneg : ∀ k, latVec C.basis (-k) = -latVec C.basis k := by
    intro k; simp [latVec]; module
  have hsub : ∀ k l, latVec C.basis (k - l) = latVec C.basis k - latVec C.basis l := by
    intro k l; simp [latVec]; module
  have hmem : ∀ z : Fin n × (Fin 2 → ℤ), ∃ m : Fin 2 → ℤ,
      y z.1 + latVec C.basis (-z.2) = x₀ + φ (intVec m + c₂) := by
    intro z
    have : y z.1 + latVec C.basis (-z.2) ∈ {q | ∃ i k, q = y i + latVec C.basis k} :=
      ⟨z.1, -z.2, rfl⟩
    rw [hset] at this
    exact this
  choose g hg using hmem
  have hisub : ∀ a b : Fin 2 → ℤ, intVec (a - b) = intVec a - intVec b := by
    intro a b; ext i; fin_cases i <;> simp [intVec]
  have hiinj : Function.Injective intVec := by
    intro a b h
    funext l
    have := congrArg (fun v : Plane => v l) h
    fin_cases l <;> · simp [intVec] at this; exact_mod_cast this
  have hval : ∀ z : Fin n × (Fin 2 → ℤ),
      ‖p - y z.1 + latVec C.basis z.2‖ ^ 2 = ‖intVec (a - g z) - (c₂ - c₁)‖ ^ 2 := by
    intro z
    have e : p - y z.1 + latVec C.basis z.2 = φ (intVec (a - g z) - (c₂ - c₁)) := by
      have h1 : p - y z.1 + latVec C.basis z.2 = p - (y z.1 + latVec C.basis (-z.2)) := by
        rw [hneg]; abel
      have h2 : intVec (a - g z) - (c₂ - c₁) =
          (intVec a + c₁) - (intVec (g z) + c₂) := by
        rw [hisub]; abel
      rw [h1, hg, hp, h2, map_sub φ]
      abel
    rw [e, φ.norm_map]
  have hbij : Function.Bijective (fun z : Fin n × (Fin 2 → ℤ) => a - g z) := by
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ h
      have h1 : g (i, k) = g (j, l) := sub_right_injective h
      have h2 : y i + latVec C.basis (-k) = y j + latVec C.basis (-l) := by
        rw [hg (i, k), hg (j, l), h1]
      have h3 : y i - y j = latVec C.basis (k - l) := by
        rw [hneg, hneg] at h2
        rw [hsub, sub_eq_iff_eq_add]
        have e : y i = (y i + -latVec C.basis k) + latVec C.basis k := by abel
        rw [e, h2]
        abel
      have hij := hy i j _ h3
      subst hij
      rw [sub_self] at h3
      have h4 := Fintype.linearIndependent_iff.mp C.basis.linearIndependent
        (fun l' => (((k - l) l' : ℤ) : ℝ)) (by rw [Fin.sum_univ_two]; exact h3.symm)
      have : k = l := by
        funext l'
        have : (k - l) l' = 0 := by exact_mod_cast h4 l'
        rw [Pi.sub_apply] at this
        omega
      rw [this]
    · intro m
      have : x₀ + φ (intVec (a - m) + c₂) ∈ {q | ∃ m, q = x₀ + φ (intVec m + c₂)} :=
        ⟨a - m, rfl⟩
      rw [← hset] at this
      obtain ⟨i, k, hik⟩ := this
      refine ⟨(i, -k), ?_⟩
      have h1 := hg (i, -k)
      simp only [neg_neg] at h1
      rw [← hik] at h1
      have h2 := φ.injective (add_left_cancel h1)
      have h4 : a - m = g (i, -k) := hiinj (add_right_cancel h2)
      show a - g (i, -k) = m
      rw [← h4]; abel
  set e := Equiv.ofBijective _ hbij with he
  have hprod : Summable (fun z : Fin n × (Fin 2 → ℤ) =>
      F (‖p - y z.1 + latVec C.basis z.2‖ ^ 2)) :=
    (e.summable_iff.mpr hF).congr (fun z => by rw [hval]; rfl)
  rw [← e.tsum_eq (fun m => F (‖intVec m - (c₂ - c₁)‖ ^ 2))]
  have e2 : (∑' z, F (‖intVec (e z) - (c₂ - c₁)‖ ^ 2)) =
      ∑' z : Fin n × (Fin 2 → ℤ), F (‖p - y z.1 + latVec C.basis z.2‖ ^ 2) :=
    tsum_congr (fun z => by rw [hval]; rfl)
  rw [e2, hprod.tsum_prod' (fun j => hprod.comp_injective (fun a b h => (Prod.mk.inj h).2)),
    tsum_fintype]

lemma coulomb_zero (t : ℝ) : coulomb t 0 = 0 := by simp [coulomb]

lemma selfSum_eq (t : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ} (x : Fin n → Plane) :
    selfSum t B x = ∑ i, ∑ j, ∑' k, coulomb t (‖x i - x j + latVec B k‖ ^ 2) := by
  unfold selfSum
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => tsum_congr (fun k => ?_)))
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    have h0 : latVec B (0 : Fin 2 → ℤ) = 0 := by simp [latVec]
    rw [sub_self, h0, add_zero, norm_zero, zero_pow two_ne_zero, coulomb_zero]
  · rfl

/-- A staggered square lattice with equal layers has the reference energy (directly from the
regularised lattice sums). -/
lemma regEnergy_staggered (C : Bilayer) (hn : C.n₁ = C.n₂) (hs : C.IsStaggeredSquare)
    {d' t : ℝ} (ht : 0 < t) :
    C.regEnergy d' t = (C.n₁ : ℝ) * squareBilayer.regEnergy d' t := by
  obtain ⟨φ, x₀, hX, hY⟩ := hs
  have hA : cellArea C.basis = C.n₁ := by
    have := C.filling
    rw [← hn] at this
    linarith
  have hX' : {q | ∃ i k, q = C.X i + latVec C.basis k} =
      {q | ∃ m, q = x₀ + φ (intVec m + 0)} := by
    simpa only [add_zero] using hX
  have hsq : ∀ (c : Plane) (e : ℝ), 0 ≤ e →
      Summable (fun m : Fin 2 → ℤ => coulomb t (‖intVec m - c‖ ^ 2 + e)) := by
    intro c e he
    refine (summable_coulomb ht he squareBilayer.basis (-c)).congr (fun m => ?_)
    rw [lvec_square, neg_add_eq_sub]
  have hsq0 : ∀ c : Plane, Summable (fun m : Fin 2 → ℤ => coulomb t (‖intVec m - c‖ ^ 2)) :=
    fun c => (hsq c 0 le_rfl).congr (fun m => by rw [add_zero])
  have hmemX : ∀ i, ∃ a : Fin 2 → ℤ, C.X i = x₀ + φ (intVec a + 0) := by
    intro i
    have : C.X i ∈ {q | ∃ i k, q = C.X i + latVec C.basis k} :=
      ⟨i, 0, by simp [latVec]⟩
    rw [hX'] at this
    exact this
  have hmemY : ∀ i, ∃ a : Fin 2 → ℤ, C.Y i = x₀ + φ (intVec a + halfVec) := by
    intro i
    have : C.Y i ∈ {q | ∃ i k, q = C.Y i + latVec C.basis k} :=
      ⟨i, 0, by simp [latVec]⟩
    rw [hY] at this
    exact this
  set S : ℝ := ∑' m : Fin 2 → ℤ, coulomb t (‖intVec m‖ ^ 2) with hS
  set W : ℝ := ∑' m : Fin 2 → ℤ, coulomb t (‖intVec m - halfVec‖ ^ 2 + d' ^ 2) with hW
  have sX : selfSum t C.basis C.X = C.n₁ * S := by
    rw [selfSum_eq]
    have : ∀ i, ∑ j, ∑' k, coulomb t (‖C.X i - C.X j + latVec C.basis k‖ ^ 2) = S := by
      intro i
      obtain ⟨a, ha⟩ := hmemX i
      rw [row_sum C φ x₀ C.X C.X_incongruent 0 0 hX' (C.X i) a ha (coulomb t) (hsq0 (0 - 0)), hS]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  have sY : selfSum t C.basis C.Y = C.n₂ * S := by
    rw [selfSum_eq]
    have : ∀ i, ∑ j, ∑' k, coulomb t (‖C.Y i - C.Y j + latVec C.basis k‖ ^ 2) = S := by
      intro i
      obtain ⟨a, ha⟩ := hmemY i
      rw [row_sum C φ x₀ C.Y C.Y_incongruent halfVec halfVec hY (C.Y i) a ha (coulomb t)
        (hsq0 (halfVec - halfVec)), hS]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  have sXY : crossSum t d' C.basis C.X C.Y = C.n₁ * W := by
    unfold crossSum
    have : ∀ i, ∑ j, ∑' k, coulomb t (‖C.X i - C.Y j + latVec C.basis k‖ ^ 2 + d' ^ 2) = W := by
      intro i
      obtain ⟨a, ha⟩ := hmemX i
      have h := row_sum C φ x₀ C.Y C.Y_incongruent 0 halfVec hY (C.X i) a ha
        (fun s => coulomb t (s + d' ^ 2)) (hsq (halfVec - 0) (d' ^ 2) (sq_nonneg d'))
      rw [sub_zero] at h
      rw [h, hW]
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  -- the reference configuration
  have q1 : ∀ x : Fin 1 → Plane, selfSum t squareBilayer.basis x = S := by
    intro x
    rw [selfSum_eq, Fin.sum_univ_one, Fin.sum_univ_one, hS]
    refine tsum_congr (fun k => ?_)
    rw [sub_self, zero_add, latVec_eq_lvec, lvec_square]
  have q2 : crossSum t d' squareBilayer.basis squareBilayer.X squareBilayer.Y = W := by
    have e : crossSum t d' squareBilayer.basis squareBilayer.X squareBilayer.Y =
        ∑' k : Fin 2 → ℤ, coulomb t (‖intVec k - halfVec‖ ^ 2 + d' ^ 2) := by
      unfold crossSum
      have h1 : ∀ i, squareBilayer.X i = 0 := fun _ => rfl
      have h2 : ∀ j, squareBilayer.Y j = halfVec := fun _ => rfl
      have h3 : ∀ F : Fin 1 → Fin 1 → ℝ, ∑ i, ∑ j, F i j = F 0 0 := by
        intro F
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
      refine (h3 _).trans ?_
      refine tsum_congr (fun k => ?_)
      show coulomb t (‖(0 : Plane) - halfVec + latVec squareBilayer.basis k‖ ^ 2 + d' ^ 2) = _
      rw [zero_sub, latVec_eq_lvec, lvec_square, neg_add_eq_sub]
    rw [e, hW]
  have e1 : selfSum t squareBilayer.basis squareBilayer.X = S := q1 _
  have e2 : selfSum t squareBilayer.basis squareBilayer.Y = S := q1 _
  unfold Bilayer.regEnergy
  rw [sX, sY, sXY, e1, e2, q2, hA, cellArea_square, ← hn]
  ring

include A in
lemma ewald_staggered (C : Bilayer) (hd : d ≠ 0) (hn : C.n₁ = C.n₂) (hs : C.IsStaggeredSquare) :
    ewald C d = cellArea C.basis * eSq d := by
  have hA : cellArea C.basis = C.n₁ := by
    have := C.filling
    rw [← hn] at this
    linarith
  have h1 := hasEnergy_ewald C hd
  have h2 : HasEnergy C d ((C.n₁ : ℝ) * eSq d) := by
    refine ((A.hasEnergy_square hd).const_mul (C.n₁ : ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (regEnergy_staggered C hn hs ht).symm
  rw [hA]
  exact tendsto_nhds_unique h1 h2

/-! ### Theorems B and 1B -/

include A in
theorem theoremB (hd : d ≠ 0) : TheoremB d := by
  refine ⟨A.hasEnergy_square hd, fun C hn => ⟨ewald C d, hasEnergy_ewald C hd, ?_⟩⟩
  have hA : cellArea C.basis = C.n₁ := by
    have := C.filling
    rw [← hn] at this
    linarith
  have hdn : C.dn = 0 := by simp [Bilayer.dn, hn]
  obtain ⟨hge, heq⟩ := A.ewald_ge C hd
  rw [hdn] at hge heq
  rw [zero_pow two_ne_zero, zero_div, zero_mul, add_zero, hA] at hge heq
  refine ⟨hge, fun h => ?_, fun hs => ?_⟩
  · have hc := A.contacts_of_Qsum_eq_zero C (heq h)
    obtain ⟨-, hstag⟩ := staggered_of_contacts hc C.filling
    exact hstag
  · rw [← hA]; exact A.ewald_staggered C hd hn hs

include A in
theorem theoremBUnequal (hd : d ≠ 0) : TheoremBUnequal d A.mu0 := by
  refine ⟨A.mu0_pos, A.hasEnergy_square hd, fun C => ⟨ewald C d, hasEnergy_ewald C hd, ?_⟩⟩
  have hA := cellArea_pos C.basis
  have hfill := C.filling
  have key : cellArea C.basis * (eSq d + A.mu0 * (((C.n₁ : ℝ) - C.n₂) / ((C.n₁ : ℝ) + C.n₂)) ^ 2)
      = cellArea C.basis * eSq d + C.dn ^ 2 / cellArea C.basis * A.mu0 := by
    rw [hfill]
    unfold Bilayer.dn
    have := hA.ne'
    field_simp
  rw [key]
  obtain ⟨hge, heq⟩ := A.ewald_ge C hd
  refine ⟨hge, fun h => ?_, fun ⟨hn, hs⟩ => ?_⟩
  · have hc := A.contacts_of_Qsum_eq_zero C (heq h)
    obtain ⟨hnn, hstag⟩ := staggered_of_contacts hc C.filling
    exact ⟨hnn, hstag⟩
  · have hdn : C.dn = 0 := by simp [Bilayer.dn, hn]
    rw [hdn, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
    exact A.ewald_staggered C hd hn hs

end AuxB

end SQ
