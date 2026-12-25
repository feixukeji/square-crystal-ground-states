import SQ.Interp.System
import SQ.Vendor.Reduction

/-!
# Residue families used by the two theorems, and operations on radial pairs
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace SQ

/-! ### Operations on radial pairs -/

namespace RadialPair

lemma integrable_f (P : RadialPair) : Integrable (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ)) :=
  integrable_of_quadDecay P.continuous_plane_f (quadDecay_radial P.decay_f)

noncomputable def add (P Q : RadialPair) : RadialPair where
  f s := P.f s + Q.f s
  g s := P.g s + Q.g s
  cont_f := P.cont_f.add Q.cont_f
  cont_g := P.cont_g.add Q.cont_g
  decay_f := by
    obtain ⟨C, hC⟩ := P.decay_f
    obtain ⟨D, hD⟩ := Q.decay_f
    exact ⟨C + D, fun s hs => (abs_add_le _ _).trans (by
      rw [add_div]; exact add_le_add (hC s hs) (hD s hs))⟩
  decay_g := by
    obtain ⟨C, hC⟩ := P.decay_g
    obtain ⟨D, hD⟩ := Q.decay_g
    exact ⟨C + D, fun s hs => (abs_add_le _ _).trans (by
      rw [add_div]; exact add_le_add (hC s hs) (hD s hs))⟩
  fourier ξ := by
    have h : 𝓕 (fun x : Plane => ((P.f (‖x‖ ^ 2) + Q.f (‖x‖ ^ 2) : ℝ) : ℂ)) ξ =
        𝓕 (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ)) ξ
          + 𝓕 (fun x : Plane => (Q.f (‖x‖ ^ 2) : ℂ)) ξ := by
      rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
      have hb : ∀ g : Plane → ℂ, Integrable g → Integrable (fun v : Plane =>
          Complex.exp ((↑(-2 * π * inner ℝ v ξ) : ℂ) * Complex.I) • g v) := by
        intro g hg
        refine hg.bdd_mul (c := 1) ((by fun_prop : Continuous fun v : Plane =>
          Complex.exp ((↑(-2 * π * inner ℝ v ξ) : ℂ) * Complex.I)).aestronglyMeasurable)
          (Eventually.of_forall fun v => le_of_eq ?_)
        rw [Complex.norm_exp_ofReal_mul_I]
      rw [← integral_add (hb _ P.integrable_f) (hb _ Q.integrable_f)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [Complex.ofReal_add, smul_add]
    rw [h, P.fourier, Q.fourier, Complex.ofReal_add]

noncomputable def smul (c : ℝ) (P : RadialPair) : RadialPair where
  f s := c * P.f s
  g s := c * P.g s
  cont_f := continuous_const.mul P.cont_f
  cont_g := continuous_const.mul P.cont_g
  decay_f := by
    obtain ⟨C, hC⟩ := P.decay_f
    exact ⟨|c| * C, fun s hs => by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hC s hs) (abs_nonneg _)⟩
  decay_g := by
    obtain ⟨C, hC⟩ := P.decay_g
    exact ⟨|c| * C, fun s hs => by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hC s hs) (abs_nonneg _)⟩
  fourier ξ := by
    have h : 𝓕 (fun x : Plane => ((c * P.f (‖x‖ ^ 2) : ℝ) : ℂ)) ξ =
        (c : ℂ) * 𝓕 (fun x : Plane => (P.f (‖x‖ ^ 2) : ℂ)) ξ := by
      rw [Real.fourier_eq', Real.fourier_eq', ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [Complex.ofReal_mul, smul_eq_mul]
      ring
    rw [h, P.fourier, Complex.ofReal_mul]

end RadialPair

/-! ### Families -/

namespace Family

/-- Natural residues modulo `P`. -/
noncomputable def ofNat (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P) : Family where
  P := P
  hP := by exact_mod_cast hP
  k := R.card
  r j := ((R.orderEmbOfFin rfl j : ℕ) : ℝ)
  r_nonneg _ := Nat.cast_nonneg _
  r_lt j := by exact_mod_cast h _ (R.orderEmbOfFin_mem rfl j)
  r_inj i j hij := (R.orderEmbOfFin rfl).injective (Nat.cast_injective (R := ℝ) hij)

lemma ofNat_band (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P) :
    (ofNat P hP R h).band = 2 * (R.card : ℝ) / P := rfl

/-- Positive integers in the residue classes are nodes. -/
lemma ofNat_node (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P) (m : ℕ)
    (hm : 0 < m) (hmem : m % P ∈ R) : ∃ n : (ofNat P hP R h).Node, nval n = m := by
  obtain ⟨j, hj⟩ : ∃ j : Fin R.card, R.orderEmbOfFin rfl j = m % P := by
    have : m % P ∈ Set.range (R.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact this
  have hval : (ofNat P hP R h).r j + ((m / P : ℕ) : ℝ) * (ofNat P hP R h).P = m := by
    show ((R.orderEmbOfFin rfl j : ℕ) : ℝ) + ((m / P : ℕ) : ℝ) * (P : ℝ) = m
    rw [hj]
    have := Nat.mod_add_div m P
    have h2 : ((m % P : ℕ) : ℝ) + (P : ℝ) * ((m / P : ℕ) : ℝ) = m := by exact_mod_cast this
    linear_combination h2
  refine ⟨⟨(j, m / P), ?_⟩, ?_⟩
  · show 0 < (ofNat P hP R h).r j + ((m / P : ℕ) : ℝ) * (ofNat P hP R h).P
    rw [hval]; exact_mod_cast hm
  · show (ofNat P hP R h).r j + (((m / P : ℕ) : ℤ) : ℝ) * (ofNat P hP R h).P = m
    rw [Int.cast_natCast]; exact hval

/-- Nodes of a family of natural residues are positive integers. -/
lemma ofNat_nval (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P)
    (n : (ofNat P hP R h).Node) : ∃ m : ℕ, 0 < m ∧ nval n = m := by
  set j : Fin R.card := n.1.1 with hj
  have e : nval n = (((R.orderEmbOfFin rfl j : ℕ) + n.1.2 * P : ℕ) : ℝ) := by
    show ((R.orderEmbOfFin rfl j : ℕ) : ℝ) + ((n.1.2 : ℤ) : ℝ) * (P : ℝ) = _
    push_cast; ring
  refine ⟨_, ?_, e⟩
  have h1 := nval_pos n
  rw [e] at h1
  exact_mod_cast h1

/-- The residues `1/2, 5/2, …, 29/2` modulo `18` (half-integer norms). -/
noncomputable def half : Family where
  P := 18
  hP := by norm_num
  k := 7
  r j := (![1, 5, 9, 13, 17, 25, 29] j : ℕ) / 2
  r_nonneg _ := by positivity
  r_lt j := by fin_cases j <;> simp <;> norm_num
  r_inj i j h := by
    have h' : (![1, 5, 9, 13, 17, 25, 29] i : ℕ) = ![1, 5, 9, 13, 17, 25, 29] j := by
      have h2 : ((![1, 5, 9, 13, 17, 25, 29] i : ℕ) : ℝ) =
          ((![1, 5, 9, 13, 17, 25, 29] j : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    have inj : Function.Injective (![1, 5, 9, 13, 17, 25, 29] : Fin 7 → ℕ) := by decide
    exact inj h'

lemma half_band : half.band = 7 / 9 := by
  unfold band half; norm_num

/-- `1/2 + 2j` is a node when `j mod 9` is not `5` or `8`. -/
lemma half_node (j : ℕ) (h5 : j % 9 ≠ 5) (h8 : j % 9 ≠ 8) :
    ∃ n : half.Node, nval n = 1 / 2 + 2 * (j : ℝ) := by
  have key : ∀ t : ℕ, t < 9 → t ≠ 5 → t ≠ 8 →
      ∃ i : Fin 7, (![1, 5, 9, 13, 17, 25, 29] i : ℕ) = 4 * t + 1 := by
    decide
  obtain ⟨i, hi⟩ := key (j % 9) (Nat.mod_lt _ (by norm_num)) h5 h8
  have hval : half.r i + ((j / 9 : ℕ) : ℝ) * half.P = 1 / 2 + 2 * (j : ℝ) := by
    show ((![1, 5, 9, 13, 17, 25, 29] i : ℕ) : ℝ) / 2 + ((j / 9 : ℕ) : ℝ) * 18 = _
    rw [hi]
    have h := Nat.mod_add_div j 9
    have h2 : ((j % 9 : ℕ) : ℝ) + 9 * ((j / 9 : ℕ) : ℝ) = j := by exact_mod_cast h
    push_cast
    linear_combination 2 * h2
  refine ⟨⟨(i, j / 9), ?_⟩, ?_⟩
  · show 0 < half.r i + ((j / 9 : ℕ) : ℝ) * half.P
    rw [hval]; positivity
  · show half.r i + (((j / 9 : ℕ) : ℤ) : ℝ) * half.P = _
    rw [Int.cast_natCast]; exact hval

lemma half_nval (n : half.Node) : ∃ j : ℕ, nval n = 1 / 2 + 2 * (j : ℝ) := by
  have key : ∀ i : Fin 7, ∃ t : ℕ, (![1, 5, 9, 13, 17, 25, 29] i : ℕ) = 4 * t + 1 := by
    intro i
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  obtain ⟨t, ht⟩ := key n.1.1
  refine ⟨t + 9 * n.1.2, ?_⟩
  show ((![1, 5, 9, 13, 17, 25, 29] n.1.1 : ℕ) : ℝ) / 2 + ((n.1.2 : ℤ) : ℝ) * 18 = _
  rw [ht]
  push_cast
  ring

end Family

/-! ### Reduction of the invertibility statement to a finite block -/

/-- A sufficient condition for invertibility of the interpolation operator, in terms of a finite
block: the form in which the certificate field `bijective` is to be verified. -/
theorem Blocks.bijective_of_finite_block {m : ℕ} (S : Blocks m)
    (P : S.Unknown →L[ℝ] S.Unknown) (hP : ∀ x, P (P x) = P x)
    (hPc : ∀ x, ‖P x‖ ≤ ‖x‖) (hQc : ∀ x, ‖x - P x‖ ≤ ‖x‖)
    (V : S.Unknown →L[ℝ] S.Unknown)
    (hV1 : ∀ x, V x - P ((1 - S.L) (P (V x))) = x) (hV2 : ∀ x, V (x - P ((1 - S.L) (P x))) = x)
    {Λ δ κ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ‖V‖ ≤ Λ)
    (hδ : ∀ x, ‖(1 - S.L) x - P ((1 - S.L) x)‖ ≤ δ * ‖x‖)
    (hδ0 : 0 ≤ δ) (hκ : ‖1 - S.L‖ ≤ κ) (hsmall : (1 + Λ * (1 + κ)) * δ < 1) :
    Function.Bijective S.L := by
  have h := bijective_one_sub_of_finite_block (1 - S.L) P hP hPc hQc V hV1 hV2 hΛ0 hΛ hδ hδ0 hκ
    hsmall
  have e : (fun x => x - (1 - S.L) x) = S.L := by
    funext x
    change x - (x - S.L x) = S.L x
    abel
  rwa [e] at h

end SQ
