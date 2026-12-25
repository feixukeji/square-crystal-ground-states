import SQ.A.Theorems
import SQ.B.Certificate

/-!
# The numerical certificate for two components, and `theoremA_of_certificate`

Three blocks with unknown node coefficients, all with damping `(θ, θ)`:

| block | function | residues |
|---|---|---|
| 0 | `p_e` | `{0, 2, 4}` mod 8 |
| 1 | `p_o` | `{1}` mod 4 |
| 2 | `p_h` | `half` (mod 18) |

`H₀ = p_e + K p_h - K(p_e + p_o)/2`, `H₁ = p_o - K p_h - K(p_e + p_o)/2`,
`H₂ = p_h + K(p_e - p_o)/2`, with targets `2(1±α)e^{-π(1-θ)s}` and `0`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQ

open Family

def resE : Finset ℕ := {0, 2, 4}

lemma resE_lt : ∀ r ∈ resE, r < 8 := by decide

noncomputable def famE : Family := Family.ofNat 8 (by norm_num) resE resE_lt

lemma famE_band : famE.band = 3 / 4 := by
  unfold famE
  rw [ofNat_band, show resE.card = 3 from rfl]; norm_num

noncomputable def famA : Fin 3 → Family := ![famE, famBm, Family.half]

/-- Damping and free data. -/
structure ParamsA where
  θ : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  /-- `θ < θ/(θ² + (7/9)²)`. -/
  gap_h : 0 < gap θ θ (7 / 9)
  free : ∀ a, (famA a).FreeData

noncomputable def ParamsA.blocks (p : ParamsA) : Blocks 3 where
  fam := famA
  θ _ := p.θ
  θ' _ := p.θ
  θ_pos _ := p.θ_pos
  θ'_pos _ := p.θ_pos
  gap_pos a := by
    fin_cases a
    · show 0 < gap p.θ p.θ famE.band
      rw [famE_band]
      exact p.gap_h.trans_le (gap_mono p.θ_pos (by norm_num) (by norm_num))
    · show 0 < gap p.θ p.θ famBm.band
      rw [famBm_band]
      exact p.gap_h.trans_le (gap_mono p.θ_pos (by norm_num) (by norm_num))
    · show 0 < gap p.θ p.θ Family.half.band
      rw [half_band]; exact p.gap_h
  coup := !![-(1 / 2), -(1 / 2), 1; -(1 / 2), -(1 / 2), -1; 1 / 2, -(1 / 2), 0]
  free := p.free

noncomputable def tA (p : ParamsA) (α : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun s => 2 * (1 + α) * Real.exp (-(π * (1 - p.θ)) * s),
    fun s => 2 * (1 - α) * Real.exp (-(π * (1 - p.θ)) * s),
    fun _ => 0]

lemma exists_targetA (p : ParamsA) (α : ℝ) : ∃ T : (p.blocks).Target, T.t = tA p α := by
  set c := π * (1 - p.θ) with hc
  have hc0 : 0 < c := mul_pos Real.pi_pos (by linarith [p.θ_lt])
  set t' : Fin 3 → ℝ → ℝ :=
    ![fun s => 2 * (1 + α) * (Real.exp (-c * s) * (-c)),
      fun s => 2 * (1 - α) * (Real.exp (-c * s) * (-c)),
      fun _ => 0] with ht'
  have hexp : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * s) * (-c)) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul (-c)).exp
  have bound : ∀ (a s : ℝ), |a * Real.exp (-c * s)| + |a * (Real.exp (-c * s) * (-c))| ≤
      |a| * (1 + c) * Real.exp (-c * s) := by
    intro a s
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc0, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  refine ⟨{ t := tA p α, t' := t', deriv := ?_, decay := ?_ }, rfl⟩
  · intro a n
    generalize nval n = s
    fin_cases a
    · exact (hexp s).const_mul _
    · exact (hexp s).const_mul _
    · exact hasDerivAt_const s (0 : ℝ)
  · intro a
    fin_cases a
    · exact ⟨|2 * (1 + α)| * (1 + c), c, hc0, fun n => bound _ _⟩
    · exact ⟨|2 * (1 - α)| * (1 + c), c, hc0, fun n => bound _ _⟩
    · refine ⟨0, 1, one_pos, fun n => ?_⟩
      show |(0 : ℝ)| + |(0 : ℝ)| ≤ _
      simp

noncomputable def targetA (p : ParamsA) (α : ℝ) : (p.blocks).Target := (exists_targetA p α).choose

lemma targetA_t (p : ParamsA) (α : ℝ) : (targetA p α).t = tA p α := (exists_targetA p α).choose_spec

/-- **The numerical certificate at coupling `α`.**

* `bijective`: the interpolation operator is invertible on `(ℓ¹)³`
  (see `Blocks.bijective_of_finite_block`);
* sign conditions for the solution `x` of `L x = rhs`: `F_e = t₀ - H₀ ≥ 0`,
  `F_o = t₁ - H₁ ≥ 0` with zeros only at nodes, and `F_h = H₂ ≥ 0`. -/
structure CertificateA (α : ℝ) extends ParamsA where
  bijective : Function.Bijective toParamsA.blocks.L
  Fe_nonneg : ∀ x, toParamsA.blocks.L x = (targetA toParamsA α).rhs → ∀ s, 0 < s →
    toParamsA.blocks.H x 0 s ≤ tA toParamsA α 0 s
  Fe_zero : ∀ x, toParamsA.blocks.L x = (targetA toParamsA α).rhs → ∀ s, 0 < s →
    toParamsA.blocks.H x 0 s = tA toParamsA α 0 s → ∃ n : famE.Node, s = nval n
  Fo_nonneg : ∀ x, toParamsA.blocks.L x = (targetA toParamsA α).rhs → ∀ s, 0 ≤ s →
    toParamsA.blocks.H x 1 s ≤ tA toParamsA α 1 s
  Fo_zero : ∀ x, toParamsA.blocks.L x = (targetA toParamsA α).rhs → ∀ s, 0 ≤ s →
    toParamsA.blocks.H x 1 s = tA toParamsA α 1 s → ∃ n : famBm.Node, s = nval n
  Fh_nonneg : ∀ x, toParamsA.blocks.L x = (targetA toParamsA α).rhs → ∀ s, 0 ≤ s →
    0 ≤ toParamsA.blocks.H x 2 s

/-! ### Coverage -/

lemma ofNat_nval_mod (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P)
    (n : (Family.ofNat P hP R h).Node) : ∃ m : ℕ, nval n = m ∧ m % P ∈ R := by
  set j : Fin R.card := n.1.1 with hj
  refine ⟨(R.orderEmbOfFin rfl j : ℕ) + n.1.2 * P, ?_, ?_⟩
  · show ((R.orderEmbOfFin rfl j : ℕ) : ℝ) + ((n.1.2 : ℤ) : ℝ) * (P : ℝ) = _
    push_cast; ring
  · have hm := R.orderEmbOfFin_mem rfl j
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h _ hm)]
    exact hm

lemma cover_E (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) (he : Even (a + b)) :
    ∃ n : famE.Node, nval n = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  obtain ⟨m, hm, e⟩ := sumsq_nat a b h
  have h8 := sumsq_mod8 a b
  have h2 : (a ^ 2 + b ^ 2) % 2 = 0 := by
    have : Even (a ^ 2 + b ^ 2) := by
      rw [Int.even_add] at he ⊢
      rwa [Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero]
    exact Int.even_iff.mp this
  rw [← e] at h8 h2
  have hmem : m % 8 ∈ resE := by
    unfold resE
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨n, hn⟩ := ofNat_node 8 (by norm_num) resE resE_lt m hm hmem
  refine ⟨n, hn.trans ?_⟩
  exact_mod_cast e

/-! ### From the certificate to the auxiliary functions -/

theorem auxA_of_certificate {α : ℝ} (c : CertificateA α) : Nonempty (AuxA α) := by
  set p := c.toParamsA with hp
  set S := p.blocks with hS
  set T := targetA p α with hT
  obtain ⟨x, hx⟩ := c.bijective.2 T.rhs
  have hnode : ∀ a (n : (S.fam a).Node), S.H x a (nval n) = tA p α a (nval n) := by
    intro a n
    rw [← targetA_t]
    exact (Blocks.interpolation T hx a n).1
  set P : ∀ a : Fin 3, RadialPair := fun a =>
    Family.blockPair (F := S.fam a) (S.θ a) (S.θ' a) (S.θ_pos a) (S.θ'_pos a) (S.gap_pos a)
      (S.free a) (x a) with hP
  set E : RadialPair := ((P 0).add (P 1)).smul (1 / 2) with hE
  set φ : RadialPair := E.add (E.swap.smul (-1)) with hφ
  set D : RadialPair := ((P 0).add ((P 1).smul (-1))).smul (1 / 2) with hD
  set M : RadialPair := D.swap.add (P 2) with hM
  set ex : ℝ → ℝ := fun s => Real.exp (-(π * p.θ) * s) with hex
  have hexpos : ∀ s, 0 < ex s := fun s => Real.exp_pos _
  have hsum : ∀ (a : Fin 3) (s : ℝ), S.H x a s = pv (S.free a) (x a) s
      + (S.coup a 0 * S.K 0 (x 0) s + S.coup a 1 * S.K 1 (x 1) s
        + S.coup a 2 * S.K 2 (x 2) s) := by
    intro a s
    unfold Blocks.H
    rw [Fin.sum_univ_three]
  have c00 : S.coup 0 0 = -(1 / 2) := rfl
  have c01 : S.coup 0 1 = -(1 / 2) := rfl
  have c02 : S.coup 0 2 = 1 := rfl
  have c10 : S.coup 1 0 = -(1 / 2) := rfl
  have c11 : S.coup 1 1 = -(1 / 2) := rfl
  have c12 : S.coup 1 2 = -1 := rfl
  have c20 : S.coup 2 0 = 1 / 2 := rfl
  have c21 : S.coup 2 1 = -(1 / 2) := rfl
  have c22 : S.coup 2 2 = 0 := rfl
  have e0 : ∀ s, φ.f s + M.g s = ex s * S.H x 0 s := by
    intro s
    have h : φ.f s + M.g s =
        (1 / 2 * (ex s * pv (S.free 0) (x 0) s + ex s * pv (S.free 1) (x 1) s)
          + -1 * (1 / 2 * (ex s * S.K 0 (x 0) s + ex s * S.K 1 (x 1) s)))
        + (1 / 2 * (ex s * pv (S.free 0) (x 0) s + -1 * (ex s * pv (S.free 1) (x 1) s))
          + ex s * S.K 2 (x 2) s) := rfl
    rw [h, hsum, c00, c01, c02]
    ring
  have e1 : ∀ s, φ.f s - M.g s = ex s * S.H x 1 s := by
    intro s
    have h : φ.f s - M.g s =
        (1 / 2 * (ex s * pv (S.free 0) (x 0) s + ex s * pv (S.free 1) (x 1) s)
          + -1 * (1 / 2 * (ex s * S.K 0 (x 0) s + ex s * S.K 1 (x 1) s)))
        - (1 / 2 * (ex s * pv (S.free 0) (x 0) s + -1 * (ex s * pv (S.free 1) (x 1) s))
          + ex s * S.K 2 (x 2) s) := rfl
    rw [h, hsum, c10, c11, c12]
    ring
  have e2 : ∀ s, M.f s = ex s * S.H x 2 s := by
    intro s
    have h : M.f s = 1 / 2 * (ex s * S.K 0 (x 0) s + -1 * (ex s * S.K 1 (x 1) s))
        + ex s * pv (S.free 2) (x 2) s := rfl
    rw [h, hsum, c20, c21, c22]
    ring
  have texp : ∀ (a s : ℝ), ex s * (a * Real.exp (-(π * (1 - p.θ)) * s)) =
      a * Real.exp (-(π * s)) := by
    intro a s
    simp only [hex]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have lm_eq : ∀ s, lmA α φ M s = ex s * (tA p α 0 s - S.H x 0 s) / 2 := by
    intro s
    have h : tA p α 0 s = 2 * (1 + α) * Real.exp (-(π * (1 - p.θ)) * s) := rfl
    unfold lmA
    rw [e0, h, mul_sub, texp]; ring
  have lp_eq : ∀ s, lpA α φ M s = ex s * (tA p α 1 s - S.H x 1 s) / 2 := by
    intro s
    have h : tA p α 1 s = 2 * (1 - α) * Real.exp (-(π * (1 - p.θ)) * s) := rfl
    unfold lpA
    rw [e1, h, mul_sub, texp]; ring
  have lm0 : ∀ s, lmA α φ M s = 0 → S.H x 0 s = tA p α 0 s := by
    intro s h
    rw [lm_eq, div_eq_zero_iff] at h
    have h1 := h.resolve_right two_ne_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (hexpos s).ne')).symm
  have lp0 : ∀ s, lpA α φ M s = 0 → S.H x 1 s = tA p α 1 s := by
    intro s h
    rw [lp_eq, div_eq_zero_iff] at h
    have h1 := h.resolve_right two_ne_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (hexpos s).ne')).symm
  have lpnn : ∀ s, 0 ≤ s → 0 ≤ lpA α φ M s := by
    intro s hs
    rw [lp_eq]
    exact div_nonneg (mul_nonneg (hexpos s).le (sub_nonneg.mpr (c.Fo_nonneg x hx s hs)))
      zero_le_two
  refine ⟨{
    φ := φ
    M := M
    anti := fun s => ?_
    lm_nonneg := fun s hs => ?_
    lp_nonneg := lpnn
    lp0_pos := ?_
    m_nonneg := fun s hs => ?_
    lm_zero := fun s hs h => ?_
    lp_zero := fun s hs h => ?_
    lm_contact := fun a b hab he => ?_
    lp_contact := fun a b ho => ?_
    m_contact := fun a b => ?_ }⟩
  · have h1 : φ.g s = E.g s + -1 * E.f s := rfl
    have h2 : φ.f s = E.f s + -1 * E.g s := rfl
    rw [h1, h2]; ring
  · rw [lm_eq]
    exact div_nonneg (mul_nonneg (hexpos s).le (sub_nonneg.mpr (c.Fe_nonneg x hx s hs)))
      zero_le_two
  · refine lt_of_le_of_ne (lpnn 0 le_rfl) (fun h => ?_)
    obtain ⟨n, hn⟩ := c.Fo_zero x hx 0 le_rfl (lp0 0 h.symm)
    exact (nval_pos n).ne hn
  · rw [e2]
    exact mul_nonneg (hexpos s).le (c.Fh_nonneg x hx s hs)
  · obtain ⟨n, hn⟩ := c.Fe_zero x hx s hs (lm0 s h)
    obtain ⟨m, hm, hmod⟩ := ofNat_nval_mod 8 (by norm_num) resE resE_lt n
    unfold resE at hmod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
    refine ⟨m / 2, ?_⟩
    have h2 : m = 2 * (m / 2) := by omega
    rw [hn]
    refine hm.trans ?_
    exact_mod_cast h2
  · obtain ⟨n, hn⟩ := c.Fo_zero x hx s hs (lp0 s h)
    obtain ⟨m, hm, hmod⟩ := ofNat_nval_mod 4 (by norm_num) {1} (by simp) n
    rw [Finset.mem_singleton] at hmod
    refine ⟨m / 2, ?_⟩
    have h2 : m = 2 * (m / 2) + 1 := by omega
    rw [hn]
    refine hm.trans ?_
    exact_mod_cast h2
  · obtain ⟨n, hn⟩ := cover_E a b hab he
    have h2 : S.H x 0 (nval n) = tA p α 0 (nval n) := hnode 0 n
    rw [← hn, lm_eq, h2, sub_self, mul_zero, zero_div]
  · obtain ⟨n, hn⟩ := cover_Bm a b ho
    have h2 : S.H x 1 (nval n) = tA p α 1 (nval n) := hnode 1 n
    rw [← hn, lp_eq, h2, sub_self, mul_zero, zero_div]
  · obtain ⟨n, hn⟩ := cover_half a b
    have h2 : S.H x 2 (nval n) = tA p α 2 (nval n) := hnode 2 n
    have h3 : tA p α 2 (nval n) = 0 := rfl
    rw [← hn, e2, h2, h3, mul_zero]

/-! ### Theorems A and 1A from two certificates -/

lemma exists_convex {α₀ α₁ α : ℝ} (h : α ∈ Icc α₀ α₁) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ α = (1 - θ) * α₀ + θ * α₁ := by
  have h1 : α ∈ segment ℝ α₀ α₁ := by
    rw [segment_eq_Icc (h.1.trans h.2)]; exact h
  rw [segment_eq_image] at h1
  obtain ⟨θ, hθ, e⟩ := h1
  exact ⟨θ, hθ.1, hθ.2, by rw [← e]; simp⟩

/-- **Theorem A, given the numerical certificates at the two ends of the interval.** -/
theorem theoremA_of_certificate {α₀ α₁ α : ℝ} (c₀ : CertificateA α₀) (c₁ : CertificateA α₁)
    (h : α ∈ Icc α₀ α₁) : TheoremA α := by
  obtain ⟨A0⟩ := auxA_of_certificate c₀
  obtain ⟨A1⟩ := auxA_of_certificate c₁
  obtain ⟨θ, h0, h1, e⟩ := exists_convex h
  exact theoremA_of_aux A0 A1 θ h0 h1 e

/-- **Theorem A for arbitrary masses, given the certificates at the two ends of the interval.** -/
theorem theoremAUnequal_of_certificate {α₀ α₁ α : ℝ} (c₀ : CertificateA α₀)
    (c₁ : CertificateA α₁) (h : α ∈ Icc α₀ α₁) : ∃ κ, TheoremAUnequal α κ := by
  obtain ⟨A0⟩ := auxA_of_certificate c₀
  obtain ⟨A1⟩ := auxA_of_certificate c₁
  obtain ⟨θ, h0, h1, e⟩ := exists_convex h
  exact ⟨_, theoremAUnequal_of_aux A0 A1 θ h0 h1 e⟩

end SQ
