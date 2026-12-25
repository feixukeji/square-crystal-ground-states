import SQ.B.Main
import SQ.Interp.Families

/-!
# The numerical certificate for the bilayer, and `theoremB_of_certificate`

Four blocks with unknown node coefficients:

| block | function | residues | damping `(θ, θ')` |
|---|---|---|---|
| 0 | `p₁`  | 35 residues mod 72 | `(θx, θy)` |
| 1 | `p₂`  | `half` (mod 18)    | `(θx, θy)` |
| 2 | `p_p` | 21 residues mod 72 | `(θy, θx)` |
| 3 | `p_m` | `{1}` mod 4        | `(θy, θx)` |

`H₀ = p₁ + K(p_p + p_m)/2`, `H₁ = p₂ + K(p_p - p_m)/2`, `H₂ = p_p + K(p₁ + p₂)`,
`H₃ = p_m + K(p₁ - p₂)`, interpolating `t₀, t₁, t₂, t₃` to first order at the nodes.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace SQ

open Family

/-! ### The families -/

def resB1 : Finset ℕ := (Finset.range 72).filter
  (fun r => (r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 4 ∨ r % 8 = 5) ∧ r % 9 ≠ 3 ∧ r % 9 ≠ 6)

def resBp : Finset ℕ := (Finset.range 72).filter
  (fun r => (r % 8 = 0 ∨ r % 8 = 2 ∨ r % 8 = 4) ∧ r % 9 ≠ 3 ∧ r % 9 ≠ 6)

lemma resB1_card : resB1.card = 35 := by decide
lemma resBp_card : resBp.card = 21 := by decide

lemma resB1_lt : ∀ r ∈ resB1, r < 72 := fun r hr =>
  Finset.mem_range.mp (Finset.mem_filter.mp hr).1
lemma resBp_lt : ∀ r ∈ resBp, r < 72 := fun r hr =>
  Finset.mem_range.mp (Finset.mem_filter.mp hr).1

noncomputable def famB1 : Family := Family.ofNat 72 (by norm_num) resB1 resB1_lt
noncomputable def famBp : Family := Family.ofNat 72 (by norm_num) resBp resBp_lt
noncomputable def famBm : Family := Family.ofNat 4 (by norm_num) {1} (by simp)

lemma famB1_band : famB1.band = 35 / 36 := by
  unfold famB1; rw [ofNat_band, resB1_card]; norm_num
lemma famBp_band : famBp.band = 7 / 12 := by
  unfold famBp; rw [ofNat_band, resBp_card]; norm_num
lemma famBm_band : famBm.band = 1 / 2 := by
  unfold famBm; rw [ofNat_band, Finset.card_singleton]; norm_num

noncomputable def famB : Fin 4 → Family := ![famB1, Family.half, famBp, famBm]

/-! ### Parameters of a certificate -/

/-- Dampings and free data. -/
structure ParamsB where
  θx : ℝ
  θy : ℝ
  θx_pos : 0 < θx
  θx_lt : θx < 1
  θy_pos : 0 < θy
  θy_lt : θy < 1
  /-- `θy < θx/(θx² + (35/36)²)`. -/
  gap_x : 0 < gap θx θy (35 / 36)
  /-- `θx < θy/(θy² + (7/12)²)`. -/
  gap_y : 0 < gap θy θx (7 / 12)
  free : ∀ a, (famB a).FreeData

lemma gap_mono {θ θ' τ τ' : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ) (h : τ ≤ τ') :
    gap θ θ' τ' ≤ gap θ θ' τ := by
  unfold gap
  have h1 : τ ^ 2 ≤ τ' ^ 2 := pow_le_pow_left₀ hτ h 2
  have h2 : 0 < τ ^ 2 + θ ^ 2 := by positivity
  exact sub_le_sub_right (div_le_div_of_nonneg_left hθ.le h2 (by linarith)) _

noncomputable def ParamsB.blocks (p : ParamsB) : Blocks 4 where
  fam := famB
  θ := ![p.θx, p.θx, p.θy, p.θy]
  θ' := ![p.θy, p.θy, p.θx, p.θx]
  θ_pos a := by fin_cases a <;> simp [p.θx_pos, p.θy_pos]
  θ'_pos a := by fin_cases a <;> simp [p.θx_pos, p.θy_pos]
  gap_pos a := by
    fin_cases a
    · show 0 < gap p.θx p.θy famB1.band
      rw [famB1_band]; exact p.gap_x
    · show 0 < gap p.θx p.θy Family.half.band
      rw [half_band]
      exact p.gap_x.trans_le (gap_mono p.θx_pos (by norm_num) (by norm_num))
    · show 0 < gap p.θy p.θx famBp.band
      rw [famBp_band]; exact p.gap_y
    · show 0 < gap p.θy p.θx famBm.band
      rw [famBm_band]
      exact p.gap_y.trans_le (gap_mono p.θy_pos (by norm_num) (by norm_num))
  coup := !![0, 0, 1 / 2, 1 / 2; 0, 0, 1 / 2, -(1 / 2); 1, 1, 0, 0; 1, -1, 0, 0]
  free := p.free

/-! ### The targets -/

/-- `V̂_L - Ŵ_L`, continuous up to `y = 0`. -/
noncomputable def Zh (d y : ℝ) : ℝ :=
  ∫ τ in Ioc 0 π, wgt τ * (π / τ) * (1 - Real.exp (-τ * d ^ 2)) * Real.exp (-(π ^ 2 * y) / τ)

lemma Zh_zero (d : ℝ) : Zh d 0 = Zz d := by
  unfold Zh Zz
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
  simp

noncomputable def tB (p : ParamsB) (d : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun s => Real.exp (π * p.θx * s) * VS s,
    fun s => Real.exp (π * p.θx * s) * VS (s + d ^ 2),
    fun y => -(Real.exp (π * p.θy * y) * (Lh 0 0 y + Lh 0 (d ^ 2) y)),
    fun y => -(Real.exp (π * p.θy * y) * Zh d y)]

/-! #### Derivatives and decay of the targets -/

noncomputable def dVS (s : ℝ) : ℝ := ∫ τ in Ioi π, wgt τ * (-τ * Real.exp (-τ * s))

lemma wgt_le_one {τ : ℝ} (hτ : π ≤ τ) : wgt τ ≤ 1 := by
  unfold wgt
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]

lemma integrableOn_VSbound {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ => wgt τ * τ * Real.exp (-τ * c)) (Ioi π) := by
  have h : IntegrableOn (fun τ => 2 / c * Real.exp (-(c / 2) * τ)) (Ioi π) :=
    (exp_neg_integrableOn_Ioi π (by positivity : 0 < c / 2)).const_mul _
  refine h.mono' (((measurable_wgt.mul measurable_id).mul
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (-τ * c)).measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
  have hτ' : π < τ := hτ
  have hτ0 : 0 < τ := Real.pi_pos.trans hτ'
  have h1 : τ * Real.exp (-τ * c) ≤ 2 / c * Real.exp (-(c / 2) * τ) := by
    have h2 : τ * Real.exp (-(c / 2) * τ) ≤ 2 / c := by
      have h3 := Real.add_one_le_exp (c / 2 * τ)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
      nlinarith
    have e : Real.exp (-τ * c) = Real.exp (-(c / 2) * τ) * Real.exp (-(c / 2) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h0 := wgt_nonneg τ
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (wgt_le_one hτ'.le)).trans h1

lemma hasDerivAt_VS {s0 : ℝ} (hs : 0 < s0) : HasDerivAt VS (dVS s0) s0 := by
  have hm : ∀ s : ℝ, AEStronglyMeasurable (fun τ => wgt τ * Real.exp (-τ * s))
      (volume.restrict (Ioi π)) := fun s =>
    (measurable_wgt.mul (by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (-τ * s)).measurable).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi π))
    (F := fun s τ => wgt τ * Real.exp (-τ * s))
    (F' := fun s τ => wgt τ * (-τ * Real.exp (-τ * s))) (x₀ := s0) (s := Ioi (s0 / 2))
    (bound := fun τ => wgt τ * τ * Real.exp (-τ * (s0 / 2)))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall hm) (integrableOn_VS hs)
    ((measurable_wgt.mul (by fun_prop : Continuous fun τ : ℝ =>
      -τ * Real.exp (-τ * s0)).measurable).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ s hs' => by
      have hτ0 : 0 < τ := Real.pi_pos.trans hτ
      have h0 := wgt_nonneg τ
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg h0, Real.norm_of_nonneg hτ0.le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : s0 / 2 < s := hs'
      nlinarith))
    (integrableOn_VSbound (by linarith))
    (Eventually.of_forall fun τ s _ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-τ * s)) (Real.exp (-τ * s) * (-τ)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-τ)).exp
      refine (h1.const_mul (wgt τ)).congr_deriv ?_
      ring)
  exact h.2

lemma abs_VS_dVS_le : ∃ C, 0 ≤ C ∧ ∀ s, 1 / 2 ≤ s → |VS s| + |dVS s| ≤ C * Real.exp (-π * s) := by
  set I := ∫ τ in Ioi π, wgt τ * τ * Real.exp (-τ * (1 / 2)) with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun τ hτ =>
    mul_nonneg (mul_nonneg (wgt_nonneg _) (Real.pi_pos.trans hτ).le) (Real.exp_pos _).le
  refine ⟨1 + Real.exp (π / 2) * I, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have h1 : |VS s| ≤ Real.exp (-π * s) := by
    rw [abs_of_nonneg (VS_nonneg _)]
    refine (VS_le hs0).trans (div_le_self (Real.exp_pos _).le ?_)
    nlinarith [Real.two_le_pi]
  have h2 : |dVS s| ≤ Real.exp (-π * s) * (Real.exp (π / 2) * I) := by
    rw [hI, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((integrableOn_VSbound (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hτ' : π < τ := hτ
    have hτ0 : 0 < τ := Real.pi_pos.trans hτ'
    have h0 := wgt_nonneg τ
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg h0, Real.norm_of_nonneg hτ0.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : Real.exp (-τ * s) ≤
        Real.exp (-π * s) * (Real.exp (π / 2) * Real.exp (-τ * (1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (by linarith : 0 ≤ τ - π) (by linarith : 0 ≤ s - 1 / 2)]
    calc wgt τ * (τ * Real.exp (-τ * s))
        ≤ wgt τ * (τ * (Real.exp (-π * s) * (Real.exp (π / 2) * Real.exp (-τ * (1 / 2))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hτ0.le) h0
      _ = Real.exp (-π * s) * (Real.exp (π / 2) * (wgt τ * τ * Real.exp (-τ * (1 / 2)))) := by
          ring
  calc |VS s| + |dVS s| ≤ Real.exp (-π * s) + Real.exp (-π * s) * (Real.exp (π / 2) * I) :=
        add_le_add h1 h2
    _ = (1 + Real.exp (π / 2) * I) * Real.exp (-π * s) := by ring

/-- `∫ g(τ) e^{-π² y/τ}` over `(0, π]` with `0 ≤ g ≤ wgt/τᵏ`, `k ≤ 2`. -/
lemma dual_bound {τ y : ℝ} (hτ : τ ∈ Ioc 0 π) (hy : 1 / 2 ≤ y) :
    Real.exp (-(π ^ 2 * y) / τ) ≤ Real.exp (-π * y) * Real.exp (π / 2) *
      Real.exp (-(π ^ 2 / 2) / τ) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hτ0 := hτ.1
  have h1 : 1 ≤ π / τ := by rw [le_div_iff₀ hτ0, one_mul]; exact hτ.2
  have e1 : -(π ^ 2 * y) / τ = -π * y * (π / τ) := by ring
  have e2 : -(π ^ 2 / 2) / τ = -(π / 2) * (π / τ) := by ring
  rw [e1, e2]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith : (0 : ℝ) ≤ y - 1 / 2))
    (by linarith : (0 : ℝ) ≤ π / τ - 1)]

lemma exp_neg_div_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    Real.exp (-c / τ) ≤ 2 / c ^ 2 * τ ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := c / τ) (by positivity)
  have h2 : (c / τ) ^ 2 / 2 ≤ Real.exp (c / τ) := by
    have : 0 ≤ c / τ := by positivity
    linarith
  rw [neg_div, Real.exp_neg]
  refine (inv_anti₀ (by positivity) h2).trans (le_of_eq ?_)
  field_simp

/-- The integrand of `V̂`, `Ŵ`, `Ẑ`: `wgt τ (π/τ) φ(τ) e^{-π²y/τ}` with `0 ≤ φ ≤ 1`. -/
noncomputable def Gd (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ τ in Ioc 0 π, wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ)
noncomputable def dGd (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ τ in Ioc 0 π, wgt τ * (π / τ) * φ τ * (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y) / τ))

structure Weight (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  nonneg : ∀ τ, 0 < τ → 0 ≤ φ τ
  le_one : ∀ τ, 0 < τ → φ τ ≤ 1

lemma measurable_Gd {φ : ℝ → ℝ} (h : Weight φ) (y : ℝ) : Measurable (fun τ =>
    wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ)) :=
  ((measurable_wgt.mul (measurable_const.div measurable_id)).mul h.cont.measurable).mul
    (Real.measurable_exp.comp (measurable_const.div measurable_id))

lemma Gd_bounds {φ : ℝ → ℝ} (h : Weight φ) {c τ : ℝ} (hc : 0 < c) (hτ : τ ∈ Ioc 0 π) :
    wgt τ * (π / τ) * φ τ * Real.exp (-c / τ) ≤ wgt τ * (π * (2 / c ^ 2) * π) ∧
    wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-c / τ)) ≤ wgt τ * (π * (2 / c ^ 2) * π ^ 2) := by
  have hτ0 := hτ.1
  have h0 := wgt_nonneg τ
  have hπ := Real.pi_pos
  have he := exp_neg_div_le hc hτ0
  have hφ0 := h.nonneg τ hτ0
  have hφ1 := h.le_one τ hτ0
  constructor
  · calc wgt τ * (π / τ) * φ τ * Real.exp (-c / τ)
        ≤ wgt τ * (π / τ) * 1 * (2 / c ^ 2 * τ ^ 2) := by gcongr
      _ = wgt τ * (π * (2 / c ^ 2) * τ) := by field_simp
      _ ≤ wgt τ * (π * (2 / c ^ 2) * π) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) h0
  · calc wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-c / τ))
        ≤ wgt τ * (π / τ) * 1 * (π ^ 2 / τ * (2 / c ^ 2 * τ ^ 2)) := by gcongr
      _ = wgt τ * (π * (2 / c ^ 2) * π ^ 2) := by field_simp

lemma integrable_Gd {φ : ℝ → ℝ} (h : Weight φ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun τ => wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ)) (Ioc 0 π) := by
  have hc : 0 < π ^ 2 * y := by positivity
  refine (integrableOn_wgt.mul_const (π * (2 / (π ^ 2 * y) ^ 2) * π)).mono'
    (measurable_Gd h y).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
  have h0 := wgt_nonneg τ
  have hφ0 := h.nonneg τ hτ.1
  have hτ0 := hτ.1
  have hπ := Real.pi_pos
  rw [Real.norm_of_nonneg (by positivity)]
  exact (Gd_bounds h hc hτ).1

lemma hasDerivAt_Gd {φ : ℝ → ℝ} (h : Weight φ) {y0 : ℝ} (hy : 0 < y0) :
    HasDerivAt (Gd φ) (dGd φ y0) y0 := by
  have hc : 0 < π ^ 2 * (y0 / 2) := by positivity
  have hm : Measurable (fun τ => wgt τ * (π / τ) * φ τ *
      (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y0) / τ))) :=
    ((measurable_wgt.mul (measurable_const.div measurable_id)).mul h.cont.measurable).mul
      ((measurable_const.div measurable_id).mul
        (Real.measurable_exp.comp (measurable_const.div measurable_id)))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 π))
    (F := fun y τ => wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ))
    (F' := fun y τ => wgt τ * (π / τ) * φ τ * (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y) / τ)))
    (x₀ := y0) (s := Ioi (y0 / 2))
    (bound := fun τ => wgt τ * (π * (2 / (π ^ 2 * (y0 / 2)) ^ 2) * π ^ 2))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => (measurable_Gd h y).aestronglyMeasurable)
    (integrable_Gd h hy) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ y hy' => by
      have hτ0 := hτ.1
      have h0 := wgt_nonneg τ
      have hφ0 := h.nonneg τ hτ0
      have hπ := Real.pi_pos
      have e : ‖wgt τ * (π / τ) * φ τ * (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y) / τ))‖ =
          wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-(π ^ 2 * y) / τ)) := by
        rw [neg_div, neg_mul, mul_neg, norm_neg, Real.norm_of_nonneg (by positivity)]
      rw [e]
      have h1 : Real.exp (-(π ^ 2 * y) / τ) ≤ Real.exp (-(π ^ 2 * (y0 / 2)) / τ) := by
        rw [Real.exp_le_exp]
        have : y0 / 2 < y := hy'
        exact div_le_div_of_nonneg_right (neg_le_neg
          (mul_le_mul_of_nonneg_left this.le (sq_nonneg _))) hτ0.le
      refine le_trans ?_ (Gd_bounds h hc hτ).2
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
      positivity))
    (integrableOn_wgt.mul_const _)
    (Eventually.of_forall fun τ y _ => by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(π ^ 2 * y) / τ))
          (Real.exp (-(π ^ 2 * y) / τ) * (-(π ^ 2) / τ)) y := by
        have h2 : HasDerivAt (fun y : ℝ => -(π ^ 2 * y) / τ) (-(π ^ 2) / τ) y := by
          simpa using (((hasDerivAt_id y).const_mul (π ^ 2)).neg.div_const τ)
        exact h2.exp
      refine (h1.const_mul (wgt τ * (π / τ) * φ τ)).congr_deriv ?_
      ring)
  exact hd.2

lemma abs_Gd_dGd_le {φ : ℝ → ℝ} (h : Weight φ) : ∃ C, 0 ≤ C ∧ ∀ y, 1 / 2 ≤ y →
    |Gd φ y| + |dGd φ y| ≤ C * Real.exp (-π * y) := by
  set I := ∫ τ in Ioc 0 π, wgt τ with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun _ _ => wgt_nonneg _
  have hc : (0 : ℝ) < π ^ 2 / 2 := by positivity
  set K := π * (2 / (π ^ 2 / 2) ^ 2) * π + π * (2 / (π ^ 2 / 2) ^ 2) * π ^ 2 with hK
  have hK0 : 0 ≤ K := by have := Real.pi_pos; positivity
  refine ⟨Real.exp (π / 2) * (I * K), by positivity, fun y hy => ?_⟩
  have hb : ∀ (g : ℝ → ℝ) (k : ℝ), (∀ τ ∈ Ioc 0 π, ‖g τ‖ ≤
        Real.exp (-π * y) * Real.exp (π / 2) * (wgt τ * k)) →
      |∫ τ in Ioc 0 π, g τ| ≤ Real.exp (-π * y) * Real.exp (π / 2) * (I * k) := by
    intro g k hg
    rw [hI, ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul,
      ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((integrableOn_wgt.mul_const _).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hg))
  have h1 := hb (fun τ => wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ))
    (π * (2 / (π ^ 2 / 2) ^ 2) * π) (fun τ hτ => by
    have hτ0 := hτ.1
    have h0 := wgt_nonneg τ
    have hφ0 := h.nonneg τ hτ0
    have hπ := Real.pi_pos
    rw [Real.norm_of_nonneg (by positivity)]
    calc wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 * y) / τ)
        ≤ wgt τ * (π / τ) * φ τ * (Real.exp (-π * y) * Real.exp (π / 2) *
            Real.exp (-(π ^ 2 / 2) / τ)) :=
          mul_le_mul_of_nonneg_left (dual_bound hτ hy) (by positivity)
      _ = Real.exp (-π * y) * Real.exp (π / 2) *
            (wgt τ * (π / τ) * φ τ * Real.exp (-(π ^ 2 / 2) / τ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Gd_bounds h hc hτ).1 (by positivity))
  have h2 := hb (fun τ => wgt τ * (π / τ) * φ τ * (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y) / τ)))
    (π * (2 / (π ^ 2 / 2) ^ 2) * π ^ 2) (fun τ hτ => by
    have hτ0 := hτ.1
    have h0 := wgt_nonneg τ
    have hφ0 := h.nonneg τ hτ0
    have hπ := Real.pi_pos
    have e : ‖wgt τ * (π / τ) * φ τ * (-(π ^ 2) / τ * Real.exp (-(π ^ 2 * y) / τ))‖ =
        wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-(π ^ 2 * y) / τ)) := by
      rw [neg_div, neg_mul, mul_neg, norm_neg, Real.norm_of_nonneg (by positivity)]
    rw [e]
    calc wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-(π ^ 2 * y) / τ))
        ≤ wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * (Real.exp (-π * y) * Real.exp (π / 2) *
            Real.exp (-(π ^ 2 / 2) / τ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dual_bound hτ hy) (by positivity)) (by positivity)
      _ = Real.exp (-π * y) * Real.exp (π / 2) *
            (wgt τ * (π / τ) * φ τ * (π ^ 2 / τ * Real.exp (-(π ^ 2 / 2) / τ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Gd_bounds h hc hτ).2 (by positivity))
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [hK]; ring

lemma weight_one : Weight (fun _ => 1) :=
  ⟨continuous_const, fun _ _ => zero_le_one, fun _ _ => le_rfl⟩

lemma weight_exp (d : ℝ) : Weight (fun τ => Real.exp (-τ * d ^ 2)) :=
  ⟨by fun_prop, fun _ _ => (Real.exp_pos _).le, fun τ hτ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg d))⟩

lemma weight_one_sub_exp (d : ℝ) : Weight (fun τ => 1 - Real.exp (-τ * d ^ 2)) := by
  refine ⟨by fun_prop, fun τ hτ => ?_, fun τ _ => ?_⟩
  · have := (weight_exp d).le_one τ hτ
    linarith
  · have := Real.exp_pos (-τ * d ^ 2)
    linarith

lemma Lh_zero_eq_Gd (c y : ℝ) : Lh 0 c y = Gd (fun τ => Real.exp (-τ * c)) y := by
  unfold Lh Gd
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
  simp only [add_zero]
  ring

lemma Zh_eq_Gd (d : ℝ) : Zh d = Gd (fun τ => 1 - Real.exp (-τ * d ^ 2)) := rfl

lemma Zh_eq_sub (d : ℝ) {y : ℝ} (hy : 0 < y) : Zh d y = Lh 0 0 y - Lh 0 (d ^ 2) y := by
  rw [Zh_eq_Gd, Lh_zero_eq_Gd, Lh_zero_eq_Gd]
  unfold Gd
  have h1 : Weight (fun τ => Real.exp (-τ * 0)) := by simpa using weight_one
  rw [← integral_sub (integrable_Gd h1 hy) (integrable_Gd (weight_exp d) hy)]
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Growth of `e^{πθs} F(s)` when `F`, `F'` decay like `e^{-πs}`. -/
lemma damped_target {θ : ℝ} (hθ : 0 ≤ θ) (F F' : ℝ → ℝ) (C : ℝ)
    (h : ∀ s, 1 / 2 ≤ s → |F s| + |F' s| ≤ C * Real.exp (-π * s)) (s : ℝ) (hs : 1 / 2 ≤ s) :
    |Real.exp (π * θ * s) * F s| +
      |Real.exp (π * θ * s) * (π * θ) * F s + Real.exp (π * θ * s) * F' s| ≤
      (1 + π * θ) * C * Real.exp (-(π * (1 - θ)) * s) := by
  have hπθ : 0 ≤ π * θ := mul_nonneg Real.pi_pos.le hθ
  have he := Real.exp_pos (π * θ * s)
  have h1 : |Real.exp (π * θ * s) * F s| = Real.exp (π * θ * s) * |F s| := by
    rw [abs_mul, abs_of_pos he]
  have h2 : |Real.exp (π * θ * s) * (π * θ) * F s + Real.exp (π * θ * s) * F' s| ≤
      Real.exp (π * θ * s) * (π * θ * |F s| + |F' s|) := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg Real.pi_pos.le,
      abs_of_nonneg hθ]
    ring
  have e : Real.exp (-(π * (1 - θ)) * s) = Real.exp (π * θ * s) * Real.exp (-π * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, e]
  have h3 := h s hs
  have h4 : |F s| + (π * θ * |F s| + |F' s|) ≤ (1 + π * θ) * (|F s| + |F' s|) := by
    nlinarith [mul_nonneg hπθ (abs_nonneg (F' s))]
  calc Real.exp (π * θ * s) * |F s| +
        |Real.exp (π * θ * s) * (π * θ) * F s + Real.exp (π * θ * s) * F' s|
      ≤ Real.exp (π * θ * s) * (|F s| + (π * θ * |F s| + |F' s|)) := by
        rw [mul_add]; exact add_le_add le_rfl h2
    _ ≤ Real.exp (π * θ * s) * ((1 + π * θ) * (C * Real.exp (-π * s))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 (by linarith))) he.le
    _ = (1 + π * θ) * C * (Real.exp (π * θ * s) * Real.exp (-π * s)) := by ring

lemma nval_famB_ge (a : Fin 4) (n : (famB a).Node) : 1 / 2 ≤ nval n := by
  have nat : ∀ (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (h : ∀ r ∈ R, r < P)
      (n : (Family.ofNat P hP R h).Node), 1 / 2 ≤ nval n := by
    intro P hP R h n
    obtain ⟨m, hm, e⟩ := ofNat_nval P hP R h n
    rw [e]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  revert n
  fin_cases a
  · exact nat 72 (by norm_num) resB1 resB1_lt
  · intro n
    obtain ⟨j, e⟩ := half_nval n
    have h : 1 / 2 ≤ nval (F := Family.half) n := by
      rw [e]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    exact h
  · exact nat 72 (by norm_num) resBp resBp_lt
  · exact nat 4 (by norm_num) {1} (by simp)

lemma exists_target (p : ParamsB) (d : ℝ) :
    ∃ T : (p.blocks).Target, T.t = tB p d := by
  obtain ⟨C0, hC0, h0⟩ := abs_VS_dVS_le
  obtain ⟨C2a, hC2a, h2a⟩ := abs_Gd_dGd_le weight_one
  obtain ⟨C2b, hC2b, h2b⟩ := abs_Gd_dGd_le (weight_exp d)
  obtain ⟨C3, hC3, h3⟩ := abs_Gd_dGd_le (weight_one_sub_exp d)
  have eL0 : Lh 0 0 = Gd (fun _ => 1) := by
    funext y
    rw [Lh_zero_eq_Gd]
    congr 1
    funext τ
    simp
  have eLd : Lh 0 (d ^ 2) = Gd (fun τ => Real.exp (-τ * d ^ 2)) := funext (Lh_zero_eq_Gd _)
  set t' : Fin 4 → ℝ → ℝ :=
    ![fun s => Real.exp (π * p.θx * s) * (π * p.θx) * VS s + Real.exp (π * p.θx * s) * dVS s,
      fun s => Real.exp (π * p.θx * s) * (π * p.θx) * VS (s + d ^ 2)
        + Real.exp (π * p.θx * s) * dVS (s + d ^ 2),
      fun y => -(Real.exp (π * p.θy * y) * (π * p.θy) * (Lh 0 0 y + Lh 0 (d ^ 2) y)
        + Real.exp (π * p.θy * y) *
          (dGd (fun _ => 1) y + dGd (fun τ => Real.exp (-τ * d ^ 2)) y)),
      fun y => -(Real.exp (π * p.θy * y) * (π * p.θy) * Zh d y
        + Real.exp (π * p.θy * y) * dGd (fun τ => 1 - Real.exp (-τ * d ^ 2)) y)] with ht'
  have hexp : ∀ (θ s : ℝ), HasDerivAt (fun s => Real.exp (π * θ * s))
      (Real.exp (π * θ * s) * (π * θ)) s := by
    intro θ s
    simpa using ((hasDerivAt_id s).const_mul (π * θ)).exp
  refine ⟨{ t := tB p d, t' := t', deriv := ?_, decay := ?_ }, rfl⟩
  · intro a n
    have hn : 0 < nval n := nval_pos n
    revert hn
    generalize nval n = s
    intro hs
    fin_cases a
    · exact (hexp p.θx s).mul (hasDerivAt_VS hs)
    · have hs' : 0 < s + d ^ 2 := by positivity
      exact (hexp p.θx s).mul ((hasDerivAt_VS hs').comp_add_const s (d ^ 2))
    · have h : HasDerivAt (fun y => Lh 0 0 y + Lh 0 (d ^ 2) y)
          (dGd (fun _ => 1) s + dGd (fun τ => Real.exp (-τ * d ^ 2)) s) s := by
        rw [eL0, eLd]
        exact (hasDerivAt_Gd weight_one hs).add (hasDerivAt_Gd (weight_exp d) hs)
      exact ((hexp p.θy s).mul h).neg
    · have h : HasDerivAt (Zh d) (dGd (fun τ => 1 - Real.exp (-τ * d ^ 2)) s) s :=
        hasDerivAt_Gd (weight_one_sub_exp d) hs
      exact ((hexp p.θy s).mul h).neg
  · intro a
    have hx : 0 < π * (1 - p.θx) := mul_pos Real.pi_pos (by linarith [p.θx_lt])
    have hy : 0 < π * (1 - p.θy) := mul_pos Real.pi_pos (by linarith [p.θy_lt])
    fin_cases a
    · refine ⟨(1 + π * p.θx) * C0, _, hx, fun n => ?_⟩
      exact damped_target p.θx_pos.le VS dVS C0 h0 _ (nval_famB_ge 0 n)
    · refine ⟨(1 + π * p.θx) * C0, _, hx, fun n => ?_⟩
      refine damped_target p.θx_pos.le (fun s => VS (s + d ^ 2)) (fun s => dVS (s + d ^ 2)) C0
        (fun s hs => ?_) _ (nval_famB_ge 1 n)
      refine (h0 _ (le_add_of_le_of_nonneg hs (sq_nonneg d))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)
      nlinarith [Real.pi_pos, sq_nonneg d]
    · refine ⟨(1 + π * p.θy) * (C2a + C2b), _, hy, fun n => ?_⟩
      have h := damped_target p.θy_pos.le (fun y => Lh 0 0 y + Lh 0 (d ^ 2) y)
        (fun y => dGd (fun _ => 1) y + dGd (fun τ => Real.exp (-τ * d ^ 2)) y) (C2a + C2b)
        (fun y hy' => by
          have a1 := h2a y hy'
          have a2 := h2b y hy'
          rw [eL0, eLd, add_mul]
          have t1 := abs_add_le (Gd (fun _ => 1) y) (Gd (fun τ => Real.exp (-τ * d ^ 2)) y)
          have t2 := abs_add_le (dGd (fun _ => 1) y) (dGd (fun τ => Real.exp (-τ * d ^ 2)) y)
          linarith) _ (nval_famB_ge 2 n)
      have e1 : ∀ y, tB p d 2 y =
          -(Real.exp (π * p.θy * y) * (Lh 0 0 y + Lh 0 (d ^ 2) y)) := fun y => rfl
      have e2 : ∀ y, t' 2 y = -(Real.exp (π * p.θy * y) * (π * p.θy) * (Lh 0 0 y + Lh 0 (d ^ 2) y)
          + Real.exp (π * p.θy * y) *
            (dGd (fun _ => 1) y + dGd (fun τ => Real.exp (-τ * d ^ 2)) y)) := fun y => rfl
      show |tB p d 2 (nval n)| + |t' 2 (nval n)| ≤ _
      rw [e1, e2, abs_neg, abs_neg]
      exact h
    · refine ⟨(1 + π * p.θy) * C3, _, hy, fun n => ?_⟩
      have h := damped_target p.θy_pos.le (Zh d)
        (dGd (fun τ => 1 - Real.exp (-τ * d ^ 2))) C3 (fun y hy' => h3 y hy') _ (nval_famB_ge 3 n)
      have e1 : ∀ y, tB p d 3 y = -(Real.exp (π * p.θy * y) * Zh d y) := fun y => rfl
      have e2 : ∀ y, t' 3 y = -(Real.exp (π * p.θy * y) * (π * p.θy) * Zh d y
          + Real.exp (π * p.θy * y) * dGd (fun τ => 1 - Real.exp (-τ * d ^ 2)) y) := fun y => rfl
      show |tB p d 3 (nval n)| + |t' 3 (nval n)| ≤ _
      rw [e1, e2, abs_neg, abs_neg]
      exact h

/-- The targets with their derivatives and decay. -/
noncomputable def targetB (p : ParamsB) (d : ℝ) : (p.blocks).Target := (exists_target p d).choose

lemma targetB_t (p : ParamsB) (d : ℝ) : (targetB p d).t = tB p d := (exists_target p d).choose_spec

/-! ### The certificate -/

/-- **The numerical certificate for layer distance `d`.**

* `d_ne`: the layer distance is nonzero;
* `bijective`: the interpolation operator is invertible on `(ℓ¹)⁴`
  (see `Blocks.bijective_of_finite_block`);
* the remaining fields are the sign conditions for the solution `x` of `L x = rhs`:
  `F₁ = t₀ - H₀ ≥ 0`, `F₂ = t₁ - H₁ ≥ 0` with zeros only at nodes,
  `F_p = H₂ - t₂ ≥ 0`, `F_m = H₃ - t₃ ≥ 0` and `F_m(0) > 0`. -/
structure CertificateB (d : ℝ) extends ParamsB where
  d_ne : d ≠ 0
  bijective : Function.Bijective toParamsB.blocks.L
  F1_nonneg : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ s, 0 < s →
    toParamsB.blocks.H x 0 s ≤ tB toParamsB d 0 s
  F1_zero : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ s, 0 < s →
    toParamsB.blocks.H x 0 s = tB toParamsB d 0 s → ∃ n : famB1.Node, s = nval n
  F2_nonneg : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ s, 0 ≤ s →
    toParamsB.blocks.H x 1 s ≤ tB toParamsB d 1 s
  F2_zero : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ s, 0 ≤ s →
    toParamsB.blocks.H x 1 s = tB toParamsB d 1 s → ∃ n : Family.half.Node, s = nval n
  Fp_nonneg : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ y, 0 < y →
    tB toParamsB d 2 y ≤ toParamsB.blocks.H x 2 y
  Fm_nonneg : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs → ∀ y, 0 < y →
    tB toParamsB d 3 y ≤ toParamsB.blocks.H x 3 y
  Fm_zero_pos : ∀ x, toParamsB.blocks.L x = (targetB toParamsB d).rhs →
    tB toParamsB d 3 0 < toParamsB.blocks.H x 3 0

/-! ### Coverage of the lattice norms by the nodes -/

lemma sumsq_mod8 (a b : ℤ) : (a ^ 2 + b ^ 2) % 8 = 0 ∨ (a ^ 2 + b ^ 2) % 8 = 1 ∨
    (a ^ 2 + b ^ 2) % 8 = 2 ∨ (a ^ 2 + b ^ 2) % 8 = 4 ∨ (a ^ 2 + b ^ 2) % 8 = 5 := by
  have key : ∀ x y : ZMod 8, x ^ 2 + y ^ 2 = 0 ∨ x ^ 2 + y ^ 2 = 1 ∨ x ^ 2 + y ^ 2 = 2 ∨
      x ^ 2 + y ^ 2 = 4 ∨ x ^ 2 + y ^ 2 = 5 := by decide
  have h : ∀ r : ℤ, ((a ^ 2 + b ^ 2 : ℤ) : ZMod 8) = (r : ZMod 8) → (a ^ 2 + b ^ 2) % 8 = r % 8 :=
    fun r hr => (ZMod.intCast_eq_intCast_iff' _ _ 8).mp hr
  have k := key (a : ZMod 8) (b : ZMod 8)
  rcases k with k | k | k | k | k
  · exact Or.inl (by rw [h 0 (by push_cast; exact k)]; rfl)
  · exact Or.inr (Or.inl (by rw [h 1 (by push_cast; exact k)]; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [h 2 (by push_cast; exact k)]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h 4 (by push_cast; exact k)]; rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h 5 (by push_cast; exact k)]; rfl))))

lemma sumsq_mod9 (a b : ℤ) : (a ^ 2 + b ^ 2) % 9 ≠ 3 ∧ (a ^ 2 + b ^ 2) % 9 ≠ 6 := by
  have key : ∀ x y : ZMod 9, x ^ 2 + y ^ 2 ≠ 3 ∧ x ^ 2 + y ^ 2 ≠ 6 := by decide
  have k := key (a : ZMod 9) (b : ZMod 9)
  have h : ∀ r : ℤ, (a ^ 2 + b ^ 2) % 9 = r % 9 → (a : ZMod 9) ^ 2 + (b : ZMod 9) ^ 2 = r := by
    intro r hr
    have := (ZMod.intCast_eq_intCast_iff' (a ^ 2 + b ^ 2) r 9).mpr hr
    push_cast at this
    exact this
  exact ⟨fun h3 => k.1 (by simpa using h 3 h3), fun h6 => k.2 (by simpa using h 6 h6)⟩

/-- A nonzero sum of two squares, as a natural number. -/
lemma sumsq_nat (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) = a ^ 2 + b ^ 2 := by
  have h1 : 0 < a ^ 2 + b ^ 2 := by
    rcases h with h | h
    · have := pow_two_pos_of_ne_zero h; positivity
    · have := pow_two_pos_of_ne_zero h; positivity
  exact ⟨(a ^ 2 + b ^ 2).toNat, by omega, by omega⟩

lemma cover_B1 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ n : famB1.Node, nval n = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  obtain ⟨m, hm, e⟩ := sumsq_nat a b h
  have h8 := sumsq_mod8 a b
  have h9 := sumsq_mod9 a b
  rw [← e] at h8 h9
  have hmem : m % 72 ∈ resB1 := by
    unfold resB1
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  obtain ⟨n, hn⟩ := ofNat_node 72 (by norm_num) resB1 resB1_lt m hm hmem
  refine ⟨n, hn.trans ?_⟩
  exact_mod_cast e

lemma cover_Bp (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) (he : Even (a + b)) :
    ∃ n : famBp.Node, nval n = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  obtain ⟨m, hm, e⟩ := sumsq_nat a b h
  have h8 := sumsq_mod8 a b
  have h9 := sumsq_mod9 a b
  have h2 : (a ^ 2 + b ^ 2) % 2 = 0 := by
    have : Even (a ^ 2 + b ^ 2) := by
      rw [Int.even_add] at he ⊢
      rwa [Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero]
    exact Int.even_iff.mp this
  rw [← e] at h8 h9 h2
  have hmem : m % 72 ∈ resBp := by
    unfold resBp
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  obtain ⟨n, hn⟩ := ofNat_node 72 (by norm_num) resBp resBp_lt m hm hmem
  refine ⟨n, hn.trans ?_⟩
  exact_mod_cast e

lemma cover_Bm (a b : ℤ) (ho : Odd (a + b)) :
    ∃ n : famBm.Node, nval n = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2] at ho
    simp at ho
  obtain ⟨m, hm, e⟩ := sumsq_nat a b h
  have h8 := sumsq_mod8 a b
  have h2 : (a ^ 2 + b ^ 2) % 2 = 1 := by
    have : Odd (a ^ 2 + b ^ 2) := by
      rw [Int.odd_add] at ho ⊢
      rwa [Int.odd_pow' two_ne_zero, Int.even_pow' two_ne_zero]
    exact Int.odd_iff.mp this
  rw [← e] at h8 h2
  have hmem : m % 4 ∈ ({1} : Finset ℕ) := by
    rw [Finset.mem_singleton]; omega
  obtain ⟨n, hn⟩ := ofNat_node 4 (by norm_num) {1} (by simp) m hm hmem
  refine ⟨n, hn.trans ?_⟩
  exact_mod_cast e

lemma cover_half (a b : ℤ) : ∃ n : Family.half.Node,
    nval n = ((a : ℝ) + 1 / 2) ^ 2 + ((b : ℝ) + 1 / 2) ^ 2 := by
  have h0 : ∀ z : ℤ, 0 ≤ z * (z + 1) ∧ Even (z * (z + 1)) := by
    intro z
    refine ⟨?_, Int.even_mul_succ_self z⟩
    rcases le_or_gt 0 z with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  obtain ⟨u, hu⟩ := (h0 a).2
  obtain ⟨v, hv⟩ := (h0 b).2
  have hu0 : 0 ≤ u := by have := (h0 a).1; omega
  have hv0 : 0 ≤ v := by have := (h0 b).1; omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = u + v := ⟨(u + v).toNat, by omega⟩
  have hsq : 4 * (j : ℤ) + 1 = (a + b + 1) ^ 2 + (a - b) ^ 2 := by
    rw [hj]; linear_combination (-2) * hu + (-2) * hv
  have h9 := sumsq_mod9 (a + b + 1) (a - b)
  rw [← hsq] at h9
  obtain ⟨n, hn⟩ := half_node j (by omega) (by omega)
  refine ⟨n, hn.trans ?_⟩
  have hjR : (j : ℝ) = u + v := by exact_mod_cast hj
  have huR : (a : ℝ) * (a + 1) = u + u := by exact_mod_cast hu
  have hvR : (b : ℝ) * (b + 1) = v + v := by exact_mod_cast hv
  rw [hjR]
  linear_combination -huR - hvR

/-! ### From the certificate to the auxiliary functions -/

theorem auxB_of_certificate {d : ℝ} (c : CertificateB d) :
    ∃ A : AuxB d, ∃ x, c.toParamsB.blocks.L x = (targetB c.toParamsB d).rhs ∧
      A.mu0 = c.toParamsB.blocks.H x 3 0 - tB c.toParamsB d 3 0 := by
  set p := c.toParamsB with hp
  set S := p.blocks with hS
  set T := targetB p d with hT
  obtain ⟨x, hx⟩ := c.bijective.2 T.rhs
  have hnode : ∀ a (n : (S.fam a).Node), S.H x a (nval n) = tB p d a (nval n) := by
    intro a n
    rw [← targetB_t]
    exact (Blocks.interpolation T hx a n).1
  set P : ∀ a : Fin 4, RadialPair := fun a =>
    Family.blockPair (F := S.fam a) (S.θ a) (S.θ' a) (S.θ_pos a) (S.θ'_pos a) (S.gap_pos a)
      (S.free a) (x a) with hP
  set F : RadialPair := ((P 0).add ((P 2).swap.smul (1 / 2))).add ((P 3).swap.smul (1 / 2)) with hF
  set H : RadialPair := ((P 1).add ((P 2).swap.smul (1 / 2))).add ((P 3).swap.smul (-(1 / 2)))
    with hH
  set ex : ℝ → ℝ := fun s => Real.exp (-(π * p.θx) * s) with hex
  set ey : ℝ → ℝ := fun s => Real.exp (-(π * p.θy) * s) with hey
  have hsum : ∀ (a : Fin 4) (s : ℝ), S.H x a s = pv (S.free a) (x a) s
      + (S.coup a 0 * S.K 0 (x 0) s + S.coup a 1 * S.K 1 (x 1) s
        + S.coup a 2 * S.K 2 (x 2) s + S.coup a 3 * S.K 3 (x 3) s) := by
    intro a s
    unfold Blocks.H
    rw [Fin.sum_univ_four]
  have c00 : S.coup 0 0 = 0 := rfl
  have c01 : S.coup 0 1 = 0 := rfl
  have c02 : S.coup 0 2 = 1 / 2 := rfl
  have c03 : S.coup 0 3 = 1 / 2 := rfl
  have c10 : S.coup 1 0 = 0 := rfl
  have c11 : S.coup 1 1 = 0 := rfl
  have c12 : S.coup 1 2 = 1 / 2 := rfl
  have c13 : S.coup 1 3 = -(1 / 2) := rfl
  have c20 : S.coup 2 0 = 1 := rfl
  have c21 : S.coup 2 1 = 1 := rfl
  have c22 : S.coup 2 2 = 0 := rfl
  have c23 : S.coup 2 3 = 0 := rfl
  have c30 : S.coup 3 0 = 1 := rfl
  have c31 : S.coup 3 1 = -1 := rfl
  have c32 : S.coup 3 2 = 0 := rfl
  have c33 : S.coup 3 3 = 0 := rfl
  have Ff : ∀ s, F.f s = ex s * S.H x 0 s := by
    intro s
    have h : F.f s = ex s * pv (S.free 0) (x 0) s + 1 / 2 * (ex s * S.K 2 (x 2) s)
        + 1 / 2 * (ex s * S.K 3 (x 3) s) := rfl
    rw [h, hsum, c00, c01, c02, c03]
    ring
  have Hf : ∀ s, H.f s = ex s * S.H x 1 s := by
    intro s
    have h : H.f s = ex s * pv (S.free 1) (x 1) s + 1 / 2 * (ex s * S.K 2 (x 2) s)
        + -(1 / 2) * (ex s * S.K 3 (x 3) s) := rfl
    rw [h, hsum, c10, c11, c12, c13]
    ring
  have Fg : ∀ y, F.g y = ey y * S.K 0 (x 0) y + 1 / 2 * (ey y * pv (S.free 2) (x 2) y)
      + 1 / 2 * (ey y * pv (S.free 3) (x 3) y) := fun y => rfl
  have Hg : ∀ y, H.g y = ey y * S.K 1 (x 1) y + 1 / 2 * (ey y * pv (S.free 2) (x 2) y)
      + -(1 / 2) * (ey y * pv (S.free 3) (x 3) y) := fun y => rfl
  have gsum : ∀ y, F.g y + H.g y = ey y * S.H x 2 y := by
    intro y; rw [Fg, Hg, hsum, c20, c21, c22, c23]; ring
  have gdiff : ∀ y, F.g y - H.g y = ey y * S.H x 3 y := by
    intro y; rw [Fg, Hg, hsum, c30, c31, c32, c33]; ring
  have cancel : ∀ θ s : ℝ, Real.exp (-(π * θ) * s) * Real.exp (π * θ * s) = 1 := by
    intro θ s
    rw [← Real.exp_add, show -(π * θ) * s + π * θ * s = 0 by ring, Real.exp_zero]
  have q_eq : ∀ s, VS s - F.f s = ex s * (tB p d 0 s - S.H x 0 s) := by
    intro s
    have h : tB p d 0 s = Real.exp (π * p.θx * s) * VS s := rfl
    rw [Ff, h, mul_sub, ← mul_assoc, hex]
    simp only [cancel, one_mul]
  have s_eq : ∀ s, VS (s + d ^ 2) - H.f s = ex s * (tB p d 1 s - S.H x 1 s) := by
    intro s
    have h : tB p d 1 s = Real.exp (π * p.θx * s) * VS (s + d ^ 2) := rfl
    rw [Hf, h, mul_sub, ← mul_assoc, hex]
    simp only [cancel, one_mul]
  have mp_eq : ∀ y, Lh 0 0 y + Lh 0 (d ^ 2) y + F.g y + H.g y =
      ey y * (S.H x 2 y - tB p d 2 y) := by
    intro y
    have h : tB p d 2 y = -(Real.exp (π * p.θy * y) * (Lh 0 0 y + Lh 0 (d ^ 2) y)) := rfl
    rw [add_assoc, gsum, h, sub_neg_eq_add, mul_add, ← mul_assoc, hey]
    simp only [cancel, one_mul]
    ring
  have mm_eq : ∀ y, Zh d y + F.g y - H.g y = ey y * (S.H x 3 y - tB p d 3 y) := by
    intro y
    have h : tB p d 3 y = -(Real.exp (π * p.θy * y) * Zh d y) := rfl
    rw [add_sub_assoc, gdiff, h, sub_neg_eq_add, mul_add, ← mul_assoc, hey]
    simp only [cancel, one_mul]
    ring
  have hexpos : ∀ s, 0 < ex s := fun s => Real.exp_pos _
  have heypos : ∀ s, 0 < ey s := fun s => Real.exp_pos _
  have hmu : Zz d + F.g 0 - H.g 0 = S.H x 3 0 - tB p d 3 0 := by
    have h := mm_eq 0
    rw [Zh_zero] at h
    rw [h, hey]
    simp
  refine ⟨{
    F := F
    H := H
    q_nonneg := fun s hs => ?_
    s_nonneg := fun s hs => ?_
    mup_nonneg := fun y hy => ?_
    mum_nonneg := fun y hy => ?_
    mu0_pos := ?_
    q_zero := fun s hs h => ?_
    s_zero := fun s hs h => ?_
    q_contact := fun a b hab => ?_
    s_contact := fun a b => ?_
    mup_contact := fun a b hab he => ?_
    mum_contact := fun a b ho => ?_ }, x, hx, hmu⟩
  · have h := mul_nonneg (hexpos s).le (sub_nonneg.mpr (c.F1_nonneg x hx s hs))
    rw [← q_eq] at h
    linarith
  · have h := mul_nonneg (hexpos s).le (sub_nonneg.mpr (c.F2_nonneg x hx s hs))
    rw [← s_eq] at h
    linarith
  · rw [mp_eq]
    exact mul_nonneg (heypos y).le (sub_nonneg.mpr (c.Fp_nonneg x hx y hy))
  · rw [← Zh_eq_sub d hy, mm_eq]
    exact mul_nonneg (heypos y).le (sub_nonneg.mpr (c.Fm_nonneg x hx y hy))
  · rw [hmu]
    exact sub_pos.mpr (c.Fm_zero_pos x hx)
  · have h1 := q_eq s
    rw [h, sub_self] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left (hexpos s).ne'
    obtain ⟨n, hn⟩ := c.F1_zero x hx s hs (sub_eq_zero.mp h2).symm
    obtain ⟨m, -, hm⟩ := ofNat_nval 72 (by norm_num) resB1 resB1_lt n
    exact ⟨m, hn.trans hm⟩
  · have h1 := s_eq s
    rw [h, sub_self] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left (hexpos s).ne'
    obtain ⟨n, hn⟩ := c.F2_zero x hx s hs (sub_eq_zero.mp h2).symm
    obtain ⟨j, hj⟩ := half_nval n
    exact ⟨j, hn.trans hj⟩
  · obtain ⟨n, hn⟩ := cover_B1 a b hab
    have h1 := q_eq (nval n)
    have h2 : S.H x 0 (nval n) = tB p d 0 (nval n) := hnode 0 n
    rw [h2, sub_self, mul_zero] at h1
    rw [← hn]
    exact (sub_eq_zero.mp h1).symm
  · obtain ⟨n, hn⟩ := cover_half a b
    have h1 := s_eq (nval n)
    have h2 : S.H x 1 (nval n) = tB p d 1 (nval n) := hnode 1 n
    rw [h2, sub_self, mul_zero] at h1
    rw [← hn]
    exact (sub_eq_zero.mp h1).symm
  · obtain ⟨n, hn⟩ := cover_Bp a b hab he
    have h2 : S.H x 2 (nval n) = tB p d 2 (nval n) := hnode 2 n
    rw [← hn, mp_eq, h2, sub_self, mul_zero]
  · obtain ⟨n, hn⟩ := cover_Bm a b ho
    have hpos : 0 < nval n := nval_pos n
    have h2 : S.H x 3 (nval n) = tB p d 3 (nval n) := hnode 3 n
    rw [← hn, ← Zh_eq_sub d hpos, mm_eq, h2, sub_self, mul_zero]

/-- **Theorem B, given the numerical certificate.** -/
theorem theoremB_of_certificate {d : ℝ} (c : CertificateB d) : TheoremB d := by
  obtain ⟨A, -⟩ := auxB_of_certificate c
  exact A.theoremB c.d_ne

/-- **Theorem B for arbitrary numbers of points, given the numerical certificate.**
The constant is `F_m(0)`. -/
theorem theoremBUnequal_of_certificate {d : ℝ} (c : CertificateB d) :
    ∃ x, c.toParamsB.blocks.L x = (targetB c.toParamsB d).rhs ∧
      TheoremBUnequal d (c.toParamsB.blocks.H x 3 0 - tB c.toParamsB d 3 0) := by
  obtain ⟨A, x, hx, hmu⟩ := auxB_of_certificate c
  exact ⟨x, hx, hmu ▸ A.theoremBUnequal c.d_ne⟩

end SQ
