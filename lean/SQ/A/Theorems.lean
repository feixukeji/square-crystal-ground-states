import SQ.A.Main

/-!
# The energy identity (Proposition 3.1) and Theorem A
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

namespace SQ

namespace Torus

variable {T : Torus} {p₁ p₂ : T.Phase}

/-- `⨍ ρ₁ρ₂`. -/
noncomputable def PP (u₁ : Sp p₁) (u₂ : Sp p₂) : ℝ :=
  cellAvg T.ω (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2)

lemma cellAvg_add {F G : ℂ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    cellAvg T.ω (fun z => F z + G z) = cellAvg T.ω F + cellAvg T.ω G := by
  have hF' := Complex.continuous_ofReal.comp hF
  have hG' := Complex.continuous_ofReal.comp hG
  have h := avg_add (T := T) hF' hG'
  have e : (fun z => (fun z => ((F z : ℝ) : ℂ)) z + (fun z => ((G z : ℝ) : ℂ)) z) =
      fun z => (((F z + G z : ℝ)) : ℂ) := by funext z; push_cast; rfl
  simp only [Function.comp_def] at h
  rw [e, avg_ofReal, avg_ofReal, avg_ofReal] at h
  exact_mod_cast h

lemma cellAvg_const_mul (c : ℝ) (F : ℂ → ℝ) :
    cellAvg T.ω (fun z => c * F z) = c * cellAvg T.ω F := by
  have h := avg_const_mul (T := T) (c : ℂ) (fun z => ((F z : ℝ) : ℂ))
  have e : (fun z => (c : ℂ) * ((F z : ℝ) : ℂ)) = fun z => (((c * F z : ℝ)) : ℂ) := by
    funext z; push_cast; rfl
  rw [e, avg_ofReal, avg_ofReal] at h
  exact_mod_cast h

lemma energy_eq (α : ℝ) (u₁ : Sp p₁) (u₂ : Sp p₂) :
    energyA α T.ω u₁.fn u₂.fn = PP u₁ u₁ + PP u₂ u₂ + 2 * α * PP u₁ u₂ := by
  have c1 : Continuous (fun z => ‖u₁.fn z‖ ^ 2) := (continuous_fn u₁).norm.pow 2
  have c2 : Continuous (fun z => ‖u₂.fn z‖ ^ 2) := (continuous_fn u₂).norm.pow 2
  have e : (fun z => ‖u₁.fn z‖ ^ 4 + ‖u₂.fn z‖ ^ 4
      + 2 * α * ‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) =
      fun z => (‖u₁.fn z‖ ^ 2 * ‖u₁.fn z‖ ^ 2 + ‖u₂.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2)
        + (2 * α) * (‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) := by
    funext z; ring
  have m11 : Continuous (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₁.fn z‖ ^ 2) := c1.mul c1
  have m22 : Continuous (fun z => ‖u₂.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) := c2.mul c2
  have m12 : Continuous (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) := c1.mul c2
  have m3 : Continuous (fun z => (2 * α) * (‖u₁.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2)) :=
    continuous_const.mul m12
  have m4 : Continuous (fun z => ‖u₁.fn z‖ ^ 2 * ‖u₁.fn z‖ ^ 2
      + ‖u₂.fn z‖ ^ 2 * ‖u₂.fn z‖ ^ 2) := m11.add m22
  unfold energyA PP
  rw [e, cellAvg_add m4 m3, cellAvg_add m11 m22, cellAvg_const_mul]

noncomputable def w (T : Torus) (k : Fin 2 → ℤ) : ℝ := Real.exp (-(π * sk T k))

/-- The diagonal and cross terms of the energy as sums over the dual lattice. -/
lemma parseval_re (u₁ : Sp p₁) (u₂ : Sp p₂) :
    HasSum (fun k => w T k * (PA u₁ u₂ k).re) (PP u₁ u₂) := by
  have h := Complex.hasSum_re (parseval u₁ u₂)
  rw [Complex.ofReal_re] at h
  refine h.congr_fun (fun k => ?_)
  unfold w PA
  rw [Complex.re_ofReal_mul]

lemma PA_self (u : Sp p₁) (k : Fin 2 → ℤ) : PA u u k = ((‖A u k‖ ^ 2 : ℝ) : ℂ) := by
  unfold PA
  rw [Complex.mul_conj']; push_cast; rfl

lemma parseval_self (u : Sp p₁) : HasSum (fun k => w T k * ‖A u k‖ ^ 2) (PP u u) := by
  refine (parseval_re u u).congr_fun (fun k => ?_)
  rw [PA_self, Complex.ofReal_re]

/-- The mode sum `E = ∑ w (|A₁|² + |A₂|² + 2α Re A₁ conj A₂)`. -/
lemma energy_modes (α : ℝ) (u₁ : Sp p₁) (u₂ : Sp p₂) :
    HasSum (fun k => w T k * (‖A u₁ k‖ ^ 2 + ‖A u₂ k‖ ^ 2 + 2 * α * (PA u₁ u₂ k).re))
      (energyA α T.ω u₁.fn u₂.fn) := by
  rw [energy_eq]
  refine (((parseval_self u₁).add (parseval_self u₂)).add
    ((parseval_re u₁ u₂).mul_left (2 * α))).congr_fun (fun k => ?_)
  ring

/-! ### The energy identity -/

section Prop1

variable {α : ℝ} (Ax : AuxA α) (κ : ℂ)
  (hκ : ∀ m, p₂.χ m = p₁.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)))

noncomputable def Rk (u₁ : Sp p₁) (u₂ : Sp p₂) (k : Fin 2 → ℤ) : ℝ :=
  (lmA α Ax.φ Ax.M (sk T k) * ‖A u₁ k + A u₂ k‖ ^ 2
    + lpA α Ax.φ Ax.M (sk T k) * ‖A u₁ k - A u₂ k‖ ^ 2) / 2

lemma sum_phi_zero (u : Sp p₁) : HasSum (fun k => Ax.φ.f (sk T k) * ‖A u k‖ ^ 2) 0 := by
  have h0 : ∀ m, p₁.χ m = p₁.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) 0 : ℂ)) := by
    intro m
    have : crs (T.lat m) 0 = 0 := by simp [crs]
    rw [this, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  obtain ⟨sf, sg, h⟩ := identity_P 0 h0 Ax.φ u u
  have eW : ∀ l, A12 0 h0 u u l = A u l := by
    intro l
    have : W 0 h0 l u = (rep p₁).U l u := by
      apply Subtype.ext
      show magTrans (0 + T.ak l) u.fn = magTrans (T.ak l) u.fn
      rw [zero_add]
    unfold A12
    rw [this, A_def]
  have e1 : ∀ k, (Ax.φ.f (sk T k) : ℂ) * PA u u k =
      ((Ax.φ.f (sk T k) * ‖A u k‖ ^ 2 : ℝ) : ℂ) := by
    intro k; rw [PA_self]; push_cast; rfl
  have e2 : ∀ l : Fin 2 → ℤ, Ax.φ.g (‖(0 : ℂ) + T.ak l‖ ^ 2) * ‖A12 0 h0 u u l‖ ^ 2 =
      -(Ax.φ.f (sk T l) * ‖A u l‖ ^ 2) := by
    intro l
    rw [zero_add, eW, Ax.anti, sk]; ring
  have s : Summable (fun k => Ax.φ.f (sk T k) * ‖A u k‖ ^ 2) :=
    Complex.summable_ofReal.mp (sf.congr e1)
  rw [tsum_congr e1, tsum_congr e2, tsum_neg, ← Complex.ofReal_tsum, Complex.ofReal_inj] at h
  have h1 : ∑' k, Ax.φ.f (sk T k) * ‖A u k‖ ^ 2 = 0 := by linarith
  exact h1 ▸ s.hasSum

include hκ in
lemma sum_M (u₁ : Sp p₁) (u₂ : Sp p₂) :
    Summable (fun l : Fin 2 → ℤ => Ax.M.f (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) ∧
    HasSum (fun k => Ax.M.g (sk T k) * (PA u₁ u₂ k).re)
      (∑' l : Fin 2 → ℤ, Ax.M.f (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) := by
  obtain ⟨sf, sg, h⟩ := identity_P κ hκ Ax.M.swap u₁ u₂
  refine ⟨sg, ?_⟩
  have h1 := Complex.hasSum_re sf.hasSum
  rw [h, Complex.ofReal_re] at h1
  refine h1.congr_fun (fun k => ?_)
  rw [Complex.re_ofReal_mul]
  rfl

include hκ in
/-- **The energy identity** (Proposition 3.1). -/
lemma energy_identity (u₁ : Sp p₁) (u₂ : Sp p₂) :
    HasSum (Rk Ax u₁ u₂) (energyA α T.ω u₁.fn u₂.fn
      - ∑' l : Fin 2 → ℤ, Ax.M.f (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) := by
  have h1 := energy_modes α u₁ u₂
  have h2 := sum_phi_zero Ax u₁
  have h3 := sum_phi_zero Ax u₂
  have h4 := (sum_M Ax κ hκ u₁ u₂).2
  have h := (h1.sub ((h2.add h3).div_const 2)).sub h4
  rw [add_zero, zero_div, sub_zero] at h
  refine h.congr_fun (fun k => ?_)
  unfold Rk lmA lpA w
  have e1 : ‖A u₁ k + A u₂ k‖ ^ 2 = ‖A u₁ k‖ ^ 2 + ‖A u₂ k‖ ^ 2 + 2 * (PA u₁ u₂ k).re := by
    unfold PA
    simp only [Complex.sq_norm, Complex.normSq_add]
  have e2 : ‖A u₁ k - A u₂ k‖ ^ 2 = ‖A u₁ k‖ ^ 2 + ‖A u₂ k‖ ^ 2 - 2 * (PA u₁ u₂ k).re := by
    unfold PA
    simp only [Complex.sq_norm, Complex.normSq_sub]
  rw [e1, e2]
  ring

lemma sk_pos {k : Fin 2 → ℤ} (hk : k ≠ 0) : 0 < sk T k := by
  have h : T.ak k ≠ 0 := by
    intro h
    have h1 : T.lat k = 0 := by
      unfold ak at h
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h T.N_ne
    have h2 : (k 0 : ℝ) • T.ω 0 + (k 1 : ℝ) • T.ω 1 = 0 := by
      rw [Complex.real_smul, Complex.real_smul]
      simpa [lat, clat] using h1
    have h3 := Fintype.linearIndependent_iff.mp T.ω.linearIndependent (fun i => (k i : ℝ))
      (by rw [Fin.sum_univ_two]; exact h2)
    apply hk
    funext i
    have := h3 i
    exact_mod_cast this
  have := norm_pos_iff.mpr h
  unfold sk; positivity

lemma Rk_nonneg (u₁ : Sp p₁) (u₂ : Sp p₂) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 ≤ Rk Ax u₁ u₂ k := by
  have h := sk_pos (T := T) hk
  have h1 := Ax.lm_nonneg _ h
  have h2 := Ax.lp_nonneg _ h.le
  unfold Rk
  positivity

lemma Rk_zero (u₁ : Sp p₁) (u₂ : Sp p₂) : Rk Ax u₁ u₂ 0 =
    eSqA α * (ms u₁ + ms u₂) ^ 2 / 4 + lpA α Ax.φ Ax.M 0 / 2 * (ms u₁ - ms u₂) ^ 2 := by
  have h0 : sk T 0 = 0 := by simp [sk, ak_zero]
  unfold Rk
  rw [h0, A_zero, A_zero, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, lm_zero_eq]
  ring

include hκ in
/-- The inequality, and the vanishing of all terms in case of equality. -/
lemma bound_and_contacts (u₁ : Sp p₁) (u₂ : Sp p₂) :
    eSqA α * (ms u₁ + ms u₂) ^ 2 / 4 + lpA α Ax.φ Ax.M 0 / 2 * (ms u₁ - ms u₂) ^ 2
      ≤ energyA α T.ω u₁.fn u₂.fn ∧
    (energyA α T.ω u₁.fn u₂.fn =
        eSqA α * (ms u₁ + ms u₂) ^ 2 / 4 + lpA α Ax.φ Ax.M 0 / 2 * (ms u₁ - ms u₂) ^ 2 →
      ∀ k, k ≠ 0 → Rk Ax u₁ u₂ k = 0) := by
  have h := energy_identity Ax κ hκ u₁ u₂
  have hM : 0 ≤ ∑' l : Fin 2 → ℤ, Ax.M.f (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 :=
    tsum_nonneg (fun l => mul_nonneg (Ax.m_nonneg _ (sq_nonneg _)) (sq_nonneg _))
  have hsplit := h.summable.tsum_eq_add_tsum_ite 0
  rw [h.tsum_eq, Rk_zero] at hsplit
  have hrest : ∀ k, 0 ≤ (if k = 0 then (0 : ℝ) else Rk Ax u₁ u₂ k) := by
    intro k
    split
    · exact le_rfl
    · rename_i hk; exact Rk_nonneg Ax u₁ u₂ hk
  have hR : 0 ≤ ∑' k, (if k = 0 then (0 : ℝ) else Rk Ax u₁ u₂ k) := tsum_nonneg hrest
  refine ⟨by linarith, fun he k hk => ?_⟩
  have h0 : ∑' k, (if k = 0 then (0 : ℝ) else Rk Ax u₁ u₂ k) = 0 := by linarith
  have hs : Summable (fun k => if k = 0 then (0 : ℝ) else Rk Ax u₁ u₂ k) := by
    refine (h.summable.update 0 0).congr (fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · rw [Function.update_of_ne hk, if_neg hk]
  have h1 := hs.le_tsum k (fun j _ => hrest j)
  rw [h0, if_neg hk] at h1
  exact le_antisymm h1 (Rk_nonneg Ax u₁ u₂ hk)

end Prop1

/-! ### Consequences of equality -/

/-- What equality forces on the amplitudes. -/
structure Forced (u₁ : Sp p₁) (u₂ : Sp p₂) : Prop where
  norm_eq : ∀ k, ‖A u₁ k‖ = ‖A u₂ k‖
  support : ∀ k, A u₁ k ≠ 0 → ∃ z : ℕ, sk T k = z ∧ A u₂ k = (-1) ^ z * A u₁ k

lemma A_central {p : T.Phase} (u : Sp p) (m : Fin 2 → ℤ) : ‖A u ((T.N : ℤ) • m)‖ = ms u := by
  have h := A_shift u 0 m
  rw [zero_add] at h
  rw [h, norm_mul, norm_mul, p.norm, norm_inv, norm_ph, inv_one, one_mul, one_mul, A_zero,
    Complex.norm_real, Real.norm_of_nonneg (ms_nonneg _)]

lemma forced_of_vanishing {α : ℝ} (Ax : AuxA α) (u₁ : Sp p₁) (u₂ : Sp p₂)
    (h : ∀ k, k ≠ 0 → Rk Ax u₁ u₂ k = 0) : ms u₁ = ms u₂ ∧ Forced u₁ u₂ := by
  have key : ∀ k : Fin 2 → ℤ, k ≠ 0 →
      (A u₂ k = -A u₁ k ∧ (A u₁ k ≠ 0 → ∃ n : ℕ, sk T k = 2 * n + 1)) ∨
      (A u₂ k = A u₁ k ∧ (A u₁ k ≠ 0 → ∃ n : ℕ, sk T k = 2 * n)) := by
    intro k hk
    have hs := sk_pos (T := T) hk
    have h1 := Ax.lm_nonneg _ hs
    have h2 := Ax.lp_nonneg _ hs.le
    have h3 := h k hk
    unfold Rk at h3
    have a : lmA α Ax.φ Ax.M (sk T k) * ‖A u₁ k + A u₂ k‖ ^ 2 = 0 := by
      have := mul_nonneg h1 (sq_nonneg ‖A u₁ k + A u₂ k‖)
      have := mul_nonneg h2 (sq_nonneg ‖A u₁ k - A u₂ k‖)
      linarith
    have b : lpA α Ax.φ Ax.M (sk T k) * ‖A u₁ k - A u₂ k‖ ^ 2 = 0 := by linarith
    have sq0 : ∀ z : ℂ, ‖z‖ ^ 2 = 0 → z = 0 := fun z hz =>
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)
    by_cases hp : A u₁ k + A u₂ k = 0
    · left
      have e : A u₂ k = -A u₁ k := eq_neg_of_add_eq_zero_right hp
      refine ⟨e, fun h0 => ?_⟩
      have hm : A u₁ k - A u₂ k ≠ 0 := by
        rw [e, sub_neg_eq_add, ← two_mul]
        exact mul_ne_zero two_ne_zero h0
      have := (mul_eq_zero.mp b).resolve_right (fun h => hm (sq0 _ h))
      exact Ax.lp_zero _ hs.le this
    · right
      have hlm := (mul_eq_zero.mp a).resolve_right (fun h => hp (sq0 _ h))
      obtain ⟨n, hn⟩ := Ax.lm_zero _ hs hlm
      have hlp : lpA α Ax.φ Ax.M (sk T k) ≠ 0 := by
        intro hc
        obtain ⟨j, hj⟩ := Ax.lp_zero _ hs.le hc
        rw [hn] at hj
        have : 2 * n = 2 * j + 1 := by exact_mod_cast hj
        omega
      have hm := sq0 _ ((mul_eq_zero.mp b).resolve_left hlp)
      exact ⟨(sub_eq_zero.mp hm).symm, fun _ => ⟨n, hn⟩⟩
  have hnorm : ∀ k : Fin 2 → ℤ, k ≠ 0 → ‖A u₁ k‖ = ‖A u₂ k‖ := by
    intro k hk
    rcases key k hk with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    rw [norm_neg]
  have hms : ms u₁ = ms u₂ := by
    have hk : (T.N : ℤ) • (![1, 0] : Fin 2 → ℤ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [T.N_pos.ne'] at this
    have := hnorm _ hk
    rwa [A_central, A_central] at this
  refine ⟨hms, ⟨fun k => ?_, fun k h0 => ?_⟩⟩
  · by_cases hk : k = 0
    · rw [hk, A_zero, A_zero, hms]
    · exact hnorm k hk
  · by_cases hk : k = 0
    · refine ⟨0, by simp [hk, sk, ak_zero], ?_⟩
      rw [hk, A_zero, A_zero, hms, pow_zero, one_mul]
    · rcases key k hk with ⟨e, hz⟩ | ⟨e, hz⟩
      · obtain ⟨n, hn⟩ := hz h0
        refine ⟨2 * n + 1, by rw [hn]; push_cast; ring, ?_⟩
        rw [e, pow_succ, pow_mul]; simp
      · obtain ⟨n, hn⟩ := hz h0
        refine ⟨2 * n, by rw [hn]; push_cast; ring, ?_⟩
        rw [e, pow_mul]; simp

/-! ### The square lattice -/

lemma ak_injective : Function.Injective T.ak := by
  intro k l h
  by_contra hne
  have h1 := sk_pos (T := T) (sub_ne_zero.mpr hne)
  have h2 : T.ak (k - l) = 0 := by
    have h3 := T.ak_add (k - l) l
    rw [sub_add_cancel, h] at h3
    exact add_eq_right.mp h3.symm
  unfold sk at h1
  rw [h2, norm_zero] at h1
  simp at h1

/-- The support of the amplitudes of a forced pair is a unit square lattice. -/
lemma square_lattice (u₁ : Sp p₁) (u₂ : Sp p₂) (hf : Forced u₁ u₂) {n : ℝ} (hn : 0 < n)
    (hm : ms u₁ = n) :
    ∃ (ρ : ℂ) (K : (Fin 2 → ℤ) → (Fin 2 → ℤ)), ‖ρ‖ = 1 ∧
      (∀ m, T.ak (K m) = ρ * ((m 0 : ℂ) + (m 1 : ℂ) * Complex.I)) ∧
      (∀ m, ‖A u₁ (K m)‖ = n) ∧ (∀ k, A u₁ k ≠ 0 → ∃ m, K m = k) ∧
      (∀ k, ∃ m, K m = (T.N : ℤ) • k) := by
  classical
  set v : Sp p₁ := ((Real.sqrt n : ℝ) : ℂ)⁻¹ • u₁ with hv
  have hsq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  have hsq0 : (Real.sqrt n) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hvn : ‖v‖ = 1 := by
    have h : ‖u₁‖ = Real.sqrt n := by
      rw [← hm, ← norm_sq_eq_mass, Real.sqrt_sq (norm_nonneg _)]
    rw [hv, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h,
      inv_mul_cancel₀ hsq0]
  have hamp : ∀ k, (rep p₁).amp v k = (n : ℂ)⁻¹ * A u₁ k := by
    intro k
    unfold HeisRep.amp
    rw [hv, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, A_def, map_inv₀,
      Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, ← sq, hsq]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hamp0 : ∀ k, (rep p₁).amp v k ≠ 0 ↔ A u₁ k ≠ 0 := by
    intro k; rw [hamp]; simp [hnC]
  set g : (Fin 2 → ℤ) →+ Plane := AddMonoidHom.mk' (fun k => toPlane (T.ak k))
    (fun a b => by rw [ak_add, map_add]) with hgdef
  set P : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) →+ ℝ :=
    AddMonoidHom.mk' (fun k => (innerₛₗ ℝ (g k)).toAddMonoidHom.comp g)
      (fun a b => by
        refine AddMonoidHom.ext (fun l => ?_)
        show (inner ℝ (g (a + b)) (g l) : ℝ) = inner ℝ (g a) (g l) + inner ℝ (g b) (g l)
        rw [map_add, inner_add_left]) with hP
  have hPkk : ∀ k, P k k = sk T k := by
    intro k
    show (inner ℝ (toPlane (T.ak k)) (toPlane (T.ak k)) : ℝ) = _
    rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, sk]
  have hwedge : ∀ a b : ℂ, wedge (toPlane a) (toPlane b) = crs a b := by
    intro a b
    rw [toPlane_apply, toPlane_apply]
    simp [wedge, crs, Complex.mul_im]
    ring
  have gram : ∀ k l, P k k * P l l - P k l ^ 2 = ((det2 k l : ℝ) / T.N) ^ 2 := by
    intro k l
    rw [← crs_ak (T := T), ← hwedge, wedge_sq, hPkk, hPkk,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    rfl
  have hsupp : ∀ k, (rep p₁).amp v k ≠ 0 → ∃ z : ℤ, P k k = z := by
    intro k hk
    obtain ⟨z, hz, -⟩ := hf.support k ((hamp0 k).mp hk)
    exact ⟨z, by rw [hPkk, hz]; simp⟩
  have hsymm : ∀ k l, P k l = P l k := fun k l => by
    show (inner ℝ (g k) (g l) : ℝ) = inner ℝ (g l) (g k)
    exact real_inner_comm _ _
  have hrig := (rep p₁).rigidity T.N_pos (finrank_V_le (T := T) p₁.norm).2 hvn P hsymm gram
    hsupp
  set H := (rep p₁).stab hvn with hH
  have hHne : ∀ k, k ∈ H ↔ A u₁ k ≠ 0 := by
    intro k
    rw [hH, HeisRep.mem_stab, ← hamp0]
    constructor
    · intro h h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    · intro h
      exact (hrig k).resolve_left (fun h0 => h (norm_eq_zero.mp h0))
  have hNH : ∀ m : Fin 2 → ℤ, (T.N : ℤ) • m ∈ H := fun m => (rep p₁).central_mem_stab hvn m
  -- the lattice
  set f : (Fin 2 → ℤ) →+ Plane := AddMonoidHom.mk' (fun k => toPlane (T.ak k))
    (fun a b => by rw [ak_add, map_add]) with hfdef
  set L : Submodule ℤ Plane := (AddSubgroup.map f H).toIntSubmodule with hL
  have memL : ∀ x, x ∈ L ↔ ∃ k ∈ H, toPlane (T.ak k) = x := fun x => Iff.rfl
  set BL : Module.Basis (Fin 2) ℝ Plane := T.ω.map toPlane.toLinearEquiv with hBL
  have hlv : ∀ k : Fin 2 → ℤ, latVec BL k = toPlane (T.ak ((T.N : ℤ) • k)) := by
    intro k
    rw [ak_smul_N]
    have e : T.lat k = (k 0 : ℝ) • T.ω 0 + (k 1 : ℝ) • T.ω 1 := by
      rw [Complex.real_smul, Complex.real_smul]; simp [lat, clat]
    rw [e, map_add, map_smul, map_smul]
    rfl
  have hB : ∀ j, BL j ∈ L := by
    intro j
    refine (memL _).mpr ⟨_, hNH (Pi.single j 1), ?_⟩
    rw [← hlv, latVec_single]
  have hLn : ∀ x ∈ L, ∃ z : ℤ, ‖x‖ ^ 2 = z := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := (memL x).mp hx
    obtain ⟨z, hz, -⟩ := hf.support k ((hHne k).mp hk)
    exact ⟨z, by rw [LinearIsometryEquiv.norm_map, ← sk, hz]; simp⟩
  obtain ⟨D⟩ := exists_intBasis (B := BL) L hB hLn
  have hAB : cellArea BL = T.N := by
    have h : cellArea BL = |wedge (toPlane (T.ω 0)) (toPlane (T.ω 1))| := rfl
    rw [h, hwedge, T.area, Nat.abs_cast]
  -- `N` representatives
  set S : Finset (Fin 2 → Fin T.N) := Finset.univ.filter (fun j => boxZ j ∈ H) with hS
  have hScard : S.card = T.N := by
    have h := (rep p₁).sum_amp_sq T.N_pos (finrank_V_le (T := T) p₁.norm).2 hvn
    have e : ∀ j : Fin 2 → Fin T.N, ‖(rep p₁).amp v (boxZ j)‖ ^ 2 =
        if boxZ j ∈ H then 1 else 0 := by
      intro j
      split
      · rename_i hj
        rw [show ‖(rep p₁).amp v (boxZ j)‖ = 1 from hj, one_pow]
      · rename_i hj
        rw [(hrig _).resolve_right hj, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_boole] at h
    exact_mod_cast h
  set e : Fin T.N ≃ S := (finCongr hScard.symm).trans S.equivFin.symm with he
  have hmemS : ∀ i : Fin T.N, boxZ (e i).1 ∈ H := fun i =>
    (Finset.mem_filter.mp (e i).2).2
  set vv : Fin T.N → L := fun i => ⟨toPlane (T.ak (boxZ (e i).1)), (memL _).mpr ⟨_, hmemS i, rfl⟩⟩
    with hvv
  have hinc : Incongruent BL (fun i => (vv i : Plane)) := by
    intro i j k h
    change toPlane (T.ak (boxZ (e i).1)) - toPlane (T.ak (boxZ (e j).1)) = latVec BL k at h
    rw [hlv, sub_eq_iff_eq_add, ← map_add, ← ak_add] at h
    have h2 := ak_injective (toPlane.injective h)
    have h3 : (e i).1 = (e j).1 := by
      funext t
      have h4 := congrFun h2 t
      simp only [boxZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
      have a := ((e i).1 t).isLt
      have b := ((e j).1 t).isLt
      have h5 : (T.N : ℤ) ∣ (((e i).1 t).val : ℤ) - ((e j).1 t).val :=
        ⟨k t, by linear_combination h4⟩
      have h6 := Int.eq_zero_of_abs_lt_dvd h5 (abs_lt.mpr ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    exact e.injective (Subtype.ext h3)
  have hcount := (D.count hB vv hinc).1
  have hle : D.M.det.natAbs ≤ T.N := by
    have := D.finite_quot one_ne_zero hB
    have hsurj : Function.Surjective
        (fun i => (Submodule.Quotient.mk (vv i) : L ⧸ D.sub 1 hB)) := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨k, hk, hkx⟩ := (memL _).mp x.2
      set q := (boxEquiv T.N T.N_pos).symm k with hq
      have hkq : boxZ q.1 - (T.N : ℤ) • q.2 = k := (boxEquiv T.N T.N_pos).apply_symm_apply k
      have hj : boxZ q.1 ∈ H := by
        have e1 : boxZ q.1 = k + (T.N : ℤ) • q.2 := by rw [← hkq, sub_add_cancel]
        rw [e1]; exact H.add_mem hk (hNH _)
      have hjS : q.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      refine ⟨e.symm ⟨q.1, hjS⟩, ?_⟩
      simp only
      rw [Submodule.Quotient.eq, D.mem_sub_one hB]
      refine ⟨q.2, ?_⟩
      rw [Submodule.coe_sub]
      change toPlane (T.ak (boxZ (e (e.symm ⟨q.1, hjS⟩)).1)) - (x : Plane) = latVec BL q.2
      rw [e.apply_symm_apply, ← hkx, hlv, sub_eq_iff_eq_add, ← map_add, ← ak_add]
      congr 2
      change boxZ q.1 = (T.N : ℤ) • q.2 + k
      rw [← hkq]; abel
    have h := Nat.card_le_card_of_surjective _ hsurj
    rwa [D.card_quot one_ne_zero hB, one_pow, one_mul, Nat.card_fin] at h
  have hdetN : D.M.det.natAbs = T.N := le_antisymm hle hcount
  have hW : |wedge (D.e 0 : Plane) (D.e 1 : Plane)| = 1 := by
    have h := D.area_eq
    rw [hAB] at h
    have h2 : |(D.M.det : ℝ)| = T.N := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hdetN]
    rw [h2] at h
    have hN0 := T.N_neR
    exact mul_left_cancel₀ hN0 (by rw [mul_one]; exact h.symm)
  have hdisc : 4 * D.a * D.c - D.b * D.b = 4 := by
    have h := D.disc_eq
    rw [← sq_abs, hW, one_pow, mul_one] at h
    exact_mod_cast h.symm
  obtain ⟨φ, hφ⟩ := D.exists_isometry hdisc
  set ρ : ℂ := toPlane.symm (φ (intVec ![1, 0])) with hρ
  set σ : ℂ := toPlane.symm (φ (intVec ![0, 1])) with hσ
  have hint : ∀ m : Fin 2 → ℤ, toPlane.symm (φ (intVec m)) = (m 0 : ℂ) * ρ + (m 1 : ℂ) * σ := by
    intro m
    have e1 : intVec m = (m 0 : ℝ) • intVec ![1, 0] + (m 1 : ℝ) • intVec ![0, 1] := by
      ext i; fin_cases i <;> simp [intVec]
    rw [e1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hρ, ← hσ,
      Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have hunit : ∀ m : Fin 2 → ℤ, ‖intVec m‖ ^ 2 = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 :=
    AuxB.norm_sq_intVec
  have hρ1 : ‖ρ‖ = 1 := by
    have h : ‖ρ‖ ^ 2 = 1 := by
      rw [hρ, LinearIsometryEquiv.norm_map, φ.norm_map, hunit]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hσ1 : ‖σ‖ = 1 := by
    have h : ‖σ‖ ^ 2 = 1 := by
      rw [hσ, LinearIsometryEquiv.norm_map, φ.norm_map, hunit]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have horth : (inner ℝ ρ σ : ℝ) = 0 := by
    rw [hρ, hσ, LinearIsometryEquiv.inner_map_map, φ.inner_map_map, inner_plane]
    simp [intVec]
  obtain ⟨ε, hε, hσε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ σ = (ε : ℂ) * Complex.I * ρ := by
    set c : ℂ := σ * conj ρ with hc
    have hρρ : conj ρ * ρ = 1 := by
      rw [mul_comm, Complex.mul_conj', hρ1]; simp
    have hσc : σ = c * ρ := by rw [hc, mul_assoc, hρρ, mul_one]
    have hcre : c.re = 0 := by
      rw [Complex.inner] at horth
      exact horth
    have hcn : ‖c‖ = 1 := by rw [hc, norm_mul, Complex.norm_conj, hρ1, hσ1, mul_one]
    have hcim : c.im ^ 2 = 1 := by
      have h := Complex.sq_norm c
      rw [hcn, Complex.normSq_apply, hcre] at h
      linear_combination -h
    have hce : c = (c.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [hcre, Complex.ofReal_zero, zero_add]
    rcases sq_eq_one_iff.mp hcim with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hσc, hce, h]; push_cast; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hσc, hce, h]; push_cast; ring
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ m : Fin 2 → ℤ, ∃ k ∈ H, T.ak k = ρ * ((m 0 : ℂ) + (m 1 : ℂ) * Complex.I) := by
    intro m
    have h1 : φ (intVec ![m 0, ε * m 1]) ∈ L := (hφ _).mpr ⟨_, rfl⟩
    obtain ⟨k, hk, hkx⟩ := (memL _).mp h1
    refine ⟨k, hk, ?_⟩
    have h2 := congrArg toPlane.symm hkx
    rw [LinearIsometryEquiv.symm_apply_apply, hint] at h2
    rw [h2, hσε]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast hεε
    push_cast
    linear_combination ((m 1 : ℂ) * Complex.I * ρ) * h3
  choose K hKH hK using hmem
  refine ⟨ρ, K, hρ1, hK, fun m => ?_, fun k hk => ?_, fun k => ?_⟩
  · have h : ‖(rep p₁).amp v (K m)‖ = 1 := hKH m
    rw [hamp, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
      inv_mul_eq_one₀ hn.ne'] at h
    exact h.symm
  · have h1 : toPlane (T.ak k) ∈ L := (memL _).mpr ⟨k, (hHne k).mpr hk, rfl⟩
    obtain ⟨m, hm'⟩ := (hφ _).mp h1
    refine ⟨![m 0, ε * m 1], ak_injective (T := T) ?_⟩
    have h2 := congrArg toPlane.symm hm'
    rw [LinearIsometryEquiv.symm_apply_apply, hint] at h2
    rw [hK, h2, hσε]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  · have h1 : toPlane (T.ak ((T.N : ℤ) • k)) ∈ L := (memL _).mpr ⟨_, hNH k, rfl⟩
    obtain ⟨m, hm'⟩ := (hφ _).mp h1
    refine ⟨![m 0, ε * m 1], ak_injective (T := T) ?_⟩
    have h2 := congrArg toPlane.symm hm'
    rw [LinearIsometryEquiv.symm_apply_apply, hint] at h2
    rw [hK, h2, hσε]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring

/-! ### The densities -/

/-- The Fourier series of the square density. -/
noncomputable def sqTerm (x : ℂ) (j : Fin 2 → ℤ) : ℂ :=
  (-1 : ℂ) ^ (j 0 * j 1)
    * (Real.exp (-π * ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2) / 2) : ℂ)
    * Complex.exp (2 * π * Complex.I * ((j 0 : ℝ) * x.re + (j 1 : ℝ) * x.im : ℝ))

lemma sqDensity_eq (x : ℂ) : sqDensity x = (∑' j, sqTerm x j).re := rfl

lemma norm_sqTerm (x : ℂ) (j : Fin 2 → ℤ) :
    ‖sqTerm x j‖ = Real.exp (-π * ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2) / 2) := by
  have h := norm_cexp_two_pi ((j 0 : ℝ) * x.re + (j 1 : ℝ) * x.im)
  unfold sqTerm
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, h, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma summable_half_int :
    Summable (fun j : Fin 2 → ℤ => Real.exp (-π * ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2) / 2)) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨C, hC⟩ := exp_le_quad hπ
  have h := summable_radial_int (f := fun s => Real.exp (-(π / 2) * s))
    ⟨C, fun s hs => by rw [abs_of_pos (Real.exp_pos _)]; exact hC s hs⟩
  refine h.congr (fun k => ?_)
  congr 1; ring

lemma summable_sqTerm (x : ℂ) : Summable (sqTerm x) :=
  Summable.of_norm (summable_half_int.congr (fun j => (norm_sqTerm x j).symm))

lemma tsum_sqTerm_real (x : ℂ) : ∑' j, sqTerm x j = (sqDensity x : ℂ) := by
  have h : conj (∑' j, sqTerm x j) = ∑' j, sqTerm x j := by
    rw [Complex.conj_tsum]
    rw [← (Equiv.neg (Fin 2 → ℤ)).tsum_eq (sqTerm x)]
    refine tsum_congr (fun j => ?_)
    unfold sqTerm
    simp only [Equiv.neg_apply, Pi.neg_apply, neg_mul_neg, Int.cast_neg, map_mul, map_zpow₀,
      map_neg, map_one, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_ofNat, neg_sq]
    congr 2
    push_cast; ring
  rw [sqDensity_eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- Densities of a forced pair. -/
lemma densities (u₁ : Sp p₁) (u₂ : Sp p₂) (hf : Forced u₁ u₂) {n : ℝ} (hn : 0 < n)
    (hm : ms u₁ = n) :
    IsSquarePair T.ω (fun z => u₁.fn z / (Real.sqrt n : ℂ))
      (fun z => u₂.fn z / (Real.sqrt n : ℂ)) := by
  obtain ⟨ρ, K, hρ1, hK, hA, hsupp, hcentral⟩ := square_lattice u₁ u₂ hf hn hm
  have hρρ : conj ρ * ρ = 1 := by
    rw [mul_comm, Complex.mul_conj', hρ1]; simp
  have hcrs : ∀ (m : Fin 2 → ℤ) (z : ℂ), crs (T.ak (K m)) z =
      (m 0 : ℝ) * (conj ρ * z).im - (m 1 : ℝ) * (conj ρ * z).re := by
    intro m z
    rw [hK]
    unfold crs
    simp only [map_mul, map_add, map_intCast, Complex.conj_I]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hKinj : Function.Injective K := by
    intro a b h
    have h1 := congrArg T.ak h
    rw [hK, hK] at h1
    have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hρ1; exact zero_ne_one hρ1
    have h2 := mul_left_cancel₀ hρ0 h1
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp at h3 h4
    funext i; fin_cases i
    exacts [h3, h4]
  have hKadd : ∀ a b, K (a + b) = K a + K b := by
    intro a b
    refine ak_injective (T := T) ?_
    rw [ak_add, hK, hK, hK]
    simp only [Pi.add_apply]; push_cast; ring
  have hsk : ∀ m, sk T (K m) = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by
    intro m
    rw [sk, hK, norm_mul, hρ1, one_mul, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  -- phases
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set c : (Fin 2 → ℤ) → ℂ := fun m => A u₁ (K m) / n with hc
  have hcn : ∀ m, ‖c m‖ = 1 := by
    intro m
    simp only [hc, norm_div, hA, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
  have hcA : ∀ m, A u₁ (K m) = n * c m := fun m => by simp only [hc]; rw [mul_div_cancel₀ _ hnC]
  have heig : ∀ m, (rep p₁).U (K m) u₁ = c m • u₁ := by
    intro m
    have h1 : ‖u₁‖ ^ 2 = n := by rw [norm_sq_eq_mass, hm]
    have h2 : ‖(rep p₁).U (K m) u₁ - c m • u₁‖ ^ 2 = 0 := by
      have h3 : ⟪(rep p₁).U (K m) u₁, u₁⟫_ℂ = conj (A u₁ (K m)) := by
        rw [A_def, inner_conj_symm]
      have h4 : c m * conj (c m) = 1 := by
        rw [Complex.mul_conj', hcn]; simp
      have h5 : c m * ⟪(rep p₁).U (K m) u₁, u₁⟫_ℂ = (n : ℂ) := by
        rw [h3, hcA, map_mul, Complex.conj_ofReal, mul_left_comm, h4, mul_one]
      rw [@norm_sub_sq ℂ, (rep p₁).norm_U, norm_smul, hcn, one_mul, inner_smul_right, h5, h1]
      simp
      ring
    have h3 := pow_eq_zero_iff two_ne_zero |>.mp h2
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have hu0 : u₁ ≠ 0 := by
    intro h
    have h1 : ‖u₁‖ ^ 2 = n := by rw [norm_sq_eq_mass, hm]
    rw [h, norm_zero] at h1
    simp at h1
    exact hn.ne h1
  have hmul : ∀ a b, c a * c b = ph 1 (det2 a b) * c (a + b) := by
    intro a b
    have h1 := (rep p₁).U_mul (K a) (K b) u₁
    rw [heig, map_smul, heig, smul_smul, ← hKadd, heig, smul_smul] at h1
    have h2 := smul_left_injective ℂ hu0 h1
    have h3 : ph T.N (det2 (K a) (K b)) = ph 1 (det2 a b) := by
      have h4 : (det2 (K a) (K b) : ℝ) / T.N = det2 a b := by
        rw [← crs_ak (T := T), hcrs, hK]
        have e : conj ρ * (ρ * ((b 0 : ℂ) + (b 1 : ℂ) * Complex.I)) =
            (b 0 : ℂ) + (b 1 : ℂ) * Complex.I := by
          rw [← mul_assoc, hρρ, one_mul]
        rw [e]
        simp [det2]
      unfold ph
      congr 1
      have h5 : ((det2 (K a) (K b) : ℤ) : ℂ) / (T.N : ℂ) = ((det2 a b : ℤ) : ℂ) := by
        exact_mod_cast h4
      rw [mul_div_assoc, h5]
      simp
    rw [mul_comm, h2, h3]
  have hc0 : c 0 = 1 := by
    have h := hmul 0 0
    have e : det2 (0 : Fin 2 → ℤ) 0 = 0 := by simp [det2]
    rw [e, ph_zero, one_mul, add_zero] at h
    have h0 : c 0 ≠ 0 := fun h => by
      have := hcn 0
      rw [h, norm_zero] at this; exact zero_ne_one this
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact h)
  have hpow : ∀ (a : Fin 2 → ℤ) (k : ℤ), c (k • a) = c a ^ k := by
    intro a k
    have h0 : c a ≠ 0 := fun h => by
      have := hcn a
      rw [h, norm_zero] at this; exact zero_ne_one this
    have step : ∀ j : ℤ, c ((j + 1) • a) = c a * c (j • a) := by
      intro j
      have h := hmul a (j • a)
      have e : det2 a (j • a) = 0 := by
        simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
      rw [e, ph_zero, one_mul] at h
      rw [h, add_smul, one_smul, add_comm]
    induction k using Int.induction_on with
    | zero => rw [zero_smul, zpow_zero, hc0]
    | succ j ih => rw [step, ih, zpow_add₀ h0, zpow_one, mul_comm]
    | pred j ih =>
      have h := step (-(j : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      rw [zpow_sub₀ h0, zpow_one, eq_div_iff h0, h, mul_comm]
  set θ0 := Complex.arg (c ![1, 0]) with hθ0
  set θ1 := Complex.arg (c ![0, 1]) with hθ1
  have hexp : ∀ m, Complex.exp (Complex.arg (c m) * Complex.I) = c m := by
    intro m
    have h := Complex.norm_mul_exp_arg_mul_I (c m)
    rwa [hcn, Complex.ofReal_one, one_mul] at h
  set x0 : ℂ := ρ * (((-θ1 / (2 * π) : ℝ) : ℂ) + ((θ0 / (2 * π) : ℝ) : ℂ) * Complex.I) with hx0
  have hx0w : conj ρ * x0 = ((-θ1 / (2 * π) : ℝ) : ℂ) + ((θ0 / (2 * π) : ℝ) : ℂ) * Complex.I := by
    rw [hx0, ← mul_assoc, hρρ, one_mul]
  have hph1 : ∀ x : ℤ, ph 1 x = (-1 : ℂ) ^ x := by
    intro x
    rw [← AuxB.exp_pi_int]
    unfold ph
    simp
  have hcval : ∀ m, c m = (-1 : ℂ) ^ (m 0 * m 1) *
      Complex.exp (2 * π * Complex.I * (crs (T.ak (K m)) x0 : ℂ)) := by
    intro m
    have hm2 : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by
      funext i; fin_cases i <;> simp
    have h1 := hmul (m 0 • ![1, 0]) (m 1 • ![0, 1])
    have e : det2 (m 0 • ![1, 0]) (m 1 • ![0, 1]) = m 0 * m 1 := by
      simp [det2]
    rw [e, ← hm2, hpow, hpow, hph1] at h1
    have h2 : c m = (-1 : ℂ) ^ (m 0 * m 1) * (c ![1, 0] ^ m 0 * c ![0, 1] ^ m 1) := by
      rw [h1, ← mul_assoc, ← mul_zpow]
      norm_num
    have h3 : crs (T.ak (K m)) x0 = ((m 0 : ℝ) * θ0 + (m 1 : ℝ) * θ1) / (2 * π) := by
      rw [hcrs, hx0w]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h2, h3, ← hexp ![1, 0], ← hexp ![0, 1], ← hθ0, ← hθ1, ← Complex.exp_int_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 2
    have := Real.pi_ne_zero
    push_cast
    field_simp
  -- the reindexing of the square series
  set σ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun m => ![m 1, -m 0]
      invFun := fun j => ![-j 1, j 0]
      left_inv := fun m => by funext i; fin_cases i <;> simp
      right_inv := fun j => by funext i; fin_cases i <;> simp } with hσ
  have hz : ∀ z : ℂ, ∃ s t : ℝ, z = (s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1 := fun z => T.coords z
  have series : ∀ {p : T.Phase} (u : Sp p) (z : ℂ), ((‖u.fn z‖ ^ 2 : ℝ) : ℂ) =
      ∑' k : Fin 2 → ℤ, (Real.exp (-(π * sk T k) / 2) : ℂ) * A u k *
        Complex.exp (-(2 * π * Complex.I * (crs (T.ak k) z : ℂ))) := by
    intro p u z
    obtain ⟨s, t, rfl⟩ := hz z
    have h := (Gd_fourier u s t).tsum_eq
    show Gd u s t = _
    rw [← h, ← knEquiv.tsum_eq]
    refine tsum_congr (fun n' => ?_)
    rw [coef2_Gd]
    congr 2
    rw [crs_ak_point]
    simp only [knEquiv, Equiv.coe_fn_mk, kn, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  have reindex : ∀ {p : T.Phase} (u : Sp p) (z : ℂ), (∀ k, A u₁ k = 0 → A u k = 0) →
      ((‖u.fn z‖ ^ 2 : ℝ) : ℂ) = ∑' m : Fin 2 → ℤ,
        (Real.exp (-(π * sk T (K m)) / 2) : ℂ) * A u (K m) *
          Complex.exp (-(2 * π * Complex.I * (crs (T.ak (K m)) z : ℂ))) := by
    intro p u z h0
    rw [series]
    refine (hKinj.tsum_eq ?_).symm
    intro k hk
    rw [Function.mem_support] at hk
    have h1 : A u k ≠ 0 := fun h => hk (by rw [h, mul_zero, zero_mul])
    obtain ⟨m, hm'⟩ := hsupp k (fun h => h1 (h0 k h))
    exact ⟨m, hm'⟩
  have term : ∀ (z : ℂ) (m : Fin 2 → ℤ),
      (Real.exp (-(π * sk T (K m)) / 2) : ℂ) * A u₁ (K m) *
        Complex.exp (-(2 * π * Complex.I * (crs (T.ak (K m)) z : ℂ))) =
      (n : ℂ) * sqTerm (conj ρ * (z - x0)) (σ m) := by
    intro z m
    have hσ0 : σ m 0 = m 1 := rfl
    have hσ1' : σ m 1 = -m 0 := rfl
    have e1 : (-1 : ℂ) ^ (σ m 0 * σ m 1) = (-1 : ℂ) ^ (m 0 * m 1) := by
      rw [hσ0, hσ1', show m 1 * -m 0 = -(m 0 * m 1) by ring, zpow_neg, ← inv_zpow, inv_neg_one]
    have e2 : Real.exp (-π * (((σ m 0 : ℤ) : ℝ) ^ 2 + ((σ m 1 : ℤ) : ℝ) ^ 2) / 2) =
        Real.exp (-(π * sk T (K m)) / 2) := by
      rw [hσ0, hσ1', hsk]; push_cast; ring_nf
    have e3 : Complex.exp (2 * π * Complex.I * (((σ m 0 : ℤ) : ℝ) * (conj ρ * (z - x0)).re
          + ((σ m 1 : ℤ) : ℝ) * (conj ρ * (z - x0)).im : ℝ)) =
        Complex.exp (2 * π * Complex.I * (crs (T.ak (K m)) x0 : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * (crs (T.ak (K m)) z : ℂ))) := by
      rw [← Complex.exp_add, hσ0, hσ1', hcrs, hcrs, mul_sub, Complex.sub_re, Complex.sub_im]
      congr 1
      push_cast; ring
    unfold sqTerm
    rw [e1, e2, e3, hcA, hcval]
    ring
  have dens1 : ∀ z, ‖u₁.fn z‖ ^ 2 = n * sqDensity (conj ρ * (z - x0)) := by
    intro z
    have h := reindex u₁ z (fun k h => h)
    rw [tsum_congr (term z), tsum_mul_left, σ.tsum_eq (sqTerm (conj ρ * (z - x0))),
      tsum_sqTerm_real, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    exact h
  have dens2 : ∀ z, ‖u₂.fn z‖ ^ 2 =
      n * sqDensity (conj ρ * (z - x0) - (1 + Complex.I) / 2) := by
    intro z
    have h0 : ∀ k, A u₁ k = 0 → A u₂ k = 0 := by
      intro k hk
      have h := hf.norm_eq k
      rw [hk, norm_zero] at h
      exact norm_eq_zero.mp h.symm
    have h := reindex u₂ z h0
    have term2 : ∀ m : Fin 2 → ℤ,
        (Real.exp (-(π * sk T (K m)) / 2) : ℂ) * A u₂ (K m) *
          Complex.exp (-(2 * π * Complex.I * (crs (T.ak (K m)) z : ℂ))) =
        (n : ℂ) * sqTerm (conj ρ * (z - x0) - (1 + Complex.I) / 2) (σ m) := by
      intro m
      have hne : A u₁ (K m) ≠ 0 := by
        rw [hcA]
        refine mul_ne_zero hnC (fun h => ?_)
        have := hcn m
        rw [h, norm_zero] at this; exact zero_ne_one this
      obtain ⟨k, hk, hA2⟩ := hf.support (K m) hne
      have hsign : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (m 0 + m 1) := by
        have h1 : (k : ℤ) = m 0 ^ 2 + m 1 ^ 2 := by
          rw [hsk] at hk
          exact_mod_cast hk.symm
        have h2 : (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ (m 0 + m 1) := by
          have h3 : Even ((k : ℤ) - (m 0 + m 1)) := by
            rw [h1, show m 0 ^ 2 + m 1 ^ 2 - (m 0 + m 1) =
              m 0 * (m 0 - 1) + m 1 * (m 1 - 1) by ring]
            exact (Int.even_mul_pred_self _).add (Int.even_mul_pred_self _)
          have h4 : (k : ℤ) = ((k : ℤ) - (m 0 + m 1)) + (m 0 + m 1) := by ring
          rw [h4, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), h3.neg_one_zpow, one_mul]
        simpa using h2
      have hhalf : sqTerm (conj ρ * (z - x0) - (1 + Complex.I) / 2) (σ m) =
          (-1 : ℂ) ^ (m 0 + m 1) * sqTerm (conj ρ * (z - x0)) (σ m) := by
        have hσ0 : σ m 0 = m 1 := rfl
        have hσ1' : σ m 1 = -m 0 := rfl
        unfold sqTerm
        set y := conj ρ * (z - x0) with hy
        have hre : (y - (1 + Complex.I) / 2).re = y.re - 1 / 2 := by simp
        have him : (y - (1 + Complex.I) / 2).im = y.im - 1 / 2 := by simp
        have e : Complex.exp (2 * π * Complex.I * (((σ m 0 : ℤ) : ℝ) *
              (y - (1 + Complex.I) / 2).re + ((σ m 1 : ℤ) : ℝ) *
              (y - (1 + Complex.I) / 2).im : ℝ)) =
            (-1 : ℂ) ^ (m 0 + m 1) * Complex.exp (2 * π * Complex.I *
              (((σ m 0 : ℤ) : ℝ) * y.re + ((σ m 1 : ℤ) : ℝ) * y.im : ℝ)) := by
          have h1 : (-1 : ℂ) ^ (m 0 + m 1) =
              Complex.exp ((π * Complex.I) * ((m 0 - m 1 : ℤ) : ℂ)) := by
            rw [AuxB.exp_pi_int, show m 0 + m 1 = (m 0 - m 1) + 2 * m 1 by ring,
              zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), (even_two_mul (m 1)).neg_one_zpow, mul_one]
          rw [h1, ← Complex.exp_add, hre, him, hσ0, hσ1']
          congr 1
          push_cast; ring
        rw [e]; ring
      rw [hhalf, hA2, hsign]
      linear_combination ((-1 : ℂ) ^ (m 0 + m 1)) * term z m
    rw [tsum_congr term2, tsum_mul_left,
      σ.tsum_eq (sqTerm (conj ρ * (z - x0) - (1 + Complex.I) / 2)), tsum_sqTerm_real,
      ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    exact h
  have hdiv : ∀ (y : ℂ) (d : ℝ), ‖y‖ ^ 2 = n * d → ‖y / (Real.sqrt n : ℂ)‖ ^ 2 = d := by
    intro y d h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hn.le, h, mul_div_cancel_left₀ _ hn.ne']
  refine ⟨ρ, x0, hρ1, fun k => ?_, fun z => hdiv _ _ (dens1 z), fun z => hdiv _ _ (dens2 z)⟩
  obtain ⟨m, hm'⟩ := hcentral k
  refine ⟨m, ?_⟩
  have h := hK m
  rwa [hm', ak_smul_N] at h

/-! ### The converse -/

/-- Uniqueness of Fourier coefficients on the unit square. -/
lemma coef2_series {ι : Type*} [Countable ι] [DecidableEq ι] (G : ℝ → ℝ → ℂ) (c : ι → ℂ)
    (f : ι → ℤ × ℤ) (hf : Function.Injective f) (hc : Summable (fun i => ‖c i‖))
    (hG : ∀ s t : ℝ, G s t =
      ∑' i, c i * Complex.exp (2 * π * Complex.I * ((f i).1 * s + (f i).2 * t)))
    (n : ℤ × ℤ) :
    coef2 G n = ∑' i, if f i = n then c i else 0 := by
  set F : ι → ℝ × ℝ → ℂ := fun i q => c i *
    Complex.exp (2 * π * Complex.I * (((f i).1 - n.1 : ℤ) * q.1 + ((f i).2 - n.2 : ℤ) * q.2))
    with hF
  have hFc : ∀ i, Continuous (F i) := fun i => by simp only [hF]; fun_prop
  have hFn : ∀ i q, ‖F i q‖ = ‖c i‖ := by
    intro i q
    have h := norm_cexp_two_pi ((((f i).1 - n.1 : ℤ) : ℝ) * q.1 + (((f i).2 - n.2 : ℤ) : ℝ) * q.2)
    push_cast at h
    simp only [hF]
    push_cast
    rw [norm_mul, h, mul_one]
  have hsum : Summable (fun i => ∫ q, ‖F i q‖ ∂mu01) := by
    have h : ∀ i, ∫ q, ‖F i q‖ ∂mu01 = mu01.real univ * ‖c i‖ := by
      intro i
      simp only [hFn, MeasureTheory.integral_const, smul_eq_mul]
    simp_rw [h]
    exact hc.mul_left _
  have h1 := hasSum_integral_of_summable_integral_norm
    (fun i => integrable_mu01 (hFc i)) hsum
  have h2 : ∫ q, ∑' i, F i q ∂mu01 = coef2 G n := by
    have hsF : ∀ s t : ℝ, Summable (fun i => c i *
        Complex.exp (2 * π * Complex.I * ((f i).1 * s + (f i).2 * t))) := by
      intro s t
      refine Summable.of_norm (hc.congr (fun i => ?_))
      have h := norm_cexp_two_pi (((f i).1 : ℝ) * s + ((f i).2 : ℝ) * t)
      push_cast at h
      rw [norm_mul, h, mul_one]
    have h3 : ∀ q : ℝ × ℝ, ∑' i, F i q =
        G q.1 q.2 * Complex.exp (-(2 * π * Complex.I * (n.1 * q.1 + n.2 * q.2))) := by
      intro q
      rw [hG, ← tsum_mul_right]
      refine tsum_congr (fun i => ?_)
      simp only [hF]
      rw [mul_assoc (c i), ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcont : Continuous (fun q : ℝ × ℝ => ∑' i, F i q) :=
      continuous_tsum hFc hc (fun i q => (hFn i q).le)
    unfold coef2
    rw [integral_congr_ae (Eventually.of_forall h3)]
    refine (iter_eq_mu (F := fun s t => G s t *
      Complex.exp (-(2 * π * Complex.I * (n.1 * s + n.2 * t)))) ?_).symm
    have e : (Function.uncurry fun s t : ℝ => G s t *
        Complex.exp (-(2 * π * Complex.I * (n.1 * s + n.2 * t)))) = fun q => ∑' i, F i q := by
      funext q
      exact (h3 q).symm
    rw [e]; exact hcont
  rw [h2] at h1
  rw [← h1.tsum_eq]
  refine tsum_congr (fun i => ?_)
  have orth : ∀ a b : ℤ, ∫ q : ℝ × ℝ, Complex.exp (2 * π * Complex.I * (a * q.1 + b * q.2)) ∂mu01
      = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b
    have one : ∀ a : ℤ, ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * a * x)
        = if a = 0 then 1 else 0 := by
      intro a
      split
      · rename_i h; simp [h]
      · rename_i h
        have hc0 : (2 * π * Complex.I * a : ℂ) ≠ 0 :=
          mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast h)
        rw [integral_exp_mul_complex hc0]
        rw [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          show (2 * π * Complex.I * a : ℂ) = (a : ℂ) * (2 * π * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    rw [← iter_eq_mu (F := fun s t => Complex.exp (2 * π * Complex.I * (a * s + b * t)))
      (by fun_prop)]
    have e : ∀ s t : ℝ, Complex.exp (2 * π * Complex.I * (a * s + b * t)) =
        Complex.exp (2 * π * Complex.I * a * s) * Complex.exp (2 * π * Complex.I * b * t) := by
      intro s t
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, one]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  simp only [hF]
  rw [MeasureTheory.integral_const_mul, orth]
  have e : ((f i).1 - n.1 = 0 ∧ (f i).2 - n.2 = 0) ↔ f i = n := by
    rw [sub_eq_zero, sub_eq_zero, Prod.ext_iff]
  by_cases h : f i = n
  · rw [if_pos (e.mpr h), if_pos h, mul_one]
  · rw [if_neg (mt e.mp h), if_neg h, mul_zero]

/-- A square pair has the reference energy. -/
lemma energy_of_square (α : ℝ) (u₁ : Sp p₁) (u₂ : Sp p₂) {n : ℝ} (hn : 0 < n)
    (h : IsSquarePair T.ω (fun z => u₁.fn z / (Real.sqrt n : ℂ))
      (fun z => u₂.fn z / (Real.sqrt n : ℂ))) :
    energyA α T.ω u₁.fn u₂.fn = eSqA α * n ^ 2 := by
  obtain ⟨ρ, x0, hρ1, hlat, h1, h2⟩ := h
  have hρρ : conj ρ * ρ = 1 := by
    rw [mul_comm, Complex.mul_conj', hρ1]; simp
  have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hρ1; exact zero_ne_one hρ1
  have hdiv : ∀ (y : ℂ) (d : ℝ), ‖y / (Real.sqrt n : ℂ)‖ ^ 2 = d → ‖y‖ ^ 2 = n * d := by
    intro y d h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hn.le, div_eq_iff hn.ne'] at h
    rw [h, mul_comm]
  -- the dual vectors `ρ i (j₀ + j₁ i)`
  have hex : ∀ j : Fin 2 → ℤ, ∃ k, T.ak k = ρ * Complex.I * ((j 0 : ℂ) + (j 1 : ℂ) * Complex.I) := by
    intro j
    obtain ⟨M0, hM0⟩ := hlat ![1, 0]
    obtain ⟨M1, hM1⟩ := hlat ![0, 1]
    have e0 : T.ω 0 = ρ * ((M0 0 : ℂ) + (M0 1 : ℂ) * Complex.I) := by
      rw [← hM0]; simp [clat]
    have e1 : T.ω 1 = ρ * ((M1 0 : ℂ) + (M1 1 : ℂ) * Complex.I) := by
      rw [← hM1]; simp [clat]
    have hdet : (M0 0 : ℝ) * M1 1 - M0 1 * M1 0 = T.N := by
      rw [← T.area, e0, e1]
      unfold crs
      rw [map_mul, mul_mul_mul_comm, hρρ, one_mul]
      simp [Complex.mul_im]
      ring
    have hdetZ : M0 0 * M1 1 - M0 1 * M1 0 = (T.N : ℤ) := by exact_mod_cast hdet
    set g : Fin 2 → ℤ := ![-j 1, j 0] with hg
    refine ⟨![g 0 * M1 1 - g 1 * M1 0, g 1 * M0 0 - g 0 * M0 1], ?_⟩
    have hrhs : ρ * Complex.I * ((j 0 : ℂ) + (j 1 : ℂ) * Complex.I) =
        ρ * ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) := by
      simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination (ρ * (j 1 : ℂ)) * Complex.I_mul_I
    rw [hrhs, ak, div_eq_iff T.N_ne]
    have hN : (T.N : ℂ) = (M0 0 : ℂ) * M1 1 - (M0 1 : ℂ) * M1 0 := by exact_mod_cast hdetZ.symm
    unfold lat clat
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hN, e0, e1]
    push_cast
    ring
  choose K hK using hex
  have hKinj : Function.Injective K := by
    intro a b h
    have h3 := congrArg T.ak h
    rw [hK, hK] at h3
    have h4 := mul_left_cancel₀ (mul_ne_zero hρ0 Complex.I_ne_zero) h3
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    simp at h5 h6
    funext i; fin_cases i
    exacts [h5, h6]
  have hsk : ∀ j, sk T (K j) = (j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2 := by
    intro j
    rw [sk, hK, norm_mul, norm_mul, hρ1, Complex.norm_I, one_mul, one_mul, Complex.sq_norm,
      Complex.normSq_apply]
    simp; ring
  have hcrs : ∀ (j : Fin 2 → ℤ) (z : ℂ), -crs (T.ak (K j)) z =
      (j 0 : ℝ) * (conj ρ * z).re + (j 1 : ℝ) * (conj ρ * z).im := by
    intro j z
    rw [hK]
    unfold crs
    simp only [map_mul, map_add, map_intCast, Complex.conj_I]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  set F : (Fin 2 → ℤ) → ℤ × ℤ := fun j => knEquiv.symm (K j) with hF
  have hFinj : Function.Injective F := knEquiv.symm.injective.comp hKinj
  have hwave : ∀ (j : Fin 2 → ℤ) (s t : ℝ),
      (j 0 : ℝ) * (conj ρ * ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)).re
        + (j 1 : ℝ) * (conj ρ * ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)).im
      = (F j).1 * s + (F j).2 * t := by
    intro j s t
    rw [← hcrs, crs_ak_point]
    simp only [hF, knEquiv, Equiv.coe_fn_symm_mk]
    push_cast; ring
  -- amplitudes from a density
  have amps : ∀ {p : T.Phase} (u : Sp p) (y : ℂ),
      (∀ z, ‖u.fn z‖ ^ 2 = n * sqDensity (conj ρ * z - y)) →
      (∀ j, A u (K j) = (Real.exp (π * sk T (K j) / 2) : ℂ) * (n * sqTerm (-y) j)) ∧
      (∀ k, k ∉ Set.range K → A u k = 0) := by
    intro p u y hu
    have hG : ∀ s t : ℝ, Gd u s t = ∑' j, ((n : ℂ) * sqTerm (-y) j) *
        Complex.exp (2 * π * Complex.I * ((F j).1 * s + (F j).2 * t)) := by
      intro s t
      unfold Gd
      rw [hu, Complex.ofReal_mul, ← tsum_sqTerm_real, ← tsum_mul_left]
      refine tsum_congr (fun j => ?_)
      unfold sqTerm
      set z := (s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1 with hz
      have e : Complex.exp (2 * π * Complex.I * ((j 0 : ℝ) * (conj ρ * z - y).re
            + (j 1 : ℝ) * (conj ρ * z - y).im : ℝ)) =
          Complex.exp (2 * π * Complex.I * ((j 0 : ℝ) * (-y).re + (j 1 : ℝ) * (-y).im : ℝ)) *
            Complex.exp (2 * π * Complex.I * ((F j).1 * s + (F j).2 * t)) := by
        rw [← Complex.exp_add]
        congr 1
        have h := hwave j s t
        rw [← hz] at h
        have h' : (((j 0 : ℝ) * (conj ρ * z).re + (j 1 : ℝ) * (conj ρ * z).im : ℝ) : ℂ)
            = ((F j).1 : ℂ) * s + ((F j).2 : ℂ) * t := by
          rw [h]; push_cast; ring
        rw [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
        push_cast at h' ⊢
        linear_combination (2 * π * Complex.I) * h'
      rw [e]; ring
    have hc : Summable (fun j => ‖(n : ℂ) * sqTerm (-y) j‖) := by
      refine (summable_half_int.mul_left ‖(n : ℂ)‖).congr (fun j => ?_)
      rw [norm_mul, norm_sqTerm]
    have key := coef2_series (Gd u) (fun j => (n : ℂ) * sqTerm (-y) j) F hFinj hc hG
    have hA : ∀ k, A u k = (Real.exp (π * sk T k / 2) : ℂ) * coef2 (Gd u) (knEquiv.symm k) := by
      intro k
      have h := coef2_Gd u (knEquiv.symm k)
      have e : kn (knEquiv.symm k) = k := knEquiv.apply_symm_apply k
      rw [e] at h
      rw [h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show π * sk T k / 2 + -(π * sk T k) / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one,
        one_mul]
    constructor
    · intro j
      rw [hA, key, tsum_eq_single j]
      · rw [if_pos rfl]
      · intro i hi
        exact if_neg (fun h => hi (hFinj h))
    · intro k hk
      rw [hA, key]
      have : ∀ j, (if F j = knEquiv.symm k then (n : ℂ) * sqTerm (-y) j else 0) = 0 := by
        intro j
        refine if_neg (fun h => hk ⟨j, knEquiv.symm.injective h⟩)
      rw [tsum_congr this, tsum_zero, mul_zero]
  have d1 : ∀ z, ‖u₁.fn z‖ ^ 2 = n * sqDensity (conj ρ * z - conj ρ * x0) := by
    intro z; rw [← mul_sub]; exact hdiv _ _ (h1 z)
  have d2 : ∀ z, ‖u₂.fn z‖ ^ 2 =
      n * sqDensity (conj ρ * z - (conj ρ * x0 + (1 + Complex.I) / 2)) := by
    intro z; rw [← sub_sub, ← mul_sub]; exact hdiv _ _ (h2 z)
  obtain ⟨a1, z1⟩ := amps u₁ _ d1
  obtain ⟨a2, z2⟩ := amps u₂ _ d2
  have hshift : ∀ j : Fin 2 → ℤ, sqTerm (-(conj ρ * x0 + (1 + Complex.I) / 2)) j =
      (-1 : ℂ) ^ (j 0 + j 1) * sqTerm (-(conj ρ * x0)) j := by
    intro j
    unfold sqTerm
    have e : Complex.exp (2 * π * Complex.I * ((j 0 : ℝ) *
          (-(conj ρ * x0 + (1 + Complex.I) / 2)).re + (j 1 : ℝ) *
          (-(conj ρ * x0 + (1 + Complex.I) / 2)).im : ℝ)) =
        (-1 : ℂ) ^ (j 0 + j 1) * Complex.exp (2 * π * Complex.I *
          ((j 0 : ℝ) * (-(conj ρ * x0)).re + (j 1 : ℝ) * (-(conj ρ * x0)).im : ℝ)) := by
      have h3 : (-1 : ℂ) ^ (j 0 + j 1) =
          Complex.exp ((π * Complex.I) * ((-(j 0) - j 1 : ℤ) : ℂ)) := by
        have h5 : (-1 : ℂ) ^ (-(j 0) - j 1) = (-1 : ℂ) ^ (j 0 + j 1) := by
          have h6 : -(j 0) - j 1 = (j 0 + j 1) + 2 * (-(j 0) - j 1) := by ring
          conv_lhs => rw [h6]
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) (j 0 + j 1) (2 * (-(j 0) - j 1)),
            (even_two_mul _).neg_one_zpow, mul_one]
        rw [AuxB.exp_pi_int, h5]
      have hre : (-(conj ρ * x0 + (1 + Complex.I) / 2)).re = (-(conj ρ * x0)).re - 1 / 2 := by
        simp; ring
      have him : (-(conj ρ * x0 + (1 + Complex.I) / 2)).im = (-(conj ρ * x0)).im - 1 / 2 := by
        simp; ring
      rw [h3, ← Complex.exp_add, hre, him]
      congr 1
      push_cast; ring
    rw [e]; ring
  have hmod : ∀ j, w T (K j) * (‖A u₁ (K j)‖ ^ 2 + ‖A u₂ (K j)‖ ^ 2
      + 2 * α * (PA u₁ u₂ (K j)).re) =
      n ^ 2 * (wz j * (2 + 2 * α * (-1 : ℝ) ^ (j 0 + j 1))) := by
    intro j
    have hn1 : ‖A u₁ (K j)‖ = n := by
      rw [a1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_sqTerm,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hn.le, mul_left_comm,
        ← Real.exp_add, hsk,
        show π * ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2) / 2 +
          -π * ((j 0 : ℝ) ^ 2 + (j 1 : ℝ) ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]
    have e2 : A u₂ (K j) = (-1 : ℂ) ^ (j 0 + j 1) * A u₁ (K j) := by
      rw [a1, a2, hshift]; ring
    have hsgn : ‖(-1 : ℂ) ^ (j 0 + j 1)‖ = 1 := by
      rw [norm_zpow, norm_neg, norm_one, one_zpow]
    have hn2 : ‖A u₂ (K j)‖ = n := by rw [e2, norm_mul, hsgn, one_mul, hn1]
    have hre : (PA u₁ u₂ (K j)).re = (-1 : ℝ) ^ (j 0 + j 1) * n ^ 2 := by
      have e3 : PA u₁ u₂ (K j) = (((-1 : ℝ) ^ (j 0 + j 1) * n ^ 2 : ℝ) : ℂ) := by
        unfold PA
        rw [e2, map_mul, map_zpow₀, map_neg, map_one, mul_left_comm, Complex.mul_conj', hn1]
        push_cast; rfl
      rw [e3, Complex.ofReal_re]
    have hw : w T (K j) = wz j := by
      unfold w wz; rw [hsk, neg_mul]
    rw [hn1, hn2, hre, hw]; ring
  have h3 := energy_modes α u₁ u₂
  have h4 : ∑' k, w T k * (‖A u₁ k‖ ^ 2 + ‖A u₂ k‖ ^ 2 + 2 * α * (PA u₁ u₂ k).re)
      = ∑' j, w T (K j) * (‖A u₁ (K j)‖ ^ 2 + ‖A u₂ (K j)‖ ^ 2
          + 2 * α * (PA u₁ u₂ (K j)).re) := by
    refine (hKinj.tsum_eq ?_).symm
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hr
    apply hk
    have e : PA u₁ u₂ k = 0 := by unfold PA; rw [z1 k hr, zero_mul]
    rw [z1 k hr, z2 k hr, e]
    simp
  rw [← h3.tsum_eq, h4, tsum_congr hmod, tsum_mul_left, mul_comm]
  rfl

end Torus

/-! ### Orientation of the lattice -/

open Torus

lemma exists_torus (ω : Module.Basis (Fin 2) ℝ ℂ) (N : ℕ) (h : carea ω = N) :
    ∃ T : Torus, T.N = N ∧ (∀ F : ℂ → ℝ, Continuous F → cellAvg T.ω F = cellAvg ω F) ∧
      (∀ u, QuasiPeriodic ω u → QuasiPeriodic T.ω u) ∧
      (∀ u₁ u₂, IsSquarePair T.ω u₁ u₂ ↔ IsSquarePair ω u₁ u₂) := by
  have hne : crs (ω 0) (ω 1) ≠ 0 := by
    have h1 := cellArea_pos (ω.map toPlane.toLinearEquiv)
    have h2 : cellArea (ω.map toPlane.toLinearEquiv) = |crs (ω 0) (ω 1)| := by
      have e : cellArea (ω.map toPlane.toLinearEquiv) =
          |wedge (toPlane (ω 0)) (toPlane (ω 1))| := rfl
      rw [e, toPlane_apply, toPlane_apply]
      simp [wedge, crs, Complex.mul_im, sub_eq_add_neg]
    rw [h2] at h1
    exact abs_pos.mp h1
  have habs : |crs (ω 0) (ω 1)| = N := h
  have hN : 0 < N := by
    have := abs_pos.mpr hne
    rw [habs] at this
    exact_mod_cast this
  rcases abs_cases (crs (ω 0) (ω 1)) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨⟨ω, N, hN, by rw [← h1, habs]⟩, rfl, fun _ _ => rfl, fun _ h => h,
      fun _ _ => Iff.rfl⟩
  · set ω' := ω.reindex (Equiv.swap (0 : Fin 2) 1) with hω'
    have e0 : ω' 0 = ω 1 := by simp [hω', Module.Basis.reindex_apply]
    have e1 : ω' 1 = ω 0 := by simp [hω', Module.Basis.reindex_apply]
    have harea : crs (ω' 0) (ω' 1) = N := by
      rw [e0, e1, crs_antisymm, ← h1, habs]
    have hclat : ∀ k : Fin 2 → ℤ, clat ω' k = clat ω ![k 1, k 0] := by
      intro k
      simp [clat, e0, e1, add_comm]
    have hclat' : ∀ k : Fin 2 → ℤ, clat ω k = clat ω' ![k 1, k 0] := by
      intro k
      simp [clat, e0, e1, add_comm]
    refine ⟨⟨ω', N, hN, harea⟩, rfl, fun F hF => ?_, fun u h k => ?_, fun u₁ u₂ => ?_⟩
    · show cellAvg ω' F = cellAvg ω F
      apply Complex.ofReal_injective
      have hc : Continuous (Function.uncurry (fun s t : ℝ =>
          ((F ((s : ℂ) * ω 0 + (t : ℂ) * ω 1) : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp (hF.comp (by fun_prop))
      have h2 := swap01 hc
      unfold cellAvg
      simp only [e0, e1, ← intervalIntegral.integral_ofReal]
      rw [h2]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [add_comm]
    · show ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z, magTrans (clat ω' k) u z = χ * u z
      rw [hclat]
      exact h _
    · constructor
      · rintro ⟨ρ, x0, hr, hl, ha, hb⟩
        refine ⟨ρ, x0, hr, fun k => ?_, ha, hb⟩
        rw [hclat']
        exact hl _
      · rintro ⟨ρ, x0, hr, hl, ha, hb⟩
        refine ⟨ρ, x0, hr, fun k => ?_, ha, hb⟩
        show ∃ m : Fin 2 → ℤ, clat ω' k = _
        rw [hclat]
        exact hl _

/-! ### Theorems 1A and A -/

/-- **Theorem A for arbitrary masses** on `α ∈ [α₀, α₁]`, from auxiliary functions at the two endpoints. -/
theorem theoremAUnequal_of_aux {α₀ α₁ α : ℝ} (A0 : AuxA α₀) (A1 : AuxA α₁)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : α = (1 - θ) * α₀ + θ * α₁) :
    TheoremAUnequal α ((1 - θ) * (lpA α₀ A0.φ A0.M 0 / 2) + θ * (lpA α₁ A1.φ A1.M 0 / 2)) := by
  set κ0 := lpA α₀ A0.φ A0.M 0 / 2 with hκ0
  set κ1 := lpA α₁ A1.φ A1.M 0 / 2 with hκ1
  have k0 : 0 < κ0 := half_pos A0.lp0_pos
  have k1 : 0 < κ1 := half_pos A1.lp0_pos
  refine ⟨?_, fun ω N hN u₁ u₂ hl1 hl2 hq1 hq2 => ?_⟩
  · rcases hθ0.lt_or_eq with h | h
    · have := mul_pos h k1
      have := mul_nonneg (sub_nonneg.mpr hθ1) k0.le
      linarith
    · rw [← h]; simpa using k0
  obtain ⟨T, -, havg, hqp, hsq⟩ := exists_torus ω N hN
  obtain ⟨p₁, m1⟩ := exists_phase (T := T) hl1 (hqp _ hq1)
  obtain ⟨p₂, m2⟩ := exists_phase (T := T) hl2 (hqp _ hq2)
  obtain ⟨κ, hκ⟩ := exists_kappa p₁ p₂
  set v₁ : Sp p₁ := Sp.mk u₁ m1 with hv1
  set v₂ : Sp p₂ := Sp.mk u₂ m2 with hv2
  have f1 : v₁.fn = u₁ := rfl
  have f2 : v₂.fn = u₂ := rfl
  have c1 : Continuous u₁ := hl1.cont
  have c2 : Continuous u₂ := hl2.cont
  intro n₁ n₂
  have n1e : n₁ = ms v₁ := (havg _ (c1.norm.pow 2)).symm
  have n2e : n₂ = ms v₂ := (havg _ (c2.norm.pow 2)).symm
  have Ee : ∀ β : ℝ, energyA β ω u₁ u₂ = energyA β T.ω v₁.fn v₂.fn := by
    intro β
    refine (havg _ ?_).symm
    exact ((c1.norm.pow 4).add (c2.norm.pow 4)).add
      ((continuous_const.mul (c1.norm.pow 2)).mul (c2.norm.pow 2))
  have affE : energyA α T.ω v₁.fn v₂.fn = (1 - θ) * energyA α₀ T.ω v₁.fn v₂.fn
      + θ * energyA α₁ T.ω v₁.fn v₂.fn := by
    rw [energy_eq, energy_eq, energy_eq, hα]; ring
  have affS : eSqA α = (1 - θ) * eSqA α₀ + θ * eSqA α₁ := by
    rw [eSqA_eq, eSqA_eq, eSqA_eq, hα]; ring
  obtain ⟨b0, c0⟩ := bound_and_contacts A0 κ hκ v₁ v₂
  obtain ⟨b1, c1'⟩ := bound_and_contacts A1 κ hκ v₁ v₂
  rw [← hκ0] at b0 c0
  rw [← hκ1] at b1 c1'
  rw [Ee, n1e, n2e]
  set s := ms v₁ + ms v₂ with hs
  set t := ms v₁ - ms v₂ with ht
  set E0 := energyA α₀ T.ω v₁.fn v₂.fn with hE0
  set E1 := energyA α₁ T.ω v₁.fn v₂.fn with hE1
  have hbound : eSqA α * s ^ 2 / 4 + ((1 - θ) * κ0 + θ * κ1) * t ^ 2
      = (1 - θ) * (eSqA α₀ * s ^ 2 / 4 + κ0 * t ^ 2)
        + θ * (eSqA α₁ * s ^ 2 / 4 + κ1 * t ^ 2) := by
    rw [affS]; ring
  have d0 := mul_le_mul_of_nonneg_left b0 (sub_nonneg.mpr hθ1)
  have d1 := mul_le_mul_of_nonneg_left b1 hθ0
  refine ⟨by rw [hbound, affE]; exact add_le_add d0 d1, fun he => ?_, ?_⟩
  · rw [hbound, affE] at he
    have key : ms v₁ = ms v₂ ∧ Forced v₁ v₂ := by
      rcases hθ1.lt_or_eq with h | h
      · have h1 : E0 = eSqA α₀ * s ^ 2 / 4 + κ0 * t ^ 2 := by
          have h2 : (1 - θ) * E0 = (1 - θ) * (eSqA α₀ * s ^ 2 / 4 + κ0 * t ^ 2) := by linarith
          exact mul_left_cancel₀ (sub_pos.mpr h).ne' h2
        exact forced_of_vanishing A0 v₁ v₂ (c0 h1)
      · have h1 : E1 = eSqA α₁ * s ^ 2 / 4 + κ1 * t ^ 2 := by
          rw [h] at he
          simpa using he
        exact forced_of_vanishing A1 v₁ v₂ (c1' h1)
    obtain ⟨hm, hf⟩ := key
    refine ⟨hm, ?_⟩
    rcases (ms_nonneg v₁).lt_or_eq with h | h
    · exact Or.inr ((hsq _ _).mp (densities v₁ v₂ hf h rfl))
    · exact Or.inl h.symm
  · rintro ⟨hm, h⟩
    have ht0 : t = 0 := by rw [ht, hm, sub_self]
    have hs2 : s = 2 * ms v₁ := by rw [hs, ← hm, two_mul]
    rw [ht0, zero_pow two_ne_zero, mul_zero, add_zero, hs2]
    have hgoal : eSqA α * (2 * ms v₁) ^ 2 / 4 = eSqA α * ms v₁ ^ 2 := by ring
    rw [hgoal]
    rcases (ms_nonneg v₁).lt_or_eq with hp | hp
    · rcases h with h | h
      · exact absurd h hp.ne'
      · exact energy_of_square α v₁ v₂ hp ((hsq _ _).mpr h)
    · have z : ∀ {p : T.Phase} (v : Sp p), ms v = 0 → ∀ z, v.fn z = 0 := by
        intro p v hv z
        have h1 : v = 0 := by
          have h2 : ‖v‖ ^ 2 = 0 := by rw [norm_sq_eq_mass, hv]
          exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
        rw [h1]; rfl
      have z1 := z v₁ hp.symm
      have z2 := z v₂ (hm ▸ hp.symm)
      have e0 : energyA α T.ω v₁.fn v₂.fn = 0 := by
        unfold energyA cellAvg
        simp [z1, z2]
      rw [e0, ← hp]; ring

/-- **Theorem A** on `α ∈ [α₀, α₁]`, from auxiliary functions at the two endpoints. -/
theorem theoremA_of_aux {α₀ α₁ α : ℝ} (A0 : AuxA α₀) (A1 : AuxA α₁)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : α = (1 - θ) * α₀ + θ * α₁) : TheoremA α := by
  obtain ⟨-, h⟩ := theoremAUnequal_of_aux A0 A1 θ hθ0 hθ1 hα
  intro ω N hN u₁ u₂ hl1 hl2 hq1 hq2 m1 m2
  have h' := h ω N hN u₁ u₂ hl1 hl2 hq1 hq2
  simp only [m1, m2] at h'
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero,
    show eSqA α * (1 + 1) ^ 2 / 4 = eSqA α by ring] at h'
  refine ⟨h'.1, ?_⟩
  rw [h'.2]
  simp

end SQ
