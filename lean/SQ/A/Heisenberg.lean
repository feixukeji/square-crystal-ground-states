import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Trace

/-!
# Finite Heisenberg representations of level `N` on `(ℤ/N)²`

Operators `U k`, `k ∈ ℤ²`, with `U k U l = e^{πi det(k,l)/N} U (k+l)`, unitary, and scalar on
`N ℤ²`.  On a nonzero space of dimension `≤ N` the operators form an orthogonal basis of the
endomorphisms, which gives the completeness identity (C).
-/

open scoped InnerProductSpace ComplexConjugate Real

namespace SQ

/-- `det(k, l)`. -/
def det2 (k l : Fin 2 → ℤ) : ℤ := k 0 * l 1 - k 1 * l 0

/-- `e^{πi x/N}`. -/
noncomputable def ph (N : ℕ) (x : ℤ) : ℂ := Complex.exp (π * Complex.I * x / N)

lemma ph_add (N : ℕ) (x y : ℤ) : ph N (x + y) = ph N x * ph N y := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ph_zero (N : ℕ) : ph N 0 = 1 := by simp [ph]

lemma norm_ph (N : ℕ) (x : ℤ) : ‖ph N x‖ = 1 := by
  unfold ph
  have : (π * Complex.I * x / N : ℂ) = ((π * x / N : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ph_ne_zero (N : ℕ) (x : ℤ) : ph N x ≠ 0 := Complex.exp_ne_zero _

lemma ph_two_mul_eq_one {N : ℕ} (hN : 0 < N) (d : ℤ) : ph N (2 * d) = 1 ↔ (N : ℤ) ∣ d := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  unfold ph
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (d : ℂ) = N * n := by
      have h2 : (2 * π * Complex.I) * (d : ℂ) = (2 * π * Complex.I) * (N * n) := by
        have h3 := congrArg (fun z => z * (N : ℂ)) hn
        rw [div_mul_cancel₀ _ hN'] at h3
        push_cast at h3
        linear_combination h3
      exact mul_left_cancel₀ hπ h2
    exact_mod_cast h
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

structure HeisRep (N : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : (Fin 2 → ℤ) → E →ₗ[ℂ] E
  U_zero : ∀ v, U 0 v = v
  U_mul : ∀ k l v, U k (U l v) = ph N (det2 k l) • U (k + l) v
  inner_U : ∀ k v w, ⟪U k v, U k w⟫_ℂ = ⟪v, w⟫_ℂ
  central : ∀ m : Fin 2 → ℤ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, U ((N : ℤ) • m) v = c • v

/-- Representatives of `(ℤ/N)²`. -/
def boxZ {N : ℕ} (k : Fin 2 → Fin N) : Fin 2 → ℤ := fun i => ((k i).val : ℤ)

namespace HeisRep

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : HeisRep N E)

lemma norm_U (k : Fin 2 → ℤ) (v : E) : ‖R.U k v‖ = ‖v‖ := by
  have h := R.inner_U k v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖R.U k v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma U_neg_U (k : Fin 2 → ℤ) (v : E) : R.U (-k) (R.U k v) = v := by
  rw [R.U_mul]
  have : det2 (-k) k = 0 := by simp [det2]; ring
  rw [this, ph_zero, one_smul, neg_add_cancel, R.U_zero]

lemma inner_U_right (k : Fin 2 → ℤ) (v w : E) : ⟪v, R.U k w⟫_ℂ = ⟪R.U (-k) v, w⟫_ℂ := by
  rw [← R.inner_U (-k) v (R.U k w), R.U_neg_U]

lemma U_comm (k l : Fin 2 → ℤ) (v : E) :
    R.U k (R.U l v) = ph N (2 * det2 k l) • R.U l (R.U k v) := by
  rw [R.U_mul, R.U_mul l k, smul_smul, add_comm l k, ← ph_add]
  congr 2
  simp only [det2]; ring

lemma U_smul_smul (v : Fin 2 → ℤ) (a b : ℤ) (x : E) :
    R.U (a • v) (R.U (b • v) x) = R.U ((a + b) • v) x := by
  rw [R.U_mul]
  have : det2 (a • v) (b • v) = 0 := by simp [det2]; ring
  rw [this, ph_zero, one_smul, add_smul]

/-! ### Trace and completeness -/

section Complete

variable [FiniteDimensional ℂ E]

lemma trace_U_eq_zero (hN : 0 < N) {m : Fin 2 → ℤ} (l : Fin 2 → ℤ)
    (h : ¬ (N : ℤ) ∣ det2 l m) : LinearMap.trace ℂ E (R.U m) = 0 := by
  set e : E ≃ₗ[ℂ] E := LinearEquiv.ofLinear (R.U l) (R.U (-l))
    (LinearMap.ext fun v => by
      have := R.U_neg_U (-l) v
      rwa [neg_neg] at this)
    (LinearMap.ext fun v => R.U_neg_U l v) with he
  have h1 := LinearMap.trace_conj' (R.U m) e
  have h2 : e.conj (R.U m) = ph N (2 * det2 l m) • R.U m := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply, LinearMap.smul_apply]
    change R.U l (R.U m (R.U (-l) v)) = _
    rw [R.U_comm l m]
    congr 2
    have := R.U_neg_U (-l) v
    rwa [neg_neg] at this
  rw [h2, map_smul, smul_eq_mul] at h1
  by_contra h3
  have h4 : ph N (2 * det2 l m) = 1 := mul_right_cancel₀ h3 (by rw [h1, one_mul])
  exact h ((ph_two_mul_eq_one hN _).mp h4)

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)

/-- The matrix of `U k` as a vector. -/
noncomputable def matU (T : E →ₗ[ℂ] E) : EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p => ⟪b p.1, T (b p.2)⟫_ℂ)

lemma inner_matU (S T : E →ₗ[ℂ] E) :
    ⟪matU b S, matU b T⟫_ℂ = ∑ j, ⟪S (b j), T (b j)⟫_ℂ := by
  unfold matU
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← b.sum_inner_mul_inner (S (b j)) (T (b j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [RCLike.inner_apply, inner_conj_symm, mul_comm]

lemma inner_matU_U (hN : 0 < N) (k l : Fin 2 → Fin N) :
    ⟪matU b (R.U (boxZ k)), matU b (R.U (boxZ l))⟫_ℂ = if k = l then (n : ℂ) else 0 := by
  rw [inner_matU]
  split
  · rename_i h
    subst h
    have : ∀ j, ⟪R.U (boxZ k) (b j), R.U (boxZ k) (b j)⟫_ℂ = 1 := by
      intro j
      rw [R.inner_U, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      simp
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    simp
  · rename_i h
    have e : ∀ j, ⟪R.U (boxZ k) (b j), R.U (boxZ l) (b j)⟫_ℂ =
        ph N (det2 (-boxZ k) (boxZ l)) * ⟪b j, R.U (-boxZ k + boxZ l) (b j)⟫_ℂ := by
      intro j
      rw [← R.inner_U (-boxZ k) (R.U (boxZ k) (b j)) (R.U (boxZ l) (b j)), R.U_neg_U, R.U_mul,
        inner_smul_right]
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum, ← LinearMap.trace_eq_sum_inner]
    have hne : ∃ x : Fin 2 → ℤ, ¬ (N : ℤ) ∣ det2 x (-boxZ k + boxZ l) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      have hd : ¬ (N : ℤ) ∣ ((l i).val : ℤ) - (k i).val := by
        intro hd
        have h1 := (k i).isLt
        have h2 := (l i).isLt
        have h3 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
        exact hi (Fin.ext (by omega))
      fin_cases i
      · refine ⟨![0, 1], fun hx => hd ?_⟩
        have e : det2 ![0, 1] (-boxZ k + boxZ l) =
            -(((l 0).val : ℤ) - (k 0).val) := by
          simp [det2, boxZ]; ring
        rw [e, dvd_neg] at hx
        exact hx
      · refine ⟨![1, 0], fun hx => hd ?_⟩
        have e : det2 ![1, 0] (-boxZ k + boxZ l) = ((l 1).val : ℤ) - (k 1).val := by
          simp [det2, boxZ]; ring
        rw [e] at hx
        exact hx
    obtain ⟨x, hx⟩ := hne
    rw [R.trace_U_eq_zero hN x hx, mul_zero]

include R b in
/-- A nonzero representation of dimension `≤ N` has dimension exactly `N`. -/
lemma dim_eq (hN : 0 < N) (hn : 0 < n) (hle : n ≤ N) : n = N := by
  have hon : Orthonormal ℂ (fun k : Fin 2 → Fin N =>
      ((Real.sqrt n : ℂ))⁻¹ • matU b (R.U (boxZ k))) := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_smul_left, inner_smul_right, R.inner_matU_U b hN, map_inv₀, Complex.conj_ofReal]
    split
    · have h1 : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      have h2 : (Real.sqrt n : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]
        exact (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
      rw [← h1]
      field_simp
    · simp
  have h := hon.linearIndependent.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, sq] at h
  exact le_antisymm hle (Nat.mul_self_le_mul_self_iff.mp h)

end Complete

/-- **(C)**: completeness of the Heisenberg operators. -/
theorem completeness [FiniteDimensional ℂ E] (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N)
    (a b' c d : E) :
    ∑ k : Fin 2 → Fin N, ⟪a, R.U (boxZ k) b'⟫_ℂ * conj ⟪c, R.U (boxZ k) d⟫_ℂ =
      N * (⟪a, c⟫_ℂ * ⟪d, b'⟫_ℂ) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ E) with h0 | hpos
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have z : ∀ x : E, x = 0 := fun x => Subsingleton.elim x 0
    rw [z a, z c]
    simp
  set n := Module.finrank ℂ E with hn
  set b := stdOrthonormalBasis ℂ E with hb
  have hnN : n = N := R.dim_eq b hN hpos hdim
  have hn0 : (Real.sqrt n : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
  have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  set v : (Fin 2 → Fin N) → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun k => ((Real.sqrt n : ℂ))⁻¹ • matU b (R.U (boxZ k)) with hv
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [hv, inner_smul_left, inner_smul_right, R.inner_matU_U b hN, map_inv₀, Complex.conj_ofReal]
    split
    · rw [← hsq]; field_simp
    · simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    refine le_of_eq (hon.linearIndependent.span_eq_top_of_card_eq_finrank' ?_).symm
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, sq, hnN]
  set e := OrthonormalBasis.mk hon hsp with he
  -- rank one operators
  set X : E →ₗ[ℂ] E := (innerₛₗ ℂ b').smulRight a with hX
  set Y : E →ₗ[ℂ] E := (innerₛₗ ℂ d).smulRight c with hY
  have hXk : ∀ k : Fin 2 → ℤ, ⟪matU b X, matU b (R.U k)⟫_ℂ = ⟪a, R.U k b'⟫_ℂ := by
    intro k
    rw [inner_matU]
    have : ∀ j, ⟪X (b j), R.U k (b j)⟫_ℂ = ⟪R.U (-k) a, b j⟫_ℂ * ⟪b j, b'⟫_ℂ := by
      intro j
      rw [hX, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_left, inner_conj_symm,
        R.inner_U_right, mul_comm]
    rw [Finset.sum_congr rfl (fun j _ => this j), b.sum_inner_mul_inner, ← R.inner_U_right]
  have hYk : ∀ k : Fin 2 → ℤ, ⟪matU b Y, matU b (R.U k)⟫_ℂ = ⟪c, R.U k d⟫_ℂ := by
    intro k
    rw [inner_matU]
    have : ∀ j, ⟪Y (b j), R.U k (b j)⟫_ℂ = ⟪R.U (-k) c, b j⟫_ℂ * ⟪b j, d⟫_ℂ := by
      intro j
      rw [hY, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_left, inner_conj_symm,
        R.inner_U_right, mul_comm]
    rw [Finset.sum_congr rfl (fun j _ => this j), b.sum_inner_mul_inner, ← R.inner_U_right]
  have hXY : ⟪matU b X, matU b Y⟫_ℂ = ⟪a, c⟫_ℂ * ⟪d, b'⟫_ℂ := by
    rw [inner_matU]
    have : ∀ j, ⟪X (b j), Y (b j)⟫_ℂ = ⟪a, c⟫_ℂ * (⟪d, b j⟫_ℂ * ⟪b j, b'⟫_ℂ) := by
      intro j
      rw [hX, hY, LinearMap.smulRight_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
        innerₛₗ_apply_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, b.sum_inner_mul_inner]
  have h := e.sum_inner_mul_inner (matU b X) (matU b Y)
  have ek : ∀ k, e k = v k := fun k => by rw [he, OrthonormalBasis.coe_mk]
  have term : ∀ k : Fin 2 → Fin N, ⟪matU b X, e k⟫_ℂ * ⟪e k, matU b Y⟫_ℂ =
      (n : ℂ)⁻¹ * (⟪a, R.U (boxZ k) b'⟫_ℂ * conj ⟪c, R.U (boxZ k) d⟫_ℂ) := by
    intro k
    have h2 : ⟪matU b (R.U (boxZ k)), matU b Y⟫_ℂ = conj ⟪c, R.U (boxZ k) d⟫_ℂ := by
      rw [← hYk, inner_conj_symm]
    rw [ek, hv, inner_smul_right, inner_smul_left, hXk, h2, map_inv₀, Complex.conj_ofReal,
      ← hsq]
    field_simp
  rw [Finset.sum_congr rfl (fun k _ => term k), ← Finset.mul_sum, hXY] at h
  have hn1 : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have e2 : (N : ℂ) = (n : ℂ) := by exact_mod_cast hnN.symm
  rw [← h, ← mul_assoc, e2, mul_inv_cancel₀ hn1, one_mul]

/-- **(M)**: completeness applied to two representations related by an isometry. -/
theorem mixed {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (hN : 0 < N) (hdim : Module.finrank ℂ F ≤ N) {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] (R₁ : HeisRep N E₁) (R₂ : HeisRep N F) (W : E₁ → F)
    (χ : (Fin 2 → ℤ) → ℂ) (hW : ∀ x y, ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hχ : ∀ k x, R₂.U k (W x) = χ k • W (R₁.U k x)) (u₁ : E₁) (u₂ : F) :
    (N : ℂ) * (⟪u₂, W u₁⟫_ℂ * conj ⟪u₂, W u₁⟫_ℂ) =
      ∑ k : Fin 2 → Fin N, χ (boxZ k) * ⟪u₁, R₁.U (boxZ k) u₁⟫_ℂ *
        conj ⟪u₂, R₂.U (boxZ k) u₂⟫_ℂ := by
  have h := R₂.completeness hN hdim (W u₁) (W u₁) u₂ u₂
  have e : ∀ k : Fin 2 → Fin N, ⟪W u₁, R₂.U (boxZ k) (W u₁)⟫_ℂ =
      χ (boxZ k) * ⟪u₁, R₁.U (boxZ k) u₁⟫_ℂ := by
    intro k
    rw [hχ, inner_smul_right, hW]
  rw [Finset.sum_congr rfl (fun k _ => by rw [e k])] at h
  rw [h, ← inner_conj_symm (W u₁) u₂, mul_comm (conj _)]

end HeisRep

end SQ
