import SQ.A.Heisenberg
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The rigidity lemma on a torus (Lemma 5.1)

`u` is a unit vector in a representation of level `N`, `P` a symmetric biadditive form on `ℤ²`
with Gram identity `P k k P l l - (P k l)² = (det(k,l)/N)²`, and `⟨u, U_k u⟩ ≠ 0` only if
`P k k ∈ ℤ`.  Then `|⟨u, U_k u⟩|` is the indicator function of a subgroup of index `N`.

The proof uses no `p`-adic numbers and no classification of quadratic forms.
-/

open scoped InnerProductSpace ComplexConjugate Real

namespace SQ

namespace HeisRep

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : HeisRep N E)
variable (u : E)

/-- `A(k) = ⟨u, U_k u⟩`. -/
noncomputable def amp (k : Fin 2 → ℤ) : ℂ := ⟪u, R.U k u⟫_ℂ

variable {u}

lemma norm_amp_le (hu : ‖u‖ = 1) (k : Fin 2 → ℤ) : ‖R.amp u k‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [R.norm_U, hu, one_mul]

lemma amp_zero (hu : ‖u‖ = 1) : ‖R.amp u 0‖ = 1 := by
  unfold amp
  rw [R.U_zero, inner_self_eq_norm_sq_to_K, hu]
  simp

/-- Stabilising vectors: shifting by them does not change `|A|`. -/
lemma norm_amp_add_of_eigen {l : Fin 2 → ℤ} {c : ℂ} (hc : ‖c‖ = 1) (h : R.U l u = c • u)
    (k : Fin 2 → ℤ) : ‖R.amp u (k + l)‖ = ‖R.amp u k‖ := by
  have h1 : R.U k (R.U l u) = ph N (det2 k l) • R.U (k + l) u := R.U_mul k l u
  rw [h, map_smul] at h1
  have h2 := congrArg (fun v => ‖⟪u, v⟫_ℂ‖) h1
  simp only [inner_smul_right, norm_mul, hc, norm_ph, one_mul] at h2
  exact h2.symm

lemma eigen_of_norm_amp (hu : ‖u‖ = 1) {l : Fin 2 → ℤ} (h : ‖R.amp u l‖ = 1) :
    R.U l u = R.amp u l • u := by
  have h1 : ‖R.U l u - R.amp u l • u‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, R.norm_U, hu, norm_smul, h, hu, inner_smul_right]
    have h2 : R.amp u l * ⟪R.U l u, u⟫_ℂ = ((‖R.amp u l‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (R.U l u) u]
      rw [show ⟪u, R.U l u⟫_ℂ = R.amp u l from rfl, Complex.mul_conj']
      push_cast; rfl
    rw [h2, h]
    norm_num
  have h3 := pow_eq_zero_iff two_ne_zero |>.mp h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

/-- The stabiliser of `u` up to phases. -/
noncomputable def stab (hu : ‖u‖ = 1) : AddSubgroup (Fin 2 → ℤ) where
  carrier := {k | ‖R.amp u k‖ = 1}
  zero_mem' := R.amp_zero hu
  add_mem' := by
    intro k l hk hl
    have h := R.norm_amp_add_of_eigen hl (R.eigen_of_norm_amp hu hl) k
    exact h.trans hk
  neg_mem' := by
    intro k hk
    have h := R.norm_amp_add_of_eigen hk (R.eigen_of_norm_amp hu hk) (-k)
    rw [neg_add_cancel, R.amp_zero hu] at h
    exact h.symm

lemma mem_stab (hu : ‖u‖ = 1) (k : Fin 2 → ℤ) : k ∈ R.stab hu ↔ ‖R.amp u k‖ = 1 := Iff.rfl

lemma eigen_central (m : Fin 2 → ℤ) : ∃ c : ℂ, ‖c‖ = 1 ∧ R.U ((N : ℤ) • m) u = c • u := by
  obtain ⟨c, hc, h⟩ := R.central m
  exact ⟨c, hc, h u⟩

lemma central_mem_stab (hu : ‖u‖ = 1) (m : Fin 2 → ℤ) : (N : ℤ) • m ∈ R.stab hu := by
  obtain ⟨c, hc, h⟩ := R.eigen_central (u := u) m
  have := R.norm_amp_add_of_eigen hc h 0
  rw [zero_add, R.amp_zero hu] at this
  exact this

variable [FiniteDimensional ℂ E]

/-- Self-duality of `|A|²` under the symplectic Fourier transform. -/
lemma self_dual (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N) (hu : ‖u‖ = 1) (l : Fin 2 → ℤ) :
    ∑ k : Fin 2 → Fin N, ph N (2 * det2 (boxZ k) l) * ((‖R.amp u (boxZ k)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((‖R.amp u l‖ ^ 2 : ℝ) : ℂ) := by
  have h := R.completeness hN hdim (R.U l u) (R.U l u) u u
  have e1 : ∀ k : Fin 2 → ℤ, ⟪R.U l u, R.U k (R.U l u)⟫_ℂ = ph N (2 * det2 k l) * R.amp u k := by
    intro k
    rw [R.U_comm k l u, inner_smul_right, R.inner_U]
    rfl
  have e2 : ∀ k : Fin 2 → ℤ, R.amp u k * conj (R.amp u k) = ((‖R.amp u k‖ ^ 2 : ℝ) : ℂ) := by
    intro k; rw [Complex.mul_conj']; push_cast; rfl
  have e3 : ∀ k : Fin 2 → Fin N, ⟪R.U l u, R.U (boxZ k) (R.U l u)⟫_ℂ *
      conj ⟪u, R.U (boxZ k) u⟫_ℂ =
      ph N (2 * det2 (boxZ k) l) * ((‖R.amp u (boxZ k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [e1, show ⟪u, R.U (boxZ k) u⟫_ℂ = R.amp u (boxZ k) from rfl, mul_assoc, e2]
  rw [Finset.sum_congr rfl (fun k _ => e3 k)] at h
  rw [h, ← e2, ← inner_conj_symm (R.U l u) u]
  rw [show ⟪u, R.U l u⟫_ℂ = R.amp u l from rfl, mul_comm (conj _)]

lemma sum_amp_sq (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N) (hu : ‖u‖ = 1) :
    ∑ k : Fin 2 → Fin N, ‖R.amp u (boxZ k)‖ ^ 2 = N := by
  have h := R.self_dual hN hdim hu 0
  have e : ∀ k : Fin 2 → Fin N, det2 (boxZ k) 0 = 0 := fun k => by simp [det2]
  simp only [e, mul_zero, ph_zero, one_mul, R.amp_zero hu, one_pow, Complex.ofReal_one,
    mul_one] at h
  exact_mod_cast h

/-- Vectors orthogonal to every frequency of `u` under the symplectic form stabilise `u`. -/
lemma mem_stab_of_dvd (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N) (hu : ‖u‖ = 1)
    (l : Fin 2 → ℤ) (h : ∀ k : Fin 2 → ℤ, R.amp u k ≠ 0 → (N : ℤ) ∣ det2 k l) :
    l ∈ R.stab hu := by
  have h1 := R.self_dual hN hdim hu l
  have e : ∀ k : Fin 2 → Fin N,
      ph N (2 * det2 (boxZ k) l) * ((‖R.amp u (boxZ k)‖ ^ 2 : ℝ) : ℂ) =
      ((‖R.amp u (boxZ k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    by_cases h0 : R.amp u (boxZ k) = 0
    · rw [h0]; simp
    · rw [(ph_two_mul_eq_one hN _).mpr (h _ h0), one_mul]
  rw [Finset.sum_congr rfl (fun k _ => e k), ← Complex.ofReal_sum,
    R.sum_amp_sq hN hdim hu] at h1
  have h2 : (N : ℂ) * 1 = (N : ℂ) * ((‖R.amp u l‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_one, ← h1]; simp
  have h3 := mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0) h2
  have h4 : ‖R.amp u l‖ ^ 2 = 1 := by exact_mod_cast h3.symm
  rw [mem_stab]
  nlinarith [norm_nonneg (R.amp u l)]

end HeisRep

/-! ### Lattice facts -/

/-- Bases `s₀, s₁` of the subgroup `S ⊇ Nℤ²` and the order `m` with `S^⊥ = m S`. -/
lemma exists_symplectic_basis {N : ℕ} (hN : 0 < N) (S : AddSubgroup (Fin 2 → ℤ))
    (hS : ∀ v : Fin 2 → ℤ, (N : ℤ) • v ∈ S)
    (hperp : ∀ l : Fin 2 → ℤ, (∀ k ∈ S, (N : ℤ) ∣ det2 k l) → l ∈ S) :
    ∃ (s₀ s₁ : Fin 2 → ℤ) (m : ℕ) (D : ℤ), 0 < m ∧ 0 < D ∧ D * m = N ∧ det2 s₀ s₁ = D ∧
      s₀ ∈ S ∧ s₁ ∈ S ∧ (∀ k ∈ S, ∃ x y : ℤ, k = x • s₀ + y • s₁) ∧
      (∀ k : Fin 2 → ℤ, (N : ℤ) ∣ det2 ((m : ℤ) • s₀) k → (N : ℤ) ∣ det2 ((m : ℤ) • s₁) k →
        k ∈ S) := by
  set S' : Submodule ℤ (Fin 2 → ℤ) := S.toIntSubmodule with hS'
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrank : Module.finrank ℤ S' = Module.finrank ℤ (Fin 2 → ℤ) := by
    refine le_antisymm (Submodule.finrank_le S') ?_
    have hli : LinearIndependent ℤ (fun i : Fin 2 =>
        (⟨(N : ℤ) • Pi.single i 1, hS _⟩ : S')) := by
      refine LinearIndependent.of_comp S'.subtype ?_
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h := congrFun hg i
      simp only [Function.comp_apply, Submodule.subtype_apply, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
      fin_cases i <;> simp [hN.ne'] at h ⊢ <;> exact h
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨b, a, ab, hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun ℤ (Fin 2)) hrank
  -- `b` is unimodular
  set ε := det2 (b 0) (b 1) with hε
  have hunit : IsUnit ε := by
    set B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => b j i) with hB
    set C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => b.repr (Pi.single j 1) i) with hC
    have hBC : B * C = 1 := by
      ext i j
      have h := congrFun (b.sum_repr (Pi.single j 1)) i
      rw [Finset.sum_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [hB, hC, Matrix.of_apply]
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [Finset.sum_congr rfl (fun k _ => mul_comm (b k i) _), h, Pi.single_apply]
    have h := congrArg Matrix.det hBC
    rw [Matrix.det_mul, Matrix.det_one] at h
    have hdB : B.det = ε := by
      rw [Matrix.det_fin_two, hε]
      simp only [hB, Matrix.of_apply, det2]
      ring
    rw [hdB] at h
    exact IsUnit.of_mul_eq_one _ h
  have hε1 : ε = 1 ∨ ε = -1 := Int.isUnit_iff.mp hunit
  have hmemab : ∀ i, a i • b i ∈ S := fun i => by
    rw [← hab i]; exact (ab i).2
  have hane : ∀ i, a i ≠ 0 := by
    intro i hi
    have h := hab i
    rw [hi, zero_smul] at h
    exact ab.ne_zero i (Subtype.ext h)
  -- coordinates of elements of `S`
  have hcoord : ∀ k ∈ S, ∃ x y : ℤ, k = x • (a 0 • b 0) + y • (a 1 • b 1) := by
    intro k hk
    set k' : S' := ⟨k, hk⟩
    have h := congrArg (fun z : S' => (z : Fin 2 → ℤ)) (ab.sum_repr k')
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, hab] at h
    exact ⟨ab.repr k' 0, ab.repr k' 1, h.symm⟩
  have huniq : ∀ x y : ℤ, x • b 0 + y • b 1 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent ![x, y]
      (by simpa [Fin.sum_univ_two] using h)
    exact ⟨hli 0, hli 1⟩
  have hdvd : ∀ x y : ℤ, x • b 0 + y • b 1 ∈ S → a 0 ∣ x ∧ a 1 ∣ y := by
    intro x y h
    obtain ⟨p, q, hpq⟩ := hcoord _ h
    have h2 : (x - p * a 0) • b 0 + (y - q * a 1) • b 1 = 0 := by
      have e : (x - p * a 0) • b 0 + (y - q * a 1) • b 1 =
          (x • b 0 + y • b 1) - (p • (a 0 • b 0) + q • (a 1 • b 1)) := by
        simp only [sub_smul, mul_smul]; abel
      rw [e, hpq, sub_self]
    obtain ⟨h3, h4⟩ := huniq _ _ h2
    exact ⟨⟨p, by rw [mul_comm]; omega⟩, ⟨q, by rw [mul_comm]; omega⟩⟩
  have ha0N : a 0 ∣ (N : ℤ) := (hdvd N 0 (by rw [zero_smul, add_zero]; exact hS _)).1
  have ha1N : a 1 ∣ (N : ℤ) := (hdvd 0 N (by rw [zero_smul, zero_add]; exact hS _)).2
  have d00 : det2 (b 0) (b 0) = 0 := by simp only [det2]; ring
  have d11 : det2 (b 1) (b 1) = 0 := by simp only [det2]; ring
  have d10 : det2 (b 1) (b 0) = -ε := by rw [hε]; simp only [det2]; ring
  have dlin : ∀ (x y p q : ℤ) (v w : Fin 2 → ℤ), det2 (x • v + y • w) (p • v + q • w) =
      (x * q - y * p) * det2 v w := by
    intro x y p q v w
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- `a₀ a₁ ∣ N`
  obtain ⟨t, ht⟩ := ha1N
  have hprod : a 0 * a 1 ∣ (N : ℤ) := by
    have hl : t • b 0 ∈ S := by
      refine hperp _ (fun k hk => ?_)
      obtain ⟨x, y, rfl⟩ := hcoord k hk
      have e : det2 (x • (a 0 • b 0) + y • (a 1 • b 1)) (t • b 0) = (N : ℤ) * (-(y * ε)) := by
        have h1 : x • (a 0 • b 0) + y • (a 1 • b 1) = (x * a 0) • b 0 + (y * a 1) • b 1 := by
          simp only [mul_smul]
        have h2 : t • b 0 = t • b 0 + (0 : ℤ) • b 1 := by rw [zero_smul, add_zero]
        rw [h1, h2, dlin, ← hε, ht]; ring
      rw [e]
      exact dvd_mul_right _ _
    have := (hdvd t 0 (by rwa [zero_smul, add_zero])).1
    obtain ⟨s, hs⟩ := this
    refine ⟨s, ?_⟩
    rw [ht, hs]; ring
  obtain ⟨mz, hmz⟩ := hprod
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  -- positive orientation
  set D : ℤ := |a 0 * a 1| with hD
  have hD0 : 0 < D := abs_pos.mpr (mul_ne_zero (hane 0) (hane 1))
  have hmz0 : 0 < |mz| := by
    refine abs_pos.mpr (fun h => hN0 ?_)
    rw [hmz, h, mul_zero]
  have hDm : D * |mz| = N := by
    rw [hD, ← abs_mul, ← hmz, abs_of_pos hNpos]
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (a 0 * a 1 * ε) = D := by
    have h : |a 0 * a 1 * ε| = D := by
      rw [abs_mul, hD]
      rcases hε1 with h | h <;> rw [h] <;> simp
    rcases abs_cases (a 0 * a 1 * ε) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← h, h1]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← h, h1]⟩
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set s₀ := a 0 • b 0 with hs0
  set s₁ := (σ * a 1) • b 1 with hs1
  have hs1' : s₁ = σ • (a 1 • b 1) := by rw [hs1, mul_smul]
  refine ⟨s₀, s₁, mz.natAbs, D, Int.natAbs_pos.mpr (abs_pos.mp hmz0), hD0, ?_, ?_, hmemab 0,
    ?_, ?_, ?_⟩
  · rw [Int.natCast_natAbs]; exact hDm
  · rw [← hσD, hs0, hs1, hε]; simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
  · rw [hs1']; exact S.zsmul_mem (hmemab 1) σ
  · intro k hk
    obtain ⟨x, y, h⟩ := hcoord k hk
    refine ⟨x, y * σ, ?_⟩
    rw [h, hs1', smul_smul (y * σ), mul_assoc, hσσ, mul_one]
  · intro k h0 h1
    set x := b.repr k 0 with hx
    set y := b.repr k 1 with hy
    have hk : k = x • b 0 + y • b 1 := by
      have := b.sum_repr k
      rw [Fin.sum_univ_two] at this
      exact this.symm
    have hmabs : ((mz.natAbs : ℕ) : ℤ) = |mz| := Int.natCast_natAbs mz
    have hmne : |mz| ≠ 0 := hmz0.ne'
    have e0 : det2 (((mz.natAbs : ℕ) : ℤ) • s₀) k = |mz| * a 0 * y * ε := by
      rw [hmabs, hk, hs0, hε]
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e1 : det2 (((mz.natAbs : ℕ) : ℤ) • s₁) k = |mz| * a 1 * x * (-(σ * ε)) := by
      rw [hmabs, hk, hs1, hε]
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hNa : (N : ℤ) = |mz| * |a 0| * |a 1| := by rw [← hDm, hD, abs_mul]; ring
    have h2 : a 1 ∣ y := by
      rw [e0, hNa] at h0
      have h3 : |mz| * |a 0| * |a 1| ∣ |mz| * |a 0| * |y| := by
        have := (dvd_abs _ _).mpr h0
        have e : |(|mz| * a 0 * y * ε)| = |mz| * |a 0| * |y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_abs]
          rcases hε1 with h | h <;> rw [h] <;> simp
        rwa [e] at this
      have h4 := Int.dvd_of_mul_dvd_mul_left (mul_ne_zero hmne (abs_ne_zero.mpr (hane 0))) h3
      exact (abs_dvd _ _).mp ((dvd_abs _ _).mp h4)
    have h3 : a 0 ∣ x := by
      rw [e1, hNa] at h1
      have h3 : |mz| * |a 1| * |a 0| ∣ |mz| * |a 1| * |x| := by
        have := (dvd_abs _ _).mpr h1
        have e : |(|mz| * a 1 * x * (-(σ * ε)))| = |mz| * |a 1| * |x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_neg, abs_mul]
          rcases hε1 with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> simp
        rw [e] at this
        rwa [mul_right_comm] at this
      have h4 := Int.dvd_of_mul_dvd_mul_left (mul_ne_zero hmne (abs_ne_zero.mpr (hane 1))) h3
      exact (abs_dvd _ _).mp ((dvd_abs _ _).mp h4)
    obtain ⟨x', hx'⟩ := h3
    obtain ⟨y', hy'⟩ := h2
    rw [hk, hx', hy', mul_comm (a 0), mul_comm (a 1), mul_smul, mul_smul]
    exact S.add_mem (S.zsmul_mem (hmemab 0) _) (S.zsmul_mem (hmemab 1) _)

/-- Gluing solutions for the prime powers: `v₁, v₂ ∈ W` whose determinant is coprime to `m`. -/
lemma exists_coprime_pair {M : Type*} [AddCommGroup M] (S : AddSubgroup M) (det : M → M → ℤ)
    (det_add_left : ∀ x y z, det (x + y) z = det x z + det y z)
    (det_add_right : ∀ x y z, det x (y + z) = det x y + det x z)
    (det_smul_left : ∀ (c : ℤ) x y, det (c • x) y = c * det x y)
    (det_smul_right : ∀ (c : ℤ) x y, det x (c • y) = c * det x y)
    (q : M → ℝ) (P : M → M → ℝ) (hq_add : ∀ x y, q (x + y) = q x + q y + 2 * P x y)
    (hq_smul : ∀ (c : ℤ) x, q (c • x) = c ^ 2 * q x)
    (hP_smul_left : ∀ (c : ℤ) x y, P (c • x) y = c * P x y)
    (hP_smul_right : ∀ (c : ℤ) x y, P x (c • y) = c * P x y)
    (m : ℕ) (hm : 0 < m)
    (hPm : ∀ x ∈ S, ∀ y ∈ S, ∃ z : ℤ, (m : ℝ) * (2 * P x y) = z)
    (hgood : ∀ p : ℕ, p.Prime → p ∣ m → ∃ v ∈ S, ∃ w ∈ S,
      (∃ z : ℤ, q v = z) ∧ (∃ z : ℤ, q w = z) ∧ ¬ (p : ℤ) ∣ det v w) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, (∃ z : ℤ, q v₁ = z) ∧ (∃ z : ℤ, q v₂ = z) ∧
      IsCoprime (det v₁ v₂) (m : ℤ) := by
  have main : ∀ d : ℕ, 0 < d → d ∣ m → ∀ e : ℕ, m = d * e → Nat.Coprime d e →
      ∃ a ∈ S, ∃ b ∈ S, (∃ z : ℤ, q ((e : ℤ) • a) = z) ∧ (∃ z : ℤ, q ((e : ℤ) • b) = z) ∧
        ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ det ((e : ℤ) • a) ((e : ℤ) • b) := by
    intro d
    induction d using Nat.recOnPosPrimePosCoprime with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | one =>
      intro _ _ e _ _
      refine ⟨0, S.zero_mem, 0, S.zero_mem, ⟨0, ?_⟩, ⟨0, ?_⟩, fun p hp h1 => ?_⟩
      · have := hq_smul 0 (0 : M); simp at this ⊢; exact this
      · have := hq_smul 0 (0 : M); simp at this ⊢; exact this
      · exact absurd (Nat.dvd_one.mp h1) hp.one_lt.ne'
    | prime_pow p r hp hr =>
      intro _ hdm e hme hcop
      have hpm : p ∣ m := (dvd_pow_self p hr.ne').trans hdm
      obtain ⟨v, hv, w, hw, ⟨zv, hzv⟩, ⟨zw, hzw⟩, hdet⟩ := hgood p hp hpm
      refine ⟨v, hv, w, hw, ⟨(e : ℤ) ^ 2 * zv, ?_⟩, ⟨(e : ℤ) ^ 2 * zw, ?_⟩, fun p' hp' h1 => ?_⟩
      · rw [hq_smul, hzv]; push_cast; ring
      · rw [hq_smul, hzw]; push_cast; ring
      have hpp : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp (hp'.dvd_of_dvd_pow h1)
      subst hpp
      rw [det_smul_left, det_smul_right]
      have hpZ : Prime (p' : ℤ) := Nat.prime_iff_prime_int.mp hp'
      have hpe : ¬ (p' : ℤ) ∣ (e : ℤ) := by
        intro h2
        have h3 : p' ∣ e := Int.natCast_dvd_natCast.mp h2
        exact hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop (dvd_pow_self p' hr.ne') h3)
      intro h2
      rcases hpZ.dvd_or_dvd h2 with h3 | h3
      · exact hpe h3
      rcases hpZ.dvd_or_dvd h3 with h4 | h4
      · exact hpe h4
      · exact hdet h4
    | coprime d1 d2 h1 h2 hc ih1 ih2 =>
      intro _ hdm e hme hcop
      have hd1 : 0 < d1 := by omega
      have hd2 : 0 < d2 := by omega
      have c1 : Nat.Coprime d1 (d2 * e) :=
        Nat.Coprime.mul_right hc (Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hcop)
      have c2 : Nat.Coprime d2 (d1 * e) :=
        Nat.Coprime.mul_right hc.symm (Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hcop)
      obtain ⟨a, ha, b, hb, ⟨za, hza⟩, ⟨zb, hzb⟩, hA⟩ :=
        ih1 hd1 ((dvd_mul_right _ _).trans hdm) (d2 * e) (by rw [hme, mul_assoc]) c1
      obtain ⟨a', ha', b', hb', ⟨za', hza'⟩, ⟨zb', hzb'⟩, hB⟩ :=
        ih2 hd2 ((dvd_mul_left _ _).trans hdm) (d1 * e)
          (by rw [hme, mul_comm d1, mul_assoc]) c2
      -- the combination
      set A : M := (d2 : ℤ) • a + (d1 : ℤ) • a' with hAdef
      set B : M := (d2 : ℤ) • b + (d1 : ℤ) • b' with hBdef
      have hsplit : ∀ x x' : M, (e : ℤ) • ((d2 : ℤ) • x + (d1 : ℤ) • x') =
          ((d2 * e : ℕ) : ℤ) • x + ((d1 * e : ℕ) : ℤ) • x' := by
        intro x x'
        rw [smul_add, smul_smul, smul_smul]
        push_cast
        rw [mul_comm (e : ℤ) (d2 : ℤ), mul_comm (e : ℤ) (d1 : ℤ)]
      have hqq : ∀ (x x' : M), x ∈ S → x' ∈ S → ∀ z z' : ℤ,
          q (((d2 * e : ℕ) : ℤ) • x) = z → q (((d1 * e : ℕ) : ℤ) • x') = z' →
          ∃ z'' : ℤ, q (((d2 * e : ℕ) : ℤ) • x + ((d1 * e : ℕ) : ℤ) • x') = z'' := by
        intro x x' hx hx' z z' hz hz'
        obtain ⟨w, hw⟩ := hPm x hx x' hx'
        refine ⟨z + z' + e * w, ?_⟩
        rw [hq_add, hz, hz', hP_smul_left, hP_smul_right]
        have hmR : (m : ℝ) = (d1 : ℝ) * d2 * e := by rw [hme]; push_cast; ring
        push_cast
        rw [← hw, hmR]; ring
      refine ⟨A, S.add_mem (S.zsmul_mem ha _) (S.zsmul_mem ha' _), B,
        S.add_mem (S.zsmul_mem hb _) (S.zsmul_mem hb' _), ?_, ?_, fun p hp hpd => ?_⟩
      · rw [hAdef, hsplit]; exact hqq a a' ha ha' _ _ hza hza'
      · rw [hBdef, hsplit]; exact hqq b b' hb hb' _ _ hzb hzb'
      rw [hAdef, hBdef, hsplit, hsplit]
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      simp only [det_add_left, det_add_right]
      rcases hp.dvd_mul.mp hpd with hp1 | hp2
      · -- `p ∣ d1`
        have hz : (p : ℤ) ∣ ((d1 * e : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp1.mul_right e)
        have key : ∀ x y : M, (p : ℤ) ∣ det x (((d1 * e : ℕ) : ℤ) • y) := fun x y => by
          rw [det_smul_right]; exact hz.mul_right _
        have key' : ∀ x y : M, (p : ℤ) ∣ det (((d1 * e : ℕ) : ℤ) • x) y := fun x y => by
          rw [det_smul_left]; exact hz.mul_right _
        intro h
        apply hA p hp hp1
        have h3 := dvd_sub h (dvd_add (dvd_add (key (((d2 * e : ℕ) : ℤ) • a) b')
          (key' a' (((d2 * e : ℕ) : ℤ) • b))) (key' a' (((d1 * e : ℕ) : ℤ) • b')))
        convert h3 using 1
        ring
      · have hz : (p : ℤ) ∣ ((d2 * e : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp2.mul_right e)
        have key : ∀ x y : M, (p : ℤ) ∣ det x (((d2 * e : ℕ) : ℤ) • y) := fun x y => by
          rw [det_smul_right]; exact hz.mul_right _
        have key' : ∀ x y : M, (p : ℤ) ∣ det (((d2 * e : ℕ) : ℤ) • x) y := fun x y => by
          rw [det_smul_left]; exact hz.mul_right _
        intro h
        apply hB p hp hp2
        have h3 := dvd_sub h (dvd_add (dvd_add (key' a (((d2 * e : ℕ) : ℤ) • b))
          (key' a (((d1 * e : ℕ) : ℤ) • b'))) (key (((d1 * e : ℕ) : ℤ) • a') b))
        convert h3 using 1
        ring
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := main m hm dvd_rfl 1 (by rw [mul_one])
    (Nat.coprime_one_right m)
  simp only [Nat.cast_one, one_smul] at h1 h2 h3
  refine ⟨a, ha, b, hb, h1, h2, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have h4 : (p : ℤ) ∣ (Int.gcd (det a b) m : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have h5 := h4.trans (Int.gcd_dvd_left _ _)
  have h6 := h4.trans (Int.gcd_dvd_right _ _)
  exact h3 p hp (Int.natCast_dvd_natCast.mp h6) h5

/-! ### The rigidity lemma -/

namespace HeisRep

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : HeisRep N E)

/-- **The rigidity lemma** (Lemma 5.1). -/
theorem rigidity [FiniteDimensional ℂ E] (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N)
    {u : E} (hu : ‖u‖ = 1) (P : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) →+ ℝ)
    (Psymm : ∀ k l, P k l = P l k)
    (gram : ∀ k l, P k k * P l l - P k l ^ 2 = ((det2 k l : ℝ) / N) ^ 2)
    (hsupp : ∀ k, R.amp u k ≠ 0 → ∃ z : ℤ, P k k = z) :
    ∀ k, ‖R.amp u k‖ = 0 ∨ ‖R.amp u k‖ = 1 := by
  classical
  -- biadditivity
  have Padd : ∀ k k' l, P (k + k') l = P k l + P k' l := fun k k' l => by
    rw [map_add, AddMonoidHom.add_apply]
  have Padd' : ∀ k l l', P k (l + l') = P k l + P k l' := fun k l l' => map_add _ _ _
  have Psmul : ∀ (c : ℤ) k l, P (c • k) l = c * P k l := fun c k l => by
    rw [map_zsmul]; simp
  have Psmul' : ∀ (c : ℤ) k l, P k (c • l) = c * P k l := fun c k l => by
    rw [map_zsmul]; simp
  set q : (Fin 2 → ℤ) → ℝ := fun k => P k k with hq
  have qadd : ∀ k l, q (k + l) = q k + q l + 2 * P k l := by
    intro k l
    simp only [hq, Padd, Padd', Psymm l k]; ring
  have qsmul : ∀ (c : ℤ) k, q (c • k) = c ^ 2 * q k := by
    intro c k; simp only [hq, Psmul, Psmul']; ring
  -- the group generated by the support
  set S : AddSubgroup (Fin 2 → ℤ) := AddSubgroup.closure {k | R.amp u k ≠ 0} with hS
  have suppS : ∀ k, R.amp u k ≠ 0 → k ∈ S := fun k hk => AddSubgroup.subset_closure hk
  have stabsupp : ∀ l ∈ R.stab hu, R.amp u l ≠ 0 := by
    intro l hl h
    rw [mem_stab, h, norm_zero] at hl
    exact zero_ne_one hl
  have stabS : ∀ l ∈ R.stab hu, l ∈ S := fun l hl => suppS l (stabsupp l hl)
  have NS : ∀ v : Fin 2 → ℤ, (N : ℤ) • v ∈ S := fun v => stabS _ (R.central_mem_stab hu v)
  have perpstab : ∀ l : Fin 2 → ℤ, (∀ k ∈ S, (N : ℤ) ∣ det2 k l) → l ∈ R.stab hu :=
    fun l hl => R.mem_stab_of_dvd hN hdim hu l (fun k hk => hl k (suppS k hk))
  obtain ⟨s₀, s₁, m, D, hm, hD, hDm, hdet, hs0, hs1, hcoord, hdp⟩ :=
    exists_symplectic_basis hN S NS (fun l hl => stabS l (perpstab l hl))
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have dlin : ∀ (x y p r : ℤ) (v w : Fin 2 → ℤ), det2 (x • v + y • w) (p • v + r • w) =
      (x * r - y * p) * det2 v w := by
    intro x y p r v w
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have det_al : ∀ x y z, det2 (x + y) z = det2 x z + det2 y z := by
    intro x y z; simp only [det2, Pi.add_apply]; ring
  have det_ar : ∀ x y z, det2 x (y + z) = det2 x y + det2 x z := by
    intro x y z; simp only [det2, Pi.add_apply]; ring
  have det_sl : ∀ (c : ℤ) x y, det2 (c • x) y = c * det2 x y := by
    intro c x y; simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
  have det_sr : ∀ (c : ℤ) x y, det2 x (c • y) = c * det2 x y := by
    intro c x y; simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
  -- `m S` stabilises `u`
  have hDdvd : ∀ k ∈ S, ∀ k' ∈ S, D ∣ det2 k k' := by
    intro k hk k' hk'
    obtain ⟨x, y, rfl⟩ := hcoord k hk
    obtain ⟨p, r, rfl⟩ := hcoord k' hk'
    rw [dlin, hdet]
    exact dvd_mul_left _ _
  have mS : ∀ v ∈ S, (m : ℤ) • v ∈ R.stab hu := by
    intro v hv
    refine perpstab _ (fun k hk => ?_)
    rw [det_sr, ← hDm, mul_comm D]
    exact mul_dvd_mul_left _ (hDdvd k hk v hv)
  -- integrality of the polar form on `S × S^⊥`
  have qstab : ∀ l ∈ R.stab hu, ∃ z : ℤ, q l = z := fun l hl => hsupp l (stabsupp l hl)
  have polar : ∀ l ∈ R.stab hu, ∀ k ∈ S, ∃ z : ℤ, 2 * P k l = z := by
    intro l hl k hk
    induction hk using AddSubgroup.closure_induction with
    | mem k hk =>
      have h1 : R.amp u (k + l) ≠ 0 := by
        intro h
        have h2 := R.norm_amp_add_of_eigen hl (R.eigen_of_norm_amp hu hl) k
        rw [h, norm_zero] at h2
        exact hk (norm_eq_zero.mp h2.symm)
      obtain ⟨a, ha⟩ := hsupp _ h1
      obtain ⟨b, hb⟩ := hsupp _ hk
      obtain ⟨c, hc⟩ := qstab l hl
      refine ⟨a - b - c, ?_⟩
      have h2 := qadd k l
      simp only [hq] at h2 ha hc
      push_cast
      rw [← ha, ← hb, ← hc, h2]; ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Padd]; push_cast; rw [← ha, ← hb]; ring⟩
    | neg x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨-a, ?_⟩
      rw [map_neg, AddMonoidHom.neg_apply]; push_cast; rw [← ha]; ring
  have mpolar : ∀ x ∈ S, ∀ y ∈ S, ∃ z : ℤ, (m : ℝ) * (2 * P x y) = z := by
    intro x hx y hy
    obtain ⟨z, hz⟩ := polar _ (mS y hy) x hx
    refine ⟨z, ?_⟩
    rw [← hz, Psmul']; push_cast; ring
  -- a basis of `S / m S` on which `q` is integral
  set ds : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ := fun x y => det2 x y / D with hds
  have hD0 : D ≠ 0 := hD.ne'
  have ds_eq : ∀ x ∈ S, ∀ y ∈ S, det2 x y = D * ds x y := fun x hx y hy =>
    (Int.mul_ediv_cancel' (hDdvd x hx y hy)).symm
  -- work inside the subgroup `S`
  have key : ∃ v₁ ∈ S, ∃ v₂ ∈ S, (∃ z : ℤ, q v₁ = z) ∧ (∃ z : ℤ, q v₂ = z) ∧
      IsCoprime (ds v₁ v₂) (m : ℤ) := by
    have h := exists_coprime_pair (M := S) ⊤ (fun x y => ds x.1 y.1)
      (fun x y z => by
        simp only [hds, AddSubgroup.coe_add, det_al]
        rw [Int.add_ediv_of_dvd_left (hDdvd _ x.2 _ z.2)])
      (fun x y z => by
        simp only [hds, AddSubgroup.coe_add, det_ar]
        rw [Int.add_ediv_of_dvd_left (hDdvd _ x.2 _ y.2)])
      (fun c x y => by
        simp only [hds, AddSubgroup.coe_zsmul, det_sl]
        rw [Int.mul_ediv_assoc _ (hDdvd _ x.2 _ y.2)])
      (fun c x y => by
        simp only [hds, AddSubgroup.coe_zsmul, det_sr]
        rw [Int.mul_ediv_assoc _ (hDdvd _ x.2 _ y.2)])
      (fun x => q x.1) (fun x y => P x.1 y.1)
      (fun x y => by simp only [AddSubgroup.coe_add, qadd])
      (fun c x => by simp only [AddSubgroup.coe_zsmul, qsmul])
      (fun c x y => by simp only [AddSubgroup.coe_zsmul, Psmul])
      (fun c x y => by simp only [AddSubgroup.coe_zsmul, Psmul'])
      m hm (fun x _ y _ => mpolar _ x.2 _ y.2) ?_
    · obtain ⟨v1, -, v2, -, h1, h2, h3⟩ := h
      exact ⟨v1.1, v1.2, v2.1, v2.2, h1, h2, h3⟩
    intro p hp hpm
    -- some pair in the support has determinant prime to `p`
    have hex : ∃ v w : Fin 2 → ℤ, R.amp u v ≠ 0 ∧ R.amp u w ≠ 0 ∧ ¬ (p : ℤ) ∣ ds v w := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) * D ∣ det2 x y := by
        intro x hx y hy
        refine AddSubgroup.closure_induction₂ (p := fun x y _ _ => (p : ℤ) * D ∣ det2 x y)
          (fun v w hv hw => ?_) (fun x _ => by simp [det2]) (fun x _ => by simp [det2])
          (fun x y z _ _ _ h1 h2 => by rw [det_al]; exact dvd_add h1 h2)
          (fun x y z _ _ _ h1 h2 => by rw [det_ar]; exact dvd_add h1 h2)
          (fun x y _ _ h1 => by
            have e : det2 (-x) y = -det2 x y := by simp only [det2, Pi.neg_apply]; ring
            rw [e]; exact h1.neg_right)
          (fun x y _ _ h1 => by
            have e : det2 x (-y) = -det2 x y := by simp only [det2, Pi.neg_apply]; ring
            rw [e]; exact h1.neg_right) hx hy
        rw [ds_eq v (suppS v hv) w (suppS w hw), mul_comm]
        exact mul_dvd_mul_left _ (hcon v w hv hw)
      have h2 := h1 s₀ hs0 s₁ hs1
      rw [hdet] at h2
      have h3 : (p : ℤ) ∣ 1 := by
        refine Int.dvd_of_mul_dvd_mul_left hD0 ?_
        rw [mul_one, mul_comm]; exact h2
      have h4 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h3)
      exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    obtain ⟨v, w, hv, hw, hvw⟩ := hex
    exact ⟨⟨v, suppS v hv⟩, AddSubgroup.mem_top _, ⟨w, suppS w hw⟩, AddSubgroup.mem_top _,
      hsupp v hv, hsupp w hw, hvw⟩
  obtain ⟨v₁, hv1, v₂, hv2, ⟨q1, hq1⟩, ⟨q2, hq2⟩, hcop⟩ := key
  set δ : ℤ := ds v₁ v₂ with hδ
  have hdet12 : det2 v₁ v₂ = D * δ := ds_eq v₁ hv1 v₂ hv2
  -- the Gram identity
  obtain ⟨y2, hy2⟩ := mpolar v₁ hv1 v₂ hv2
  have hDmR : (D : ℝ) * m = N := by exact_mod_cast hDm
  have hgram : (y2 : ℤ) ^ 2 + 4 * δ ^ 2 = 4 * (m : ℤ) ^ 2 * (q1 * q2) := by
    have h := gram v₁ v₂
    have e1 : (det2 v₁ v₂ : ℝ) / N = δ / m := by
      rw [hdet12, ← hDmR]
      push_cast
      have : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
      field_simp
    have hq1' : P v₁ v₁ = q1 := hq1
    have hq2' : P v₂ v₂ = q2 := hq2
    rw [e1, hq1', hq2'] at h
    have h2 : ((y2 : ℝ)) ^ 2 + 4 * (δ : ℝ) ^ 2 = 4 * (m : ℝ) ^ 2 * ((q1 : ℝ) * q2) := by
      rw [← hy2]
      have h3 : (m : ℝ) ^ 2 * (δ / m) ^ 2 = (δ : ℝ) ^ 2 := by field_simp
      linear_combination (-4 * (m : ℝ) ^ 2) * h - 4 * h3
    exact_mod_cast h2
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y2 = 2 * y := by
    have h : (2 : ℤ) ∣ y2 ^ 2 := by
      refine ⟨2 * (m : ℤ) ^ 2 * (q1 * q2) - 2 * δ ^ 2, by linear_combination hgram⟩
    exact Int.prime_two.dvd_of_dvd_pow h
  have hgram' : y ^ 2 + δ ^ 2 = (m : ℤ) ^ 2 * (q1 * q2) := by
    rw [hy] at hgram
    have : 4 * (y ^ 2 + δ ^ 2) = 4 * ((m : ℤ) ^ 2 * (q1 * q2)) := by linear_combination hgram
    omega
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exfalso
      have h2m : (2 : ℤ) ∣ (m : ℤ) := ⟨k, by rw [hk]; push_cast; ring⟩
      have hδodd : ¬ (2 : ℤ) ∣ δ := by
        intro h
        have := hcop.isUnit_of_dvd' h h2m
        rw [Int.isUnit_iff] at this
        omega
      obtain ⟨j, hj⟩ : Odd δ := by
        rcases Int.even_or_odd δ with h | h
        · exact absurd (even_iff_two_dvd.mp h) hδodd
        · exact h
      have h4 : (4 : ℤ) ∣ y ^ 2 + δ ^ 2 := by
        rw [hgram']
        refine Dvd.dvd.mul_right ?_ _
        obtain ⟨c, hc⟩ := h2m
        exact ⟨c ^ 2, by rw [hc]; ring⟩
      obtain ⟨c, hc⟩ := h4
      rcases Int.even_or_odd y with ⟨i, hi⟩ | ⟨i, hi⟩
      · have : 4 * c = 4 * (i ^ 2 + j ^ 2 + j) + 1 := by rw [← hc, hi, hj]; ring
        omega
      · have : 4 * c = 4 * (i ^ 2 + i + j ^ 2 + j) + 2 := by rw [← hc, hi, hj]; ring
        omega
    · exact h
  have hycop : IsCoprime y (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have h4 : (p : ℤ) ∣ (Int.gcd y m : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have h5 := h4.trans (Int.gcd_dvd_left _ _)
    have h6 := h4.trans (Int.gcd_dvd_right _ _)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h7 : (p : ℤ) ∣ δ ^ 2 := by
      have e : δ ^ 2 = (m : ℤ) ^ 2 * (q1 * q2) - y ^ 2 := by linear_combination hgram'
      rw [e]
      exact dvd_sub ((dvd_pow h6 two_ne_zero).mul_right _) (dvd_pow h5 two_ne_zero)
    have h8 := hpZ.dvd_of_dvd_pow h7
    have h9 := hcop.isUnit_of_dvd' h8 h6
    exact hpZ.not_unit h9
  -- support condition in the coordinates `(x, y)`
  have hcong : ∀ x z : ℤ, R.amp u (x • v₁ + z • v₂) ≠ 0 → (m : ℤ) ∣ x * z := by
    intro x z h
    obtain ⟨c, hc⟩ := hsupp _ h
    have h1 : (x : ℝ) ^ 2 * q1 + (z : ℝ) ^ 2 * q2 + (x * z : ℝ) * (2 * P v₁ v₂) = c := by
      have h2 := qadd (x • v₁) (z • v₂)
      rw [qsmul, qsmul, Psmul, Psmul', hq1, hq2] at h2
      simp only [hq] at h2
      rw [← hc, h2]; ring
    have h2 : (m : ℤ) * c = (m : ℤ) * (x ^ 2 * q1 + z ^ 2 * q2) + x * z * y2 := by
      have h3 : (m : ℝ) * c = (m : ℝ) * ((x : ℝ) ^ 2 * q1 + (z : ℝ) ^ 2 * q2)
          + (x : ℝ) * z * y2 := by
        rw [← hy2, ← h1]; ring
      exact_mod_cast h3
    have h3 : (m : ℤ) ∣ x * z * (2 * y) := by
      refine ⟨c - (x ^ 2 * q1 + z ^ 2 * q2), ?_⟩
      rw [← hy]; linear_combination -h2
    have h4 : IsCoprime (m : ℤ) (2 * y) := by
      refine IsCoprime.mul_right ?_ hycop.symm
      obtain ⟨k, hk⟩ := hodd
      refine ⟨1, -k, ?_⟩
      rw [hk]; push_cast; ring
    exact h4.dvd_of_dvd_mul_right h3
  -- every element of `S` is a combination of `v₁, v₂` modulo `m S`
  have hdecomp : ∀ k ∈ S, ∃ x z : ℤ, ∃ l ∈ R.stab hu, k = x • v₁ + z • v₂ + l := by
    intro k hk
    obtain ⟨α, β, hk'⟩ := hcoord k hk
    obtain ⟨p1, p2, h1⟩ := hcoord v₁ hv1
    obtain ⟨r1, r2, h2⟩ := hcoord v₂ hv2
    have hδ' : δ = p1 * r2 - p2 * r1 := by
      have h := hdet12
      rw [h1, h2, dlin, hdet, mul_comm] at h
      exact (mul_left_cancel₀ hD0 h).symm
    obtain ⟨i, j, hij⟩ := hcop
    set x := i * (α * r2 - β * r1) with hx
    set z := i * (β * p1 - α * p2) with hz
    refine ⟨x, z, k - (x • v₁ + z • v₂), ?_, by abel⟩
    have e : k - (x • v₁ + z • v₂) = (m : ℤ) • ((α * j) • s₀ + (β * j) • s₁) := by
      have ha : α - (x * p1 + z * r1) = m * (α * j) := by
        rw [hx, hz]
        rw [hδ'] at hij
        linear_combination -α * hij
      have hb : β - (x * p2 + z * r2) = m * (β * j) := by
        rw [hx, hz]
        rw [hδ'] at hij
        linear_combination -β * hij
      have e1 : k - (x • v₁ + z • v₂) =
          (α - (x * p1 + z * r1)) • s₀ + (β - (x * p2 + z * r2)) • s₁ := by
        rw [hk', h1, h2]
        funext t
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e1, ha, hb, smul_add, smul_smul, smul_smul]
    rw [e]
    exact mS _ (S.add_mem (S.zsmul_mem hs0 _) (S.zsmul_mem hs1 _))
  -- the two shift operators
  set V1 : ℤ → E →ₗ[ℂ] E := fun x => R.U (x • v₁) with hV1
  set V2 : ℤ → E →ₗ[ℂ] E := fun z => R.U (z • v₂) with hV2
  have V1_add : ∀ a b w, V1 a (V1 b w) = V1 (a + b) w := fun a b w => R.U_smul_smul v₁ a b w
  have V2_add : ∀ a b w, V2 a (V2 b w) = V2 (a + b) w := fun a b w => R.U_smul_smul v₂ a b w
  have V2_zero : ∀ w, V2 0 w = w := fun w => by simp only [hV2, zero_smul, R.U_zero]
  have V1_zero : ∀ w, V1 0 w = w := fun w => by simp only [hV1, zero_smul, R.U_zero]
  set ζ : ℂ := ph N (2 * det2 v₁ v₂) with hζ
  have hζ0 : ζ ≠ 0 := ph_ne_zero _ _
  have hζpow : ∀ t : ℤ, ζ ^ t = ph N (2 * det2 v₁ v₂ * t) := by
    intro t
    rw [hζ]
    unfold ph
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hζ1 : ∀ t : ℤ, ζ ^ t = 1 ↔ (m : ℤ) ∣ t := by
    intro t
    rw [hζpow, mul_assoc, ph_two_mul_eq_one hN, hdet12, ← hDm, mul_assoc]
    constructor
    · intro h
      exact hcop.symm.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left hD0 h)
    · intro h
      exact mul_dvd_mul_left _ (h.mul_left _)
  have hζm : ζ ^ (m : ℤ) = 1 := (hζ1 _).mpr dvd_rfl
  have V_comm : ∀ (x z : ℤ) w, V1 x (V2 z w) = ζ ^ (x * z) • V2 z (V1 x w) := by
    intro x z w
    simp only [hV1, hV2]
    rw [R.U_comm, hζpow]
    congr 2
    rw [det_sl, det_sr]; ring
  -- eigenvalue of `V2 m`
  have hmv2 : (m : ℤ) • v₂ ∈ R.stab hu := mS v₂ hv2
  set c : ℂ := R.amp u ((m : ℤ) • v₂) with hc
  have hcu : V2 m u = c • u := R.eigen_of_norm_amp hu hmv2
  have hcn : ‖c‖ = 1 := hmv2
  obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hc0n : ‖c0‖ = 1 := by
    have h : ‖c0‖ ^ m = 1 := by rw [← norm_pow, hc0, hcn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h
  have hc00 : c0 ≠ 0 := fun h => by rw [h, norm_zero] at hc0n; exact zero_ne_one hc0n
  -- eigencomponents of `u`
  set lm : ℤ → ℂ := fun t => c0 * ζ ^ t with hlm
  have hlm0 : ∀ t, lm t ≠ 0 := fun t => mul_ne_zero hc00 (zpow_ne_zero _ hζ0)
  have hlmn : ∀ t, ‖lm t‖ = 1 := by
    intro t
    simp only [hlm, norm_mul, hc0n, one_mul, norm_zpow]
    rw [hζ, norm_ph, one_zpow]
  have hlmm : ∀ t, lm t ^ m = c := by
    intro t
    have h : (ζ ^ t) ^ m = 1 := by
      rw [← zpow_natCast (ζ ^ t), ← zpow_mul, mul_comm, zpow_mul, hζm, one_zpow]
    simp only [hlm, mul_pow, h, mul_one, hc0]
  set w : ℤ → E := fun t => (m : ℂ)⁻¹ • ∑ z ∈ Finset.range m, (lm t ^ z)⁻¹ • V2 z u with hw
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have w_eig : ∀ t, V2 1 (w t) = lm t • w t := by
    intro t
    simp only [hw]
    rw [map_smul, map_sum, smul_comm (lm t)]
    congr 1
    rw [Finset.smul_sum]
    set f : ℕ → E := fun z => (lm t ^ z)⁻¹ • V2 z u with hf
    have h1 : ∀ z : ℕ, V2 1 ((lm t ^ z)⁻¹ • V2 z u) = lm t • f (z + 1) := by
      intro z
      simp only [hf]
      rw [map_smul, V2_add, smul_smul, pow_succ, mul_inv, mul_comm ((lm t ^ z)⁻¹),
        ← mul_assoc, mul_inv_cancel₀ (hlm0 t), one_mul]
      congr 2
      push_cast; rw [add_comm]
    have h2 : f m = f 0 := by
      simp only [hf]
      rw [hlmm, hcu, smul_smul, inv_mul_cancel₀, one_smul, pow_zero, inv_one, one_smul,
        Nat.cast_zero, V2_zero]
      intro h
      rw [h, norm_zero] at hcn
      exact zero_ne_one hcn
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.smul_sum, ← Finset.smul_sum]
    congr 1
    have h3 := Finset.sum_range_succ' f m
    have h4 := Finset.sum_range_succ f m
    rw [h4, h2] at h3
    exact (add_right_cancel h3).symm
  have lm_per : ∀ t, lm (t + m) = lm t := by
    intro t; simp only [hlm, zpow_add₀ hζ0, hζm, mul_one]
  have w_per : Function.Periodic w (m : ℤ) := by
    intro t; simp only [hw, lm_per]
  have w_sum : ∑ t ∈ Finset.range m, w t = u := by
    simp only [hw]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have h1 : ∀ z ∈ Finset.range m, ∑ t ∈ Finset.range m, (lm t ^ z)⁻¹ • V2 z u =
        if z = 0 then (m : ℂ) • u else 0 := by
      intro z hz
      rw [← Finset.sum_smul]
      split
      · rename_i h
        subst h
        simp [V2_zero]
      · rename_i h
        have hzm : z < m := Finset.mem_range.mp hz
        have h2 : ∀ t : ℕ, (lm t ^ z)⁻¹ = (c0 ^ z)⁻¹ * (ζ ^ (-(z : ℤ))) ^ t := by
          intro t
          simp only [hlm, mul_pow, mul_inv]
          congr 1
          rw [zpow_natCast, ← zpow_natCast (ζ ^ t) z, ← zpow_natCast ζ t, ← zpow_mul,
            ← zpow_natCast (ζ ^ (-(z : ℤ))) t, ← zpow_mul, ← zpow_neg, neg_mul, mul_comm]
        have h3 : ζ ^ (-(z : ℤ)) ≠ 1 := by
          rw [Ne, hζ1, dvd_neg, Int.natCast_dvd_natCast]
          intro h4
          exact h (Nat.eq_zero_of_dvd_of_lt h4 hzm)
        have h5 : (ζ ^ (-(z : ℤ))) ^ m = 1 := by
          rw [← zpow_natCast (ζ ^ (-(z : ℤ))), ← zpow_mul, mul_comm, zpow_mul, hζm, one_zpow]
        rw [Finset.sum_congr rfl (fun t _ => h2 t), ← Finset.mul_sum, geom_sum_eq h3, h5, sub_self,
          zero_div, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range m) 0,
      if_pos (Finset.mem_range.mpr hm), smul_smul, inv_mul_cancel₀ hmC, one_smul]
  have w_orth : ∀ t t' : ℤ, ¬ (m : ℤ) ∣ (t' - t) → ∀ a b : E, V2 1 a = lm t • a →
      V2 1 b = lm t' • b → ⟪a, b⟫_ℂ = 0 := by
    intro t t' h a b ha hb
    have h1 : ⟪V2 1 a, V2 1 b⟫_ℂ = ⟪a, b⟫_ℂ := R.inner_U _ a b
    rw [ha, hb, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
    have h2 : conj (lm t) * lm t' = ζ ^ (t' - t) := by
      have h3 : conj (lm t) = (lm t)⁻¹ := (Complex.inv_eq_conj (hlmn t)).symm
      rw [h3]
      simp only [hlm, zpow_sub₀ hζ0]
      field_simp
    rw [h2] at h1
    have h4 : (ζ ^ (t' - t) - 1) * ⟪a, b⟫_ℂ = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr (mt (hζ1 _).mp h))
  -- the common eigenspace of the stabiliser
  set Ep : E → Prop := fun a => ∀ l ∈ R.stab hu, R.U l a = R.amp u l • a with hEp
  have comm_stab : ∀ l ∈ R.stab hu, ∀ k ∈ S, ∀ a, R.U l (R.U k a) = R.U k (R.U l a) := by
    intro l hl k hk a
    rw [R.U_comm l k]
    have : ph N (2 * det2 l k) = 1 := by
      rw [ph_two_mul_eq_one hN]
      have h : (N : ℤ) ∣ det2 k l := by
        obtain ⟨x, z, hxz⟩ := hcoord k hk
        -- `l` stabilises `u`, hence pairs integrally with the support
        by_contra hcon
        have h1 : ∀ v, R.amp u v ≠ 0 → (N : ℤ) ∣ det2 v l := by
          intro v hv
          by_contra hnd
          have hl' := R.eigen_of_norm_amp hu hl
          have h2 : ⟪R.U l u, R.U v (R.U l u)⟫_ℂ = ph N (2 * det2 v l) * R.amp u v := by
            rw [R.U_comm v l u, inner_smul_right, R.inner_U]; rfl
          rw [hl', map_smul, inner_smul_left, inner_smul_right, ← mul_assoc] at h2
          have h3 : conj (R.amp u l) * R.amp u l = 1 := by
            rw [mul_comm, Complex.mul_conj', show ‖R.amp u l‖ = 1 from hl]
            norm_num
          rw [h3, one_mul] at h2
          have h4 : (ph N (2 * det2 v l) - 1) * R.amp u v = 0 := by
            rw [sub_mul, one_mul, ← h2]
            exact sub_self _
          rcases mul_eq_zero.mp h4 with h5 | h5
          · exact hnd ((ph_two_mul_eq_one hN _).mp (sub_eq_zero.mp h5))
          · exact hv h5
        apply hcon
        refine AddSubgroup.closure_induction (p := fun k _ => (N : ℤ) ∣ det2 k l)
          (fun v hv => h1 v hv) (by simp [det2])
          (fun a b _ _ ha hb => by rw [det_al]; exact dvd_add ha hb)
          (fun a _ ha => by
            have e : det2 (-a) l = -det2 a l := by simp only [det2, Pi.neg_apply]; ring
            rw [e]; exact ha.neg_right) hk
      have e : det2 l k = -det2 k l := by simp only [det2]; ring
      rw [e]; exact h.neg_right
    rw [this, one_smul]
  have w_Ep : ∀ t, Ep (w t) := by
    intro t l hl
    simp only [hw]
    rw [map_smul, map_sum, smul_comm (R.amp u l)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [map_smul, comm_stab l hl _ (S.zsmul_mem hv2 _), R.eigen_of_norm_amp hu hl, map_smul,
      smul_comm]
  have Ep_V1 : ∀ x a, Ep a → Ep (V1 x a) := by
    intro x a ha l hl
    simp only [hV1]
    rw [comm_stab l hl _ (S.zsmul_mem hv1 _), ha l hl, map_smul]
  have V1_eig : ∀ x t a, V2 1 a = lm t • a → V2 1 (V1 x a) = lm (t - x) • V1 x a := by
    intro x t a ha
    have h := V_comm x 1 a
    rw [ha, map_smul, mul_one] at h
    have h2 : V2 1 (V1 x a) = (ζ ^ x)⁻¹ • lm t • V1 x a := by
      rw [h, inv_smul_smul₀ (zpow_ne_zero _ hζ0)]
    rw [h2, smul_smul]
    congr 1
    simp only [hlm, zpow_sub₀ hζ0]
    ring
  -- multiplicity one
  have mult : ∀ t a b, Ep a → Ep b → V2 1 a = lm t • a → V2 1 b = lm t • b → ⟪b, a⟫_ℂ = 0 →
      a = 0 ∨ b = 0 := by
    intro t a b ha hb hat hbt hab
    have V2a : ∀ z : ℤ, V2 z a = lm t ^ z • a := by
      intro z
      induction z using Int.induction_on with
      | zero => rw [V2_zero, zpow_zero, one_smul]
      | succ n ih =>
        rw [add_comm, ← V2_add, ih, map_smul, hat, smul_smul, zpow_add₀ (hlm0 t), zpow_one,
          mul_comm]
      | pred n ih =>
        have h1 : V2 (-1) a = (lm t)⁻¹ • a := by
          have h2 := V2_add (-1) 1 a
          rw [hat, map_smul, neg_add_cancel, V2_zero] at h2
          rw [eq_inv_smul_iff₀ (hlm0 t)]
          exact h2
        rw [sub_eq_neg_add, ← V2_add, ih, map_smul, h1, smul_smul, zpow_add₀ (hlm0 t), zpow_neg_one,
          mul_comm]
    have zero : ∀ k : Fin 2 → ℤ, ⟪b, R.U k a⟫_ℂ = 0 := by
      intro k
      by_cases hk : k ∈ S
      · obtain ⟨x, z, l, hl, hk'⟩ := hdecomp k hk
        have h1 : V1 x (V2 z (R.U l a)) =
            (ph N (det2 (z • v₂) l) * ph N (det2 (x • v₁) (z • v₂ + l))) • R.U k a := by
          simp only [hV1, hV2]
          rw [R.U_mul (z • v₂) l, map_smul, R.U_mul, smul_smul, ← add_assoc, ← hk']
        rw [ha l hl, map_smul, map_smul, V2a, map_smul] at h1
        have h2 := congrArg (fun v => ⟪b, v⟫_ℂ) h1
        simp only [inner_smul_right] at h2
        have h3 : ⟪b, V1 x a⟫_ℂ = 0 := by
          by_cases hx : (m : ℤ) ∣ x
          · have hxs : x • v₁ ∈ R.stab hu := by
              obtain ⟨j, hj⟩ := hx
              rw [hj, mul_comm, mul_smul]
              exact AddSubgroup.zsmul_mem _ (mS v₁ hv1) _
            have h4 : V1 x a = R.amp u (x • v₁) • a := ha _ hxs
            rw [h4, inner_smul_right, hab, mul_zero]
          · exact w_orth t (t - x) (by
              rw [show t - x - t = -x by ring, dvd_neg]; exact hx) b _ hbt (V1_eig x t a hat)
        rw [h3, mul_zero, mul_zero] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left (mul_ne_zero (ph_ne_zero _ _) (ph_ne_zero _ _))
      · have h1 : ¬ ((N : ℤ) ∣ det2 ((m : ℤ) • s₀) k ∧ (N : ℤ) ∣ det2 ((m : ℤ) • s₁) k) :=
          fun h => hk (hdp k h.1 h.2)
        obtain ⟨l, hl, hnd⟩ : ∃ l ∈ R.stab hu, ¬ (N : ℤ) ∣ det2 l k := by
          rcases not_and_or.mp h1 with h | h
          · exact ⟨_, mS s₀ hs0, h⟩
          · exact ⟨_, mS s₁ hs1, h⟩
        have h2 : ⟪R.U l b, R.U l (R.U k a)⟫_ℂ = ⟪b, R.U k a⟫_ℂ := R.inner_U _ _ _
        rw [R.U_comm l k a, ha l hl, hb l hl, map_smul, inner_smul_left, inner_smul_right,
          inner_smul_right] at h2
        have h3 : conj (R.amp u l) * R.amp u l = 1 := by
          rw [mul_comm, Complex.mul_conj', show ‖R.amp u l‖ = 1 from hl]
          norm_num
        have h4 : (ph N (2 * det2 l k) - 1) * ⟪b, R.U k a⟫_ℂ = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero]
          linear_combination h2 - (ph N (2 * det2 l k) * ⟪b, R.U k a⟫_ℂ) * h3
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd ((ph_two_mul_eq_one hN _).mp (sub_eq_zero.mp h5)) hnd
        · exact h5
    have h := R.completeness hN hdim b a b a
    rw [Finset.sum_eq_zero (fun k _ => by rw [zero, zero_mul])] at h
    have h2 := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hN.ne')
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (inner_self_eq_zero.mp h3)
    · exact Or.inl (inner_self_eq_zero.mp h3)
  have parallel : ∀ t a b, Ep a → Ep b → V2 1 a = lm t • a → V2 1 b = lm t • b → a ≠ 0 →
      b = (⟪a, b⟫_ℂ / ⟪a, a⟫_ℂ) • a := by
    intro t a b ha hb hat hbt ha0
    set μ := ⟪a, b⟫_ℂ / ⟪a, a⟫_ℂ with hμ
    set b' := b - μ • a with hb'
    have haa : ⟪a, a⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp ha0
    have h1 : ⟪b', a⟫_ℂ = 0 := by
      have h2 : ⟪a, b'⟫_ℂ = 0 := by
        rw [hb', inner_sub_right, inner_smul_right, hμ, div_mul_cancel₀ _ haa, sub_self]
      rw [← inner_conj_symm, h2, map_zero]
    have h2 : Ep b' := by
      intro l hl
      rw [hb', map_sub, map_smul, ha l hl, hb l hl, smul_sub, smul_comm]
    have h3 : V2 1 b' = lm t • b' := by
      rw [hb', map_sub, map_smul, hat, hbt, smul_sub, smul_comm]
    rcases mult t a b' ha h2 hat h3 h1 with h4 | h4
    · exact absurd h4 ha0
    · exact sub_eq_zero.mp h4
  -- the functions `H_x(t)`
  set H : ℤ → ℤ → ℂ := fun x t => ⟪w (t - x), V1 x (w t)⟫_ℂ with hH
  have H_per : ∀ x, Function.Periodic (H x) (m : ℤ) := by
    intro x t
    simp only [hH]
    rw [show t + (m : ℤ) - x = (t - x) + m by ring, w_per, w_per]
  have V1w_eig : ∀ x t, V2 1 (V1 x (w t)) = lm (t - x) • V1 x (w t) :=
    fun x t => V1_eig x t _ (w_eig t)
  -- reduction of the index modulo `m`
  have sum_single : ∀ (s : ℤ) (f : ℕ → ℂ),
      (∀ t ∈ Finset.range m, ¬ (m : ℤ) ∣ ((t : ℤ) - s) → f t = 0) →
      ∑ t ∈ Finset.range m, f t = f (s % m).toNat := by
    intro s f hf
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have h0 := Int.emod_nonneg s hmz
    have h1 := Int.emod_lt_of_pos s (by exact_mod_cast hm : (0 : ℤ) < m)
    refine Finset.sum_eq_single _ (fun t ht hne => hf t ht (fun h => hne ?_)) (fun h => ?_)
    · have h2 : (t : ℤ) % m = s % m := (Int.modEq_iff_dvd.mpr h).symm
      have h3 : (t : ℤ) % m = t := Int.emod_eq_of_lt (by omega)
        (by exact_mod_cast Finset.mem_range.mp ht)
      omega
    · exact absurd (Finset.mem_range.mpr (by omega)) h
  have w_red : ∀ s : ℤ, w ((s % m).toNat : ℤ) = w s := by
    intro s
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Int.toNat_of_nonneg (Int.emod_nonneg s hmz), Int.emod_def, mul_comm]
    exact w_per.sub_int_mul_eq _
  set B : ℤ → ℤ → ℂ := fun x z => ∑ t ∈ Finset.range m, ζ ^ ((t : ℤ) * z) * H x t with hB
  have V2w : ∀ (z : ℕ) t, V2 z (w t) = lm t ^ z • w t := by
    intro z t
    induction z with
    | zero => rw [Nat.cast_zero, V2_zero, pow_zero, one_smul]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm, ← V2_add, ih, map_smul, w_eig, smul_smul, pow_succ]
  have V2u : ∀ z : ℤ, V2 z u = c0 ^ z • ∑ t ∈ Finset.range m, ζ ^ ((t : ℤ) * z) • w t := by
    have h1 : ∀ z : ℤ, ∀ t : ℤ, V2 z (w t) = lm t ^ z • w t := by
      intro z t
      induction z using Int.induction_on with
      | zero => rw [V2_zero, zpow_zero, one_smul]
      | succ n ih =>
        rw [add_comm, ← V2_add, ih, map_smul, w_eig, smul_smul, zpow_add₀ (hlm0 t), zpow_one,
          mul_comm]
      | pred n ih =>
        have h2 : V2 (-1) (w t) = (lm t)⁻¹ • w t := by
          have h3 := V2_add (-1) 1 (w t)
          rw [w_eig, map_smul, neg_add_cancel, V2_zero] at h3
          rw [eq_inv_smul_iff₀ (hlm0 t)]
          exact h3
        rw [sub_eq_neg_add, ← V2_add, ih, map_smul, h2, smul_smul, zpow_add₀ (hlm0 t),
          zpow_neg_one, mul_comm]
    intro z
    conv_lhs => rw [← w_sum]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [h1]
    refine Eq.trans ?_ (smul_smul (c0 ^ z) (ζ ^ ((t : ℤ) * z)) (w t)).symm
    refine congrArg (fun a : ℂ => a • w t) ?_
    simp only [hlm, mul_zpow, ← zpow_mul]
  have inner_u : ∀ x (t : ℕ), ⟪u, V1 x (w t)⟫_ℂ = H x t := by
    intro x t
    conv_lhs => rw [← w_sum]
    rw [sum_inner, sum_single ((t : ℤ) - x)]
    · simp only [hH, w_red]
    · intro t' _ h
      refine w_orth ((t' : ℤ)) ((t : ℤ) - x) (fun hd => h ?_) _ _ (w_eig _) (V1w_eig x t)
      have e : (t' : ℤ) - ((t : ℤ) - x) = -(((t : ℤ) - x) - t') := by ring
      rw [e, dvd_neg]; exact hd
  have amp_B : ∀ x z : ℤ, ‖R.amp u (x • v₁ + z • v₂)‖ = ‖B x z‖ := by
    intro x z
    have h1 : V1 x (V2 z u) = ph N (det2 (x • v₁) (z • v₂)) • R.U (x • v₁ + z • v₂) u := by
      simp only [hV1, hV2]
      exact R.U_mul _ _ u
    have h2 : ⟪u, V1 x (V2 z u)⟫_ℂ = c0 ^ z * B x z := by
      rw [V2u, map_smul, map_sum, inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [map_smul, inner_smul_right, inner_u]
    rw [h1, inner_smul_right] at h2
    have h3 := congrArg (fun v => ‖v‖) h2
    simp only [norm_mul, norm_ph, one_mul, norm_zpow, hc0n, one_zpow] at h3
    exact h3
  have inversion : ∀ x (t : ℤ), ∑ z ∈ Finset.range m, ζ ^ (-(t * z)) * B x z = m * H x t := by
    intro x t
    have h1 : ∀ z : ℕ, ζ ^ (-(t * z)) * B x z =
        ∑ t' ∈ Finset.range m, (ζ ^ ((t' : ℤ) - t)) ^ z * H x t' := by
      intro z
      simp only [hB]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      rw [← mul_assoc, ← zpow_add₀ hζ0, ← zpow_natCast (ζ ^ ((t' : ℤ) - t)), ← zpow_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_comm]
    have h2 : ∀ t' : ℕ, ∑ z ∈ Finset.range m, (ζ ^ ((t' : ℤ) - t)) ^ z * H x t' =
        if (m : ℤ) ∣ ((t' : ℤ) - t) then (m : ℂ) * H x t' else 0 := by
      intro t'
      rw [← Finset.sum_mul]
      split
      · rename_i h
        rw [(hζ1 _).mpr h]
        simp
      · rename_i h
        have h3 : (ζ ^ ((t' : ℤ) - t)) ^ m = 1 := by
          rw [← zpow_natCast (ζ ^ ((t' : ℤ) - t)), ← zpow_mul, mul_comm, zpow_mul, hζm, one_zpow]
        rw [geom_sum_eq (mt (hζ1 _).mp h), h3, sub_self, zero_div, zero_mul]
    rw [Finset.sum_congr rfl (fun t' _ => h2 t'), sum_single t]
    · rw [if_pos]
      · have h3 : H x ((t % m).toNat : ℤ) = H x t := by
          have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
          rw [Int.toNat_of_nonneg (Int.emod_nonneg t hmz), Int.emod_def, mul_comm]
          exact (H_per x).sub_int_mul_eq _
        rw [h3]
      · have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
        rw [Int.toNat_of_nonneg (Int.emod_nonneg t hmz), Int.emod_def]
        refine ⟨-(t / m), by ring⟩
    · intro t' _ h
      exact if_neg h
  -- periodicity of `H_x` in its own step
  have H_x : ∀ x, Function.Periodic (H x) x := by
    intro x t
    have h : (m : ℂ) * H x (t + x) = m * H x t := by
      rw [← inversion, ← inversion]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h0 : B x z = 0
      · rw [h0, mul_zero, mul_zero]
      · have h1 : (m : ℤ) ∣ x * z := by
          refine hcong x z (fun hc => h0 ?_)
          have := amp_B x z
          rw [hc, norm_zero] at this
          exact norm_eq_zero.mp this.symm
        rw [show -((t + x) * (z : ℤ)) = -(t * z) + -(x * z) by ring, zpow_add₀ hζ0,
          (hζ1 (-(x * z))).mpr (dvd_neg.mpr h1), mul_one]
    exact mul_left_cancel₀ hmC h
  have V1_norm : ∀ x a, ‖V1 x a‖ = ‖a‖ := fun x a => R.norm_U _ a
  have V1_ne : ∀ x a, a ≠ 0 → V1 x a ≠ 0 := by
    intro x a ha h
    have := V1_norm x a
    rw [h, norm_zero] at this
    exact ha (norm_eq_zero.mp this.symm)
  have H_ne : ∀ x t, w t ≠ 0 → w (t - x) ≠ 0 → H x t ≠ 0 := by
    intro x t h1 h2 h0
    have h3 := parallel (t - x) (w (t - x)) (V1 x (w t)) (w_Ep _) (Ep_V1 _ _ (w_Ep _)) (w_eig _)
      (V1w_eig x t) h2
    have e : ⟪w (t - x), V1 x (w t)⟫_ℂ = 0 := h0
    rw [e, zero_div, zero_smul] at h3
    exact V1_ne x _ h1 h3
  have H_zero : ∀ x t, H x t ≠ 0 → w t ≠ 0 ∧ w (t - x) ≠ 0 := by
    intro x t h
    constructor
    · intro h0
      exact h (by simp only [hH, h0, map_zero, inner_zero_right])
    · intro h0
      exact h (by simp only [hH, h0, inner_zero_left])
  -- the support of `t ↦ w t`
  have closure : ∀ a b : ℤ, w a ≠ 0 → w b ≠ 0 → ∀ j : ℤ, w (a + j * (a - b)) ≠ 0 := by
    intro a b ha hb j
    have h1 : H (a - b) a ≠ 0 := H_ne (a - b) a ha (by rwa [sub_sub_cancel])
    have h2 : H (a - b) (a + j * (a - b)) = H (a - b) a := by
      have := (H_x (a - b)).int_mul j a
      simpa using this
    exact (H_zero _ _ (h2 ▸ h1)).1
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℤ, w t0 ≠ 0 := by
    by_contra h
    push Not at h
    have : u = 0 := by
      rw [← w_sum]
      exact Finset.sum_eq_zero (fun t _ => h t)
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  have w_shift : ∀ a j : ℤ, w (a + j * m) = w a := fun a j => w_per.int_mul j a
  obtain ⟨k0, hk0⟩ := hodd
  let Dg : AddSubgroup ℤ :=
    { carrier := {z | w (t0 + z) ≠ 0}
      zero_mem' := by simpa using ht0
      neg_mem' := by
        intro a ha
        have := closure t0 (t0 + a) ht0 ha 1
        have e : t0 + 1 * (t0 - (t0 + a)) = t0 + -a := by ring
        rwa [e] at this
      add_mem' := by
        intro a b ha hb
        have h2a : w (t0 + 2 * a) ≠ 0 := by
          have := closure (t0 + a) t0 ha ht0 1
          have e : t0 + a + 1 * (t0 + a - t0) = t0 + 2 * a := by ring
          rwa [e] at this
        have h2b : w (t0 + 2 * b) ≠ 0 := by
          have := closure (t0 + b) t0 hb ht0 1
          have e : t0 + b + 1 * (t0 + b - t0) = t0 + 2 * b := by ring
          rwa [e] at this
        have := closure _ _ h2a h2b (k0 : ℤ)
        have e : t0 + 2 * a + (k0 : ℤ) * (t0 + 2 * a - (t0 + 2 * b)) =
            (t0 + (a + b)) + (a - b) * m := by
          rw [hk0]; push_cast; ring
        rw [e, w_shift] at this
        exact this }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic Dg
  set d : ℕ := g.natAbs with hd
  have hDg : ∀ z : ℤ, w (t0 + z) ≠ 0 ↔ (d : ℤ) ∣ z := by
    intro z
    have h : z ∈ Dg ↔ (d : ℤ) ∣ z := by
      rw [hg, AddSubgroup.mem_closure_singleton, hd, Int.natAbs_dvd]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
    exact h
  have hdm : d ∣ m := by
    have h : w (t0 + (m : ℤ)) ≠ 0 := by
      rw [w_per]; exact ht0
    exact Int.natCast_dvd_natCast.mp ((hDg _).mp h)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  set n : ℕ := m / d with hn
  have hmdn : m = d * n := (Nat.mul_div_cancel' hdm).symm
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmdn; omega)
  have hsupp_w : ∀ t : ℤ, w t ≠ 0 ↔ (d : ℤ) ∣ (t - t0) := by
    intro t
    have := hDg (t - t0)
    rwa [add_sub_cancel] at this
  -- all nonzero components have the same norm
  have Hd_const : ∀ x : ℤ, (d : ℤ) ∣ x → Function.Periodic (H (d : ℤ)) x := by
    intro x ⟨j, hj⟩ t
    rw [hj, mul_comm]
    exact (H_x (d : ℤ)).int_mul j t
  have H2d : Function.Periodic (H (2 * d)) (d : ℤ) := by
    intro t
    have h1 : H (2 * d) (t + (((n + 1) / 2 : ℕ) : ℤ) * (2 * d)) = H (2 * d) t :=
      (H_x (2 * (d : ℤ))).int_mul (((n + 1) / 2 : ℕ) : ℤ) t
    have hnodd : Odd n := by
      have h : Odd (d * n) := by rw [← hmdn]; exact ⟨k0, hk0⟩
      exact (Nat.odd_mul.mp h).2
    have h2 : 2 * ((n + 1) / 2) = n + 1 := by
      obtain ⟨i, hi⟩ := hnodd
      omega
    have e : t + (((n + 1) / 2 : ℕ) : ℤ) * (2 * d) = (t + d) + (1 : ℤ) * m := by
      have h3 : (2 : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) = n + 1 := by exact_mod_cast h2
      have h4 : (m : ℤ) = d * n := by exact_mod_cast hmdn
      rw [h4]; linear_combination (d : ℤ) * h3
    have h5 : H (2 * d) (t + d + 1 * m) = H (2 * d) (t + d) := (H_per (2 * d)).int_mul 1 (t + d)
    rw [e, h5] at h1
    exact h1
  have Hnorm : ∀ x t, w t ≠ 0 → w (t - x) ≠ 0 → ‖H x t‖ = ‖w t‖ * ‖w (t - x)‖ := by
    intro x t h1 h2
    have h3 := parallel (t - x) (w (t - x)) (V1 x (w t)) (w_Ep _) (Ep_V1 _ _ (w_Ep _)) (w_eig _)
      (V1w_eig x t) h2
    have e : ⟪w (t - x), V1 x (w t)⟫_ℂ = H x t := rfl
    rw [e] at h3
    have h4 := congrArg (fun v => ‖v‖) h3
    simp only [V1_norm, norm_smul, norm_div] at h4
    have h5 : ‖⟪w (t - x), w (t - x)⟫_ℂ‖ = ‖w (t - x)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      congr 1
      simp
    rw [h5] at h4
    have h6 : ‖w (t - x)‖ ≠ 0 := norm_ne_zero_iff.mpr h2
    rw [h4]; field_simp
  have T_sub : ∀ (j t : ℤ), w t ≠ 0 → w (t - j * d) ≠ 0 := by
    intro j t ht
    rw [hsupp_w] at ht ⊢
    have e : t - j * d - t0 = (t - t0) - j * d := by ring
    rw [e]
    exact dvd_sub ht (dvd_mul_left _ _)
  have Tt : ∀ t, w t ≠ 0 → H (d : ℤ) t = H (d : ℤ) t0 := by
    intro t ht
    have h := (hsupp_w t).mp ht
    have h2 := Hd_const _ h t0
    rwa [add_sub_cancel] at h2
  have T2t : ∀ t, w t ≠ 0 → H (2 * d) t = H (2 * d) t0 := by
    intro t ht
    obtain ⟨j, hj⟩ := (hsupp_w t).mp ht
    have h2 : H (2 * d) (t0 + j * d) = H (2 * d) t0 := (H2d.int_mul j) t0
    have e : t0 + j * d = t := by linear_combination -hj
    rwa [e] at h2
  have norm_const : ∀ t, w t ≠ 0 → ‖w t‖ = ‖w t0‖ := by
    have c1 : ∀ t, w t ≠ 0 → ‖w t‖ * ‖w (t - d)‖ = ‖H (d : ℤ) t0‖ := by
      intro t ht
      have h1 : w (t - d) ≠ 0 := by simpa using T_sub 1 t ht
      rw [← Hnorm _ t ht h1, Tt t ht]
    have c2 : ∀ t, w t ≠ 0 → ‖w t‖ * ‖w (t - 2 * d)‖ = ‖H (2 * d) t0‖ := by
      intro t ht
      have h1 : w (t - 2 * d) ≠ 0 := T_sub 2 t ht
      rw [← Hnorm _ t ht h1, T2t t ht]
    have sq : ∀ t, w t ≠ 0 → ‖w t‖ ^ 2 = ‖H (2 * d) t0‖ := by
      intro t ht
      have h1 : w (t - d) ≠ 0 := by simpa using T_sub 1 t ht
      have a1 := c1 t ht
      have a2 := c1 (t - d) h1
      rw [show t - d - d = t - 2 * (d : ℤ) by ring] at a2
      have h3 : ‖w (t - 2 * d)‖ = ‖w t‖ := by
        have h4 : ‖w (t - d)‖ ≠ 0 := norm_ne_zero_iff.mpr h1
        refine mul_left_cancel₀ h4 ?_
        rw [a2, ← a1, mul_comm]
      rw [sq, ← c2 t ht, h3]
    intro t ht
    have h := (sq t ht).trans (sq t0 ht0).symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  set ρ : ℝ := ‖w t0‖ with hρ
  -- the components in the range `[0, m)`
  set t1 : ℕ := (t0 % d).toNat with ht1
  have ht1d : (t1 : ℤ) = t0 % d :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd0.ne'))
  have ht1lt : t1 < d := by
    have := Int.emod_lt_of_pos t0 (by exact_mod_cast hd0 : (0 : ℤ) < d)
    omega
  have himg : (Finset.range m).filter (fun t : ℕ => w t ≠ 0) =
      (Finset.range n).image (fun i => t1 + i * d) := by
    have hiff : ∀ t : ℕ, w t ≠ 0 ↔ t % d = t1 := by
      intro t
      rw [hsupp_w]
      constructor
      · intro h
        have h2 : (t : ℤ) % d = t0 % d := (Int.modEq_iff_dvd.mpr h).symm
        have h3 : (((t % d : ℕ)) : ℤ) = (t1 : ℤ) := by rw [ht1d, ← h2, Int.natCast_emod]
        exact_mod_cast h3
      · intro h
        have h2 : (t : ℤ) % d = t0 % d := by rw [← Int.natCast_emod, h, ht1d]
        exact Int.ModEq.dvd h2.symm
    ext t
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t / d, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (hmdn ▸ h1)
      · rw [← h2, mul_comm]; exact Nat.mod_add_div t d
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht1lt]⟩
      have h1 : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right _ hi
      rw [hmdn, mul_comm d]
      nlinarith
  have hinj : Set.InjOn (fun i => t1 + i * d) (Finset.range n) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hd0 (Nat.add_left_cancel h)
  have sumT : ∀ f : ℕ → ℂ, (∀ t ∈ Finset.range m, w t = 0 → f t = 0) →
      ∑ t ∈ Finset.range m, f t = ∑ i ∈ Finset.range n, f (t1 + i * d) := by
    intro f hf
    rw [← Finset.sum_filter_of_ne (p := fun t : ℕ => w t ≠ 0)
      (fun t ht hne h0 => hne (hf t ht h0)), himg, Finset.sum_image hinj]
  have w_at : ∀ i : ℕ, w ((t1 + i * d : ℕ) : ℤ) ≠ 0 := by
    intro i
    rw [hsupp_w]
    have h : (d : ℤ) ∣ (t1 : ℤ) - t0 := by
      rw [ht1d]
      refine ⟨-(t0 / d), ?_⟩
      rw [Int.emod_def]; ring
    have e : ((t1 + i * d : ℕ) : ℤ) - t0 = ((t1 : ℤ) - t0) + i * d := by push_cast; ring
    rw [e]
    exact dvd_add h (dvd_mul_left _ _)
  have hρn : (n : ℝ) * ρ ^ 2 = 1 := by
    have h1 : ⟪u, u⟫_ℂ = ∑ t ∈ Finset.range m, ⟪w t, w t⟫_ℂ := by
      conv_lhs => rw [← w_sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [inner_sum, Finset.sum_eq_single t]
      · intro t' ht' hne
        refine w_orth t t' (fun h => hne ?_) _ _ (w_eig _) (w_eig _)
        have h2 := Finset.mem_range.mp ht
        have h3 := Finset.mem_range.mp ht'
        have h4 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
      · intro h; exact absurd ht h
    rw [sumT _ (fun t _ h => by rw [h, inner_zero_left])] at h1
    have h2 : ∀ i : ℕ, ⟪w ((t1 + i * d : ℕ) : ℤ), w ((t1 + i * d : ℕ) : ℤ)⟫_ℂ =
        ((ρ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [inner_self_eq_norm_sq_to_K, norm_const _ (w_at i)]
      push_cast; rfl
    rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_range,
      inner_self_eq_norm_sq_to_K, hu] at h1
    have h3 : ((1 : ℝ) : ℂ) = (((n : ℝ) * ρ ^ 2 : ℝ) : ℂ) := by
      rw [nsmul_eq_mul] at h1
      push_cast at h1 ⊢
      simpa using h1
    exact (Complex.ofReal_injective h3).symm
  -- `V1 d` is a multiple of the shift
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mpr ht0
  set h0 : ℂ := H (d : ℤ) t0 with hh0
  set μ : ℂ := h0 / ((ρ ^ 2 : ℝ) : ℂ) with hμ
  have hμn : ‖μ‖ = 1 := by
    have h1 : w (t0 - d) ≠ 0 := by simpa using T_sub 1 t0 ht0
    have h2 : ‖h0‖ = ρ ^ 2 := by
      rw [hh0, Hnorm _ t0 ht0 h1, norm_const _ h1, sq]
    rw [hμ, norm_div, h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      div_self (pow_ne_zero _ hρ0)]
  have hμ0 : μ ≠ 0 := fun h => by rw [h, norm_zero] at hμn; exact zero_ne_one hμn
  have shift1 : ∀ t, w t ≠ 0 → V1 d (w t) = μ • w (t - d) := by
    intro t ht
    have h1 : w (t - d) ≠ 0 := by simpa using T_sub 1 t ht
    have h3 := parallel (t - d) (w (t - d)) (V1 d (w t)) (w_Ep _) (Ep_V1 _ _ (w_Ep _)) (w_eig _)
      (V1w_eig d t) h1
    have e : ⟪w (t - d), V1 d (w t)⟫_ℂ = h0 := by
      have : H (d : ℤ) t = h0 := Tt t ht
      exact this
    rw [e] at h3
    rw [h3, hμ]
    congr 2
    rw [inner_self_eq_norm_sq_to_K, norm_const _ h1]
    push_cast; rfl
  have shift : ∀ (j t : ℤ), w t ≠ 0 → V1 (j * d) (w t) = μ ^ j • w (t - j * d) := by
    intro j
    induction j using Int.induction_on with
    | zero => intro t _; rw [zero_mul, V1_zero, zpow_zero, one_smul, sub_zero]
    | succ k ih =>
      intro t ht
      have h1 := T_sub k t ht
      rw [show ((k : ℤ) + 1) * d = d + k * d by ring, ← V1_add, ih t ht, map_smul,
        shift1 _ h1, smul_smul, zpow_add₀ hμ0, zpow_one]
      congr 2
      ring
    | pred k ih =>
      intro t ht
      have h1 : w (t - (-(k : ℤ) - 1) * d) ≠ 0 := T_sub _ t ht
      have h2 := T_sub (-(k : ℤ)) t ht
      have h3 : V1 (-d) (w (t - -(k : ℤ) * d)) = μ⁻¹ • w (t - (-(k : ℤ) - 1) * d) := by
        have h4 := shift1 _ h1
        have h5 : t - (-(k : ℤ) - 1) * d - d = t - -(k : ℤ) * d := by ring
        rw [h5] at h4
        have h6 := congrArg (V1 (-d)) h4
        rw [V1_add, neg_add_cancel, V1_zero, map_smul] at h6
        rw [eq_inv_smul_iff₀ hμ0]
        exact h6.symm
      rw [show (-(k : ℤ) - 1) * d = -d + -(k : ℤ) * d by ring, ← V1_add, ih t ht, map_smul, h3,
        smul_smul, show (-(k : ℤ) - 1) = -(k : ℤ) + -1 by ring, zpow_add₀ hμ0, zpow_neg_one]
      congr 2
      ring
  -- the values of `|B x z|`
  have B_val : ∀ x z : ℤ, ‖B x z‖ = 0 ∨ ‖B x z‖ = 1 := by
    intro x z
    by_cases hx : (d : ℤ) ∣ x
    swap
    · left
      have h : ∀ t : ℤ, H x t = 0 := by
        intro t
        by_contra h
        obtain ⟨h1, h2⟩ := H_zero x t h
        rw [hsupp_w] at h1 h2
        refine hx ?_
        have := dvd_sub h1 h2
        rwa [show t - t0 - (t - x - t0) = x by ring] at this
      have : B x z = 0 := by
        simp only [hB]
        exact Finset.sum_eq_zero (fun t _ => by rw [h, mul_zero])
      rw [this, norm_zero]
    obtain ⟨j, hj⟩ := hx
    have hxj : x = j * d := by rw [hj, mul_comm]
    have Hval : ∀ i : ℕ, H x ((t1 + i * d : ℕ) : ℤ) = μ ^ j * ((ρ ^ 2 : ℝ) : ℂ) := by
      intro i
      have h1 := w_at i
      have h2 := T_sub j _ h1
      simp only [hH]
      rw [hxj, shift j _ h1, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_const _ h2]
      push_cast; rfl
    have hsum : B x z = μ ^ j * ((ρ ^ 2 : ℝ) : ℂ) * (ζ ^ ((t1 : ℤ) * z) *
        ∑ i ∈ Finset.range n, (ζ ^ ((d : ℤ) * z)) ^ i) := by
      simp only [hB]
      rw [sumT _ (fun t _ h => by
        have h2 : H x t = 0 := by simp only [hH, h, map_zero, inner_zero_right]
        rw [h2, mul_zero]), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Hval]
      have e : ζ ^ (((t1 + i * d : ℕ) : ℤ) * z) =
          ζ ^ ((t1 : ℤ) * z) * (ζ ^ ((d : ℤ) * z)) ^ i := by
        rw [← zpow_natCast (ζ ^ ((d : ℤ) * z)), ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1; push_cast; ring
      rw [e]; ring
    have hpow : (ζ ^ ((d : ℤ) * z)) ^ n = 1 := by
      rw [← zpow_natCast (ζ ^ ((d : ℤ) * z)), ← zpow_mul]
      refine (hζ1 _).mpr ⟨z, ?_⟩
      have h4 : (m : ℤ) = d * n := by exact_mod_cast hmdn
      rw [h4]; ring
    by_cases h1 : ζ ^ ((d : ℤ) * z) = 1
    · right
      rw [hsum, h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [norm_mul, norm_mul, norm_mul, norm_zpow, hμn, one_zpow, one_mul, norm_zpow, hζ, norm_ph,
        one_zpow, one_mul, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      exact hρn
    · left
      rw [hsum, geom_sum_eq h1, hpow, sub_self, zero_div, mul_zero, mul_zero, norm_zero]
  -- conclusion
  intro k
  by_cases hk : R.amp u k = 0
  · left; rw [hk, norm_zero]
  obtain ⟨x, z, l, hl, hkk⟩ := hdecomp k (suppS k hk)
  have h := R.norm_amp_add_of_eigen hl (R.eigen_of_norm_amp hu hl) (x • v₁ + z • v₂)
  rw [← hkk, amp_B] at h
  rw [h]
  exact B_val x z

end HeisRep

end SQ
