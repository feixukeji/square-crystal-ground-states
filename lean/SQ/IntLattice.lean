import SQ.Radial
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Plane lattices with integral squared norms
-/

open scoped RealInnerProductSpace

namespace SQ

/-- Reduction of a positive binary form of discriminant `-4` to `x² + y²`. -/
lemma int_form_reduce (a b c : ℤ) (h : 4 * a * c - b * b = 4) (ha : 0 < a) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ a * p * p + b * p * r + c * r * r = 1 ∧
      a * q * q + b * q * s + c * s * s = 1 ∧
      2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s = 0 := by
  induction hn : a.toNat using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    -- translate so that `-a < b' ≤ a`
    set k := (b + a - 1) / (2 * a) with hk
    set b' := b - 2 * a * k with hb'
    set c' := c - b * k + a * k * k with hc'
    have hb1 : -a ≤ b' ∧ b' ≤ a := by
      have h1 := Int.ediv_mul_add_emod (b + a - 1) (2 * a)
      have h2 := Int.emod_nonneg (b + a - 1) (by omega : (2 * a) ≠ 0)
      have h3 := Int.emod_lt_of_pos (b + a - 1) (by omega : (0 : ℤ) < 2 * a)
      rw [← hk] at h1
      have h4 : b' = (b + a - 1) % (2 * a) - a + 1 := by
        rw [hb']; linear_combination -h1
      omega
    have hdisc : 4 * a * c' - b' * b' = 4 := by
      rw [hb', hc']; linear_combination h
    have hc0 : 0 < c' := by
      have h1 : 0 < 4 * a * c' := by nlinarith [mul_self_nonneg b']
      by_contra h2
      push Not at h2
      nlinarith
    rcases lt_or_ge c' a with hlt | hge
    · obtain ⟨p, q, r, s, h1, h2, h3, h4⟩ :=
        ih c'.toNat (by omega) c' (-b') a (by linear_combination hdisc) hc0 rfl
      -- basis change `(x, y) ↦ (y, -x)` followed by the translation
      refine ⟨-r - k * p, -s - k * q, p, q, ?_, ?_, ?_, ?_⟩
      · linear_combination h1
      · rw [← h2, hb', hc']; ring
      · rw [← h3, hb', hc']; ring
      · rw [← h4, hb', hc']; ring
    · have hsq : b' * b' ≤ a * a := by
        nlinarith [mul_nonneg (by omega : 0 ≤ a - b') (by omega : 0 ≤ a + b')]
      have ha1 : a = 1 := by
        have h1 : a * a ≤ a * c' := mul_le_mul_of_nonneg_left hge ha.le
        have h2 : 3 * (a * a) ≤ 4 := by nlinarith
        nlinarith
      subst ha1
      have hb0 : b' = 0 := by
        have h1 : -1 ≤ b' := hb1.1
        have h2 : b' ≤ 1 := hb1.2
        have h3 : b' ≠ 1 := fun h3 => by rw [h3] at hdisc; omega
        have h4 : b' ≠ -1 := fun h4 => by rw [h4] at hdisc; omega
        omega
      have hc1 : c' = 1 := by rw [hb0] at hdisc; omega
      have hbk : b = 2 * k := by omega
      have hck : c = 1 + k * k := by
        have : c' = c - b * k + 1 * k * k := hc'
        rw [hc1, hbk] at this
        linear_combination -this
      refine ⟨1, -k, 0, 1, by ring, by ring, ?_, ?_⟩
      · rw [hbk, hck]; ring
      · rw [hbk, hck]; ring

/-- Oriented area of the parallelogram. -/
noncomputable def wedge (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma cellArea_eq_wedge (B : Module.Basis (Fin 2) ℝ Plane) :
    cellArea B = |wedge (B 0) (B 1)| := rfl

lemma inner_plane (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma wedge_sq (x y : Plane) : wedge x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_plane, wedge]
  ring

lemma wedge_comb (x y : Plane) (p q r s : ℝ) :
    wedge (p • x + r • y) (q • x + s • y) = (p * s - q * r) * wedge x y := by
  simp [wedge]
  ring

section Basis

variable (B : Module.Basis (Fin 2) ℝ Plane)

/-- `v` consists of points pairwise incongruent modulo the lattice of `B`. -/
def Incongruent {ι : Type*} (v : ι → Plane) : Prop :=
  ∀ i j (k : Fin 2 → ℤ), v i - v j = latVec B k → i = j

/-- Data of a lattice `L ⊇ Λ` whose squared norms are integers. -/
structure IntBasis (L : Submodule ℤ Plane) where
  e : Module.Basis (Fin 2) ℤ L
  a : ℤ
  b : ℤ
  c : ℤ
  ha : ‖(e 0 : Plane)‖ ^ 2 = a
  hb : 2 * ⟪(e 0 : Plane), (e 1 : Plane)⟫ = b
  hc : ‖(e 1 : Plane)‖ ^ 2 = c
  M : Matrix (Fin 2) (Fin 2) ℤ
  hM : ∀ j, B j = (M 0 j : ℝ) • (e 0 : Plane) + (M 1 j : ℝ) • (e 1 : Plane)

variable {B}

lemma IntBasis.coe_eq {L : Submodule ℤ Plane} (D : IntBasis B L) (x : L) :
    (x : Plane) = (D.e.repr x 0 : ℝ) • (D.e 0 : Plane) + (D.e.repr x 1 : ℝ) • (D.e 1 : Plane) := by
  have h := D.e.sum_repr x
  rw [Fin.sum_univ_two] at h
  conv_lhs => rw [← h]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]

lemma IntBasis.area_eq {L : Submodule ℤ Plane} (D : IntBasis B L) :
    cellArea B = |(D.M.det : ℝ)| * |wedge (D.e 0 : Plane) (D.e 1 : Plane)| := by
  rw [cellArea_eq_wedge, D.hM 0, D.hM 1, wedge_comb, abs_mul, Matrix.det_fin_two]
  push_cast
  rfl

lemma IntBasis.M_det_ne {L : Submodule ℤ Plane} (D : IntBasis B L) : D.M.det ≠ 0 := by
  intro h
  have := D.area_eq
  rw [h] at this
  simp only [Int.cast_zero, abs_zero, zero_mul] at this
  exact (cellArea_pos B).ne' this

lemma IntBasis.disc_eq {L : Submodule ℤ Plane} (D : IntBasis B L) :
    4 * wedge (D.e 0 : Plane) (D.e 1 : Plane) ^ 2 = ((4 * D.a * D.c - D.b * D.b : ℤ) : ℝ) := by
  rw [wedge_sq, D.ha, D.hc]
  push_cast
  rw [← D.hb]
  ring

lemma IntBasis.wedge_ne {L : Submodule ℤ Plane} (D : IntBasis B L) :
    wedge (D.e 0 : Plane) (D.e 1 : Plane) ≠ 0 := by
  intro h
  have := D.area_eq
  rw [h, abs_zero, mul_zero] at this
  exact (cellArea_pos B).ne' this

lemma IntBasis.disc_ge {L : Submodule ℤ Plane} (D : IntBasis B L) :
    3 ≤ 4 * D.a * D.c - D.b * D.b := by
  have h1 : (0 : ℝ) < 4 * wedge (D.e 0 : Plane) (D.e 1 : Plane) ^ 2 := by
    have := D.wedge_ne; positivity
  rw [D.disc_eq] at h1
  have h2 : 0 < 4 * D.a * D.c - D.b * D.b := by exact_mod_cast h1
  have h3 : (4 * D.a * D.c - D.b * D.b) % 4 = 0 ∨ (4 * D.a * D.c - D.b * D.b) % 4 = 3 := by
    have e : (4 * D.a * D.c - D.b * D.b) % 4 = (-(D.b * D.b)) % 4 := by
      rw [show 4 * D.a * D.c - D.b * D.b = -(D.b * D.b) + (D.a * D.c) * 4 by ring,
        Int.add_mul_emod_self_right]
    rcases Int.even_or_odd D.b with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [e, hm, show -((m + m) * (m + m)) = 0 + (-(m * m)) * 4 by ring,
        Int.add_mul_emod_self_right]
      rfl
    · right
      rw [e, hm, show -((2 * m + 1) * (2 * m + 1)) = 3 + (-(m * m + m + 1)) * 4 by ring,
        Int.add_mul_emod_self_right]
      rfl
  omega

/-- A lattice containing `Λ` with integral squared norms has an integral basis. -/
lemma exists_intBasis (L : Submodule ℤ Plane) (hB : ∀ j, B j ∈ L)
    (hL : ∀ x ∈ L, ∃ n : ℤ, ‖x‖ ^ 2 = n) : Nonempty (IntBasis B L) := by
  have hdisc : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have h : ({0} : Set L) = (fun x : L => (x : Plane)) ⁻¹' Metric.ball 0 1 := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro rfl; simp
      · intro hx
        obtain ⟨n, hn⟩ := hL x x.2
        have h1 : (n : ℝ) < 1 := by
          rw [← hn]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
        have h2 : (0 : ℝ) ≤ n := by rw [← hn]; positivity
        have h3 : n = 0 := by
          have : n < 1 := by exact_mod_cast h1
          have : 0 ≤ n := by exact_mod_cast h2
          omega
        rw [h3, Int.cast_zero] at hn
        exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn))
    rw [h]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hlat : IsZLattice ℝ L := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← B.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact hB j
  have hrank : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  set e := Module.finBasisOfFinrankEq ℤ L hrank with he
  obtain ⟨a, ha⟩ := hL _ (e 0).2
  obtain ⟨c, hc⟩ := hL _ (e 1).2
  obtain ⟨s, hs⟩ := hL _ (e 0 + e 1).2
  have hb : 2 * ⟪(e 0 : Plane), (e 1 : Plane)⟫ = ((s - a - c : ℤ) : ℝ) := by
    have h := norm_add_sq_real (e 0 : Plane) (e 1 : Plane)
    rw [Submodule.coe_add] at hs
    rw [hs, ha, hc] at h
    push_cast
    linarith
  have hM : ∀ j, B j = (e.repr ⟨B j, hB j⟩ 0 : ℝ) • (e 0 : Plane)
      + (e.repr ⟨B j, hB j⟩ 1 : ℝ) • (e 1 : Plane) := by
    intro j
    have h := e.sum_repr ⟨B j, hB j⟩
    rw [Fin.sum_univ_two] at h
    have h2 := congrArg (fun x : L => (x : Plane)) h
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at h2
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact h2.symm
  exact ⟨{
    e := e
    a := a
    b := s - a - c
    c := c
    ha := ha
    hb := hb
    hc := hc
    M := Matrix.of (fun i j => e.repr ⟨B j, hB j⟩ i)
    hM := hM }⟩

/-! ### Counting cosets -/

/-- The sublattice `m Λ` inside `L`. -/
noncomputable def IntBasis.sub {L : Submodule ℤ Plane} (D : IntBasis B L) (m : ℤ)
    (hB : ∀ j, B j ∈ L) : Submodule ℤ L :=
  Submodule.span ℤ (Set.range (fun j : Fin 2 => m • (⟨B j, hB j⟩ : L)))

lemma IntBasis.card_quot {L : Submodule ℤ Plane} (D : IntBasis B L) {m : ℤ} (hm : m ≠ 0)
    (hB : ∀ j, B j ∈ L) :
    Nat.card (L ⧸ D.sub m hB) = (m ^ 2 * D.M.det).natAbs := by
  set v : Fin 2 → L := fun j => m • (⟨B j, hB j⟩ : L) with hv
  have hcoe : ∀ j, ((v j : L) : Plane) = (m : ℝ) • B j := by
    intro j
    simp only [hv, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
  have hli : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℝ (fun j => (m : ℝ) • B j) := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      exact B.linearIndependent.units_smul (fun _ => Units.mk0 (m : ℝ) hm')
    have h2 : LinearIndependent ℤ (fun j => (m : ℝ) • B j) :=
      h1.restrict_scalars (by
        intro a b hab
        simpa using hab)
    refine LinearIndependent.of_comp L.subtype ?_
    have e : (L.subtype : L → Plane) ∘ v = fun j => (m : ℝ) • B j := funext hcoe
    rw [e]; exact h2
  set bN : Module.Basis (Fin 2) ℤ (D.sub m hB) := Module.Basis.span hli with hbN
  have : Module.Free ℤ L := Module.Free.of_basis D.e
  have : Module.Finite ℤ L := Module.Finite.of_basis D.e
  have h := Submodule.natAbs_det_basis_change D.e (D.sub m hB) bN
  rw [← h]
  congr 1
  have e : ((↑) ∘ bN : Fin 2 → L) = v := by
    funext j
    exact congrArg Subtype.val (Module.Basis.span_apply hli j)
  have hrepr : ∀ i j, D.e.repr (v j) i = m * D.M i j := by
    intro i j
    have h1 : v j = (m * D.M 0 j) • D.e 0 + (m * D.M 1 j) • D.e 1 := by
      refine Subtype.ext ?_
      rw [hcoe, D.hM j]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
      push_cast
      module
    rw [h1, map_add, map_smul, map_smul, D.e.repr_self, D.e.repr_self]
    fin_cases i <;> simp
  rw [e, Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, hrepr]
  ring

lemma IntBasis.mem_sub_one {L : Submodule ℤ Plane} (D : IntBasis B L) (hB : ∀ j, B j ∈ L)
    (x : L) : x ∈ D.sub 1 hB ↔ ∃ k : Fin 2 → ℤ, (x : Plane) = latVec B k := by
  unfold IntBasis.sub
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr (fun k => ?_)
  rw [Fin.sum_univ_two, one_smul, one_smul]
  constructor
  · intro h
    rw [← h]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, latVec, Int.cast_smul_eq_zsmul]
  · intro h
    refine Subtype.ext ?_
    rw [h]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, latVec, Int.cast_smul_eq_zsmul]

lemma IntBasis.finite_quot {L : Submodule ℤ Plane} (D : IntBasis B L) {m : ℤ} (hm : m ≠ 0)
    (hB : ∀ j, B j ∈ L) : Finite (L ⧸ D.sub m hB) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [D.card_quot hm hB]
  exact Int.natAbs_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hm) D.M_det_ne)

/-- Incongruent points of `L` are at most `[L : Λ]`; if exactly that many, they represent all
classes. -/
lemma IntBasis.count {L : Submodule ℤ Plane} (D : IntBasis B L) (hB : ∀ j, B j ∈ L)
    {n : ℕ} (v : Fin n → L) (hv : Incongruent B (fun i => (v i : Plane))) :
    n ≤ D.M.det.natAbs ∧
      (n = D.M.det.natAbs → ∀ x ∈ L, ∃ i k, x = (v i : Plane) + latVec B k) := by
  have := D.finite_quot one_ne_zero hB
  have hinj : Function.Injective
      (fun i => (Submodule.Quotient.mk (v i) : L ⧸ D.sub 1 hB)) := by
    intro i j hij
    rw [Submodule.Quotient.eq, D.mem_sub_one hB] at hij
    obtain ⟨k, hk⟩ := hij
    exact hv i j k (by simpa using hk)
  have hcard : Nat.card (L ⧸ D.sub 1 hB) = D.M.det.natAbs := by
    rw [D.card_quot one_ne_zero hB, one_pow, one_mul]
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, hcard] at h1
  refine ⟨h1, fun hn x hx => ?_⟩
  have hbij : Function.Bijective
      (fun i => (Submodule.Quotient.mk (v i) : L ⧸ D.sub 1 hB)) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    rw [Nat.card_fin, hcard, hn]
  obtain ⟨i, hi⟩ := hbij.2 (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [eq_comm, Submodule.Quotient.eq, D.mem_sub_one hB] at hi
  obtain ⟨k, hk⟩ := hi
  refine ⟨i, k, ?_⟩
  rw [Submodule.coe_sub] at hk
  rw [← hk]; abel

/-- The hexagonal case: parity allows at most three quarters of the classes. -/
lemma IntBasis.count_hex {L : Submodule ℤ Plane} (D : IntBasis B L) (hB : ∀ j, B j ∈ L)
    {n : ℕ} (v : Fin n → L) (hv : Incongruent B (fun i => (v i : Plane)))
    (hdisc : 4 * D.a * D.c - D.b * D.b = 3) (w : Plane)
    (hw : ∀ x ∈ L, ∃ m : ℤ, 2 * ⟪x, w⟫ = m)
    (hpar : ∀ i (k : Fin 2 → ℤ), ∃ m : ℤ,
      ‖(v i : Plane) + latVec B k‖ ^ 2 - 2 * ⟪(v i : Plane) + latVec B k, w⟫ = 2 * m) :
    4 * n ≤ 3 * D.M.det.natAbs := by
  classical
  have hfin := D.finite_quot two_ne_zero hB
  have := Fintype.ofFinite (L ⧸ D.sub 2 hB)
  -- the parity map
  set ψ : L →+ ZMod 2 × ZMod 2 :=
    { toFun := fun x => ((D.e.repr x 0 : ZMod 2), (D.e.repr x 1 : ZMod 2))
      map_zero' := by simp
      map_add' := fun x y => by simp } with hψ
  have hψsub : (D.sub 2 hB).toAddSubgroup ≤ ψ.ker := by
    intro x hx
    rw [Submodule.mem_toAddSubgroup] at hx
    unfold IntBasis.sub at hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨k, hk⟩ := hx
    have h2 : x = (2 : ℤ) • (∑ j, k j • (⟨B j, hB j⟩ : L)) := by
      rw [← hk, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)
    rw [AddMonoidHom.mem_ker, h2]
    have h3 : ∀ y : L, ψ ((2 : ℤ) • y) = 0 := by
      intro y
      rw [map_zsmul, two_zsmul]
      exact CharTwo.add_self_eq_zero _
    exact h3 _
  set ψq : L ⧸ D.sub 2 hB →+ ZMod 2 × ZMod 2 :=
    QuotientAddGroup.lift (D.sub 2 hB).toAddSubgroup ψ hψsub with hψq
  have hψmk : ∀ x : L, ψq (Submodule.Quotient.mk x) = ψ x := fun _ => rfl
  have hψsurj : Function.Surjective ψq := by
    intro t
    refine ⟨Submodule.Quotient.mk ((t.1.val : ℤ) • D.e 0 + (t.2.val : ℤ) • D.e 1), ?_⟩
    rw [hψmk]
    simp [hψ, Prod.ext_iff]
  -- the admissible classes
  obtain ⟨α, hα⟩ := hw _ (D.e 0).2
  obtain ⟨β, hβ⟩ := hw _ (D.e 1).2
  set T : Finset (ZMod 2 × ZMod 2) := Finset.univ.filter (fun t =>
    t.1 * t.1 + t.1 * t.2 + t.2 * t.2 = (α : ZMod 2) * t.1 + (β : ZMod 2) * t.2) with hT
  have hTcard : T.card ≤ 3 := by
    have key : ∀ α β : ZMod 2, (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 =>
        t.1 * t.1 + t.1 * t.2 + t.2 * t.2 = α * t.1 + β * t.2)).card ≤ 3 := by decide
    exact key _ _
  -- parities of `a, b, c`
  have hbodd : Odd D.b := by
    rcases Int.even_or_odd D.b with ⟨m, hm⟩ | h
    · have : 4 * D.a * D.c - D.b * D.b = (D.a * D.c - m * m) * 4 := by rw [hm]; ring
      omega
    · exact h
  have hacodd : Odd (D.a * D.c) := by
    obtain ⟨m, hm⟩ := hbodd
    have h1 : 4 * (D.a * D.c) = (m * m + m + 1) * 4 := by
      rw [hm] at hdisc; linear_combination hdisc
    have h2 : D.a * D.c = m * m + m + 1 := by omega
    rw [h2]
    have : Even (m * (m + 1)) := Int.even_mul_succ_self m
    obtain ⟨r, hr⟩ := this
    exact ⟨r, by linear_combination hr⟩
  have hcast : ∀ z : ℤ, Odd z → (z : ZMod 2) = 1 := by
    rintro z ⟨m, rfl⟩
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have haodd := hcast _ (Int.Odd.of_mul_left hacodd)
  have hcodd := hcast _ (Int.Odd.of_mul_right hacodd)
  have hbo := hcast _ hbodd
  -- every translate is admissible
  have hmem : ∀ (i : Fin n) (k : Fin 2 → ℤ) (x : L),
      (x : Plane) = (v i : Plane) + latVec B k → ψ x ∈ T := by
    intro i k x hx
    obtain ⟨m, hm⟩ := hpar i k
    rw [← hx] at hm
    set p := D.e.repr x 0 with hp
    set q := D.e.repr x 1 with hq
    have hxx : (x : Plane) = (p : ℝ) • (D.e 0 : Plane) + (q : ℝ) • (D.e 1 : Plane) := D.coe_eq x
    have hQ : ‖(x : Plane)‖ ^ 2 = ((D.a * p * p + D.b * p * q + D.c * q * q : ℤ) : ℝ) := by
      rw [hxx, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
        real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, D.ha, D.hc]
      push_cast
      rw [← D.hb]
      ring
    have hL2 : 2 * ⟪(x : Plane), w⟫ = ((p * α + q * β : ℤ) : ℝ) := by
      rw [hxx, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      push_cast
      rw [← hα, ← hβ]
      ring
    rw [hQ, hL2] at hm
    have hm' : (D.a * p * p + D.b * p * q + D.c * q * q) - (p * α + q * β) = 2 * m := by
      exact_mod_cast hm
    have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) hm'
    push_cast at h2
    rw [haodd, hbo, hcodd, show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_eq_zero] at h2
    simp only [hT, hψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_filter, Finset.mem_univ,
      true_and, ← hp, ← hq]
    linear_combination h2
  -- the `4 n` distinct classes
  set f : Fin n × (Fin 2 → Fin 2) → L ⧸ D.sub 2 hB := fun z =>
    Submodule.Quotient.mk (v z.1 + ∑ j, ((z.2 j).val : ℤ) • (⟨B j, hB j⟩ : L)) with hf
  have hcoe : ∀ z : Fin n × (Fin 2 → Fin 2),
      ((v z.1 + ∑ j, ((z.2 j).val : ℤ) • (⟨B j, hB j⟩ : L) : L) : Plane) =
        (v z.1 : Plane) + latVec B (fun j => ((z.2 j).val : ℤ)) := by
    intro z
    rw [Fin.sum_univ_two]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, latVec, Int.cast_smul_eq_zsmul]
  have hfinj : Function.Injective f := by
    rintro ⟨i, ε⟩ ⟨j, ε'⟩ h
    simp only [hf] at h
    rw [Submodule.Quotient.eq] at h
    unfold IntBasis.sub at h
    rw [Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨k, hk⟩ := h
    have h2 := congrArg (fun x : L => (x : Plane)) hk
    simp only [Submodule.coe_sub] at h2
    rw [hcoe ⟨i, ε⟩, hcoe ⟨j, ε'⟩, Fin.sum_univ_two] at h2
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ] at h2
    -- incongruence
    have h3 : (v i : Plane) - v j = latVec B (fun l => 2 * k l - (ε l).val + (ε' l).val) := by
      have e : (v i : Plane) - v j =
          ((v i : Plane) + latVec B (fun l => ((ε l).val : ℤ)) -
            ((v j : Plane) + latVec B (fun l => ((ε' l).val : ℤ))))
          - latVec B (fun l => ((ε l).val : ℤ)) + latVec B (fun l => ((ε' l).val : ℤ)) := by
        abel
      rw [e, ← h2]
      simp only [latVec]
      push_cast
      module
    have hij := hv i j _ h3
    subst hij
    rw [sub_self] at h3
    have h4 := Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun l => ((2 * k l - (ε l).val + (ε' l).val : ℤ) : ℝ))
      (by rw [Fin.sum_univ_two]; exact h3.symm)
    have h5 : ε = ε' := by
      funext l
      have h6 : 2 * k l - (ε l).val + (ε' l).val = 0 := by exact_mod_cast h4 l
      have h7 := (ε l).isLt
      have h8 := (ε' l).isLt
      exact Fin.ext (by omega)
    rw [h5]
  -- count
  have hcardq : Fintype.card (L ⧸ D.sub 2 hB) = 4 * D.M.det.natAbs := by
    rw [← Nat.card_eq_fintype_card, D.card_quot two_ne_zero hB, Int.natAbs_mul]
    norm_num
  set K := (Finset.univ.filter (fun g : L ⧸ D.sub 2 hB => ψq g = 0)).card with hK
  have hfib : ∀ t, (Finset.univ.filter (fun g : L ⧸ D.sub 2 hB => ψq g = t)).card = K := by
    intro t
    exact AddMonoidHom.card_fiber_eq_of_mem_range ψq (hψsurj t) (hψsurj 0)
  have hsum : ∀ S : Finset (ZMod 2 × ZMod 2),
      (Finset.univ.filter (fun g : L ⧸ D.sub 2 hB => ψq g ∈ S)).card = S.card * K := by
    intro S
    rw [← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_congr rfl (fun t _ => hfib t),
      Finset.sum_const, smul_eq_mul]
  have h4K : 4 * K = 4 * D.M.det.natAbs := by
    have h := hsum Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h
    rw [hcardq, Fintype.card_prod, ZMod.card] at h
    omega
  have hn : n * 4 ≤ T.card * K := by
    have h1 : (Finset.univ.image f).card = n * 4 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
      norm_num
    rw [← h1, ← hsum T]
    refine Finset.card_le_card (fun g hg => ?_)
    rw [Finset.mem_image] at hg
    obtain ⟨z, -, rfl⟩ := hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [hf]
    rw [hψmk]
    exact hmem z.1 _ _ (hcoe z)
  have h2 : T.card * K ≤ 3 * K := Nat.mul_le_mul_right _ hTcard
  omega

end Basis

/-- An integral lattice of area one is a rotated copy of `ℤ²`. -/
lemma IntBasis.exists_isometry {B : Module.Basis (Fin 2) ℝ Plane} {L : Submodule ℤ Plane}
    (D : IntBasis B L) (hdisc : 4 * D.a * D.c - D.b * D.b = 4) :
    ∃ φ : Plane ≃ₗᵢ[ℝ] Plane, ∀ x, x ∈ L ↔ ∃ m : Fin 2 → ℤ, x = φ (intVec m) := by
  have ha : 0 < D.a := by
    have h1 : (0 : ℝ) < (D.a : ℝ) := by
      rw [← D.ha]
      have h2 : (D.e 0 : Plane) ≠ 0 := by
        intro h
        apply D.wedge_ne
        rw [h]; simp [wedge]
      have := norm_pos_iff.mpr h2
      positivity
    exact_mod_cast h1
  obtain ⟨p, q, r, s, hdet, h1, h2, h3⟩ := int_form_reduce D.a D.b D.c hdisc ha
  set f : Fin 2 → L := ![p • D.e 0 + r • D.e 1, q • D.e 0 + s • D.e 1] with hf
  have hf0 : ((f 0 : L) : Plane) = (p : ℝ) • (D.e 0 : Plane) + (r : ℝ) • (D.e 1 : Plane) := by
    simp [hf, Int.cast_smul_eq_zsmul]
  have hf1 : ((f 1 : L) : Plane) = (q : ℝ) • (D.e 0 : Plane) + (s : ℝ) • (D.e 1 : Plane) := by
    simp [hf, Int.cast_smul_eq_zsmul]
  have hform : ∀ x y z w : ℝ,
      ⟪x • (D.e 0 : Plane) + y • (D.e 1 : Plane), z • (D.e 0 : Plane) + w • (D.e 1 : Plane)⟫ =
        D.a * x * z + D.b * (x * w + y * z) / 2 + D.c * y * w := by
    intro x y z w
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, D.ha, D.hc]
    rw [real_inner_comm (D.e 0 : Plane) (D.e 1 : Plane)]
    have := D.hb
    linear_combination ((x * w + y * z) / 2) * this
  have horth : Orthonormal ℝ (fun j => ((f j : L) : Plane)) := by
    rw [orthonormal_iff_ite]
    have r1 : (D.a : ℝ) * p * p + D.b * p * r + D.c * r * r = 1 := by exact_mod_cast h1
    have r2 : (D.a : ℝ) * q * q + D.b * q * s + D.c * s * s = 1 := by exact_mod_cast h2
    have r3 : 2 * (D.a : ℝ) * p * q + D.b * (p * s + q * r) + 2 * D.c * r * s = 0 := by
      exact_mod_cast h3
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hf0, hf1, hform, if_true, zero_ne_one, one_ne_zero,
        if_false]
    · linear_combination r1
    · linear_combination r3 / 2
    · linear_combination r3 / 2
    · linear_combination r2
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun j => ((f j : L) : Plane))) := by
    refine le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank ?_).symm
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  set g := OrthonormalBasis.mk horth hsp with hg
  set φ : Plane ≃ₗᵢ[ℝ] Plane := g.repr.symm with hφ
  have happ : ∀ m : Fin 2 → ℤ, φ (intVec m) =
      (m 0 : ℝ) • ((f 0 : L) : Plane) + (m 1 : ℝ) • ((f 1 : L) : Plane) := by
    intro m
    rw [hφ, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two, hg, OrthonormalBasis.coe_mk]
    simp [intVec]
  refine ⟨φ, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · set y : L := ⟨x, hx⟩ with hy
    set u := D.e.repr y 0 with hu
    set v := D.e.repr y 1 with hv
    refine ⟨![s * u - q * v, -r * u + p * v], ?_⟩
    have hx' : x = (u : ℝ) • (D.e 0 : Plane) + (v : ℝ) • (D.e 1 : Plane) := D.coe_eq y
    have hdet' : (p : ℝ) * s - q * r = 1 := by exact_mod_cast hdet
    rw [happ, hf0, hf1, hx']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    match_scalars
    · linear_combination -(u : ℝ) * hdet'
    · linear_combination -(v : ℝ) * hdet'
  · rintro ⟨m, rfl⟩
    rw [happ, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact L.add_mem (L.smul_mem _ (f 0).2) (L.smul_mem _ (f 1).2)

end SQ
