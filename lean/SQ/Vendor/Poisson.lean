-- Copied from lennard-jones-crystallization/anc/lean/LJ/Poisson.lean (same authors' project);
-- only the import of `Plane` and the namespace were changed.
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import SQ.Statement
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Poisson summation for an arbitrary lattice of the plane

For continuous `f` such that both `f` and its Fourier transform decay like `(1 + |x|²)⁻²`,

`∑_{n ∈ ℤ²} f (x + n·B) = covol(B)⁻¹ ∑_{k ∈ ℤ²} e^{2πi⟨k*, x⟩} 𝓕f(k*)`.

Proved from Mathlib's Fourier series on the torus `(ℝ/ℤ)²`.
-/

open MeasureTheory Set UnitAddTorus
open scoped Real FourierTransform

namespace SQ

/-! ### Summability of product majorants on `ℤ²` -/

lemma summable_int_one_add_sq : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℤ => (1 / (n : ℝ) ^ 2) + if n = 0 then (1 : ℝ) else 0) := by
    exact (Real.summable_one_div_int_pow.mpr one_lt_two).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  by_cases hn : n = 0
  · simp [hn]
  · have h0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      positivity
    rw [if_neg hn, add_zero, one_div]
    exact inv_anti₀ h0 (by linarith)

lemma summable_prod_majorant :
    Summable (fun k : Fin 2 → ℤ => ∏ i, (1 + (k i : ℝ) ^ 2)⁻¹) := by
  have h := summable_int_one_add_sq.mul_of_nonneg summable_int_one_add_sq
    (fun n => by positivity) (fun n => by positivity)
  have h2 := h.comp_injective (finTwoArrowEquiv ℤ).injective
  refine h2.congr (fun k => ?_)
  simp [Fin.prod_univ_two, finTwoArrowEquiv, mul_comm]

/-! ### The standard lattice `ℤ²` -/

/-- The half-open unit box with lower corner `n`. -/
def box (n : Fin 2 → ℤ) : Set (Fin 2 → ℝ) := {u | ∀ i, u i ∈ Ioc (n i : ℝ) (n i + 1)}

lemma measurableSet_box (n : Fin 2 → ℤ) : MeasurableSet (box n) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

lemma iUnion_box : (⋃ n, box n) = univ := by
  ext u
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i => ⌈u i⌉ - 1, fun i => ?_⟩
  have h1 := Int.ceil_lt_add_one (u i)
  have h2 := Int.le_ceil (u i)
  push_cast
  constructor <;> linarith

lemma pairwise_disjoint_box : Pairwise (Function.onFun Disjoint box) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro u hm hn
  apply hmn
  funext i
  have h1 := hm i
  have h2 := hn i
  have a : (m i : ℝ) < (n i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
  have b : (n i : ℝ) < (m i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
  have a' : m i < n i + 1 := by exact_mod_cast a
  have b' : n i < m i + 1 := by exact_mod_cast b
  omega

/-- Integer vector as a real vector. -/
def icast (n : Fin 2 → ℤ) : Fin 2 → ℝ := fun i => (n i : ℝ)

lemma setIntegral_box_translate (F : (Fin 2 → ℝ) → ℂ) (n : Fin 2 → ℤ) :
    ∫ u in box n, F u = ∫ u in box 0, F (u + icast n) := by
  have h := (measurePreserving_add_right (volume : Measure (Fin 2 → ℝ)) (icast n)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (icast n)) F (box n)
  rw [← h]
  have : (fun u : Fin 2 → ℝ => u + icast n) ⁻¹' box n = box 0 := by
    ext u
    simp only [mem_preimage, box, mem_setOf_eq, Pi.add_apply, icast, mem_Ioc, Pi.zero_apply,
      Int.cast_zero, zero_add]
    refine forall_congr' (fun i => ?_)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [this]

/-- Characters of the torus, lifted to `ℝ²`. -/
noncomputable def chi (k : Fin 2 → ℤ) (u : Fin 2 → ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (u i : ℂ))

lemma norm_chi (k : Fin 2 → ℤ) (u : Fin 2 → ℝ) : ‖chi k u‖ = 1 := by
  unfold chi
  rw [Complex.norm_exp]
  have : (2 * π * Complex.I * ∑ i, (k i : ℂ) * (u i : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  rw [this, Real.exp_zero]

lemma continuous_chi (k : Fin 2 → ℤ) : Continuous (chi k) := by
  unfold chi; fun_prop

lemma mFourier_coe (k : Fin 2 → ℤ) (u : Fin 2 → ℝ) :
    mFourier k (fun i => (u i : UnitAddCircle)) = chi k u := by
  change ∏ i, fourier (k i) (u i : UnitAddCircle) = _
  unfold chi
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma chi_add_int (k n : Fin 2 → ℤ) (u : Fin 2 → ℝ) : chi k (u + icast n) = chi k u := by
  rw [← mFourier_coe, ← mFourier_coe]
  congr 1
  funext i
  have : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n i, by simp⟩
  simp [icast, this]

theorem poisson_Z2 (g : (Fin 2 → ℝ) → ℂ) (hg : Continuous g) (C : ℝ)
    (hdec : ∀ u, ‖g u‖ ≤ C * ∏ i, (1 + u i ^ 2)⁻¹)
    (hF : Summable (fun k : Fin 2 → ℤ => ∫ u, chi (-k) u * g u)) :
    Summable (fun n : Fin 2 → ℤ => g (icast n)) ∧
      ∑' n : Fin 2 → ℤ, g (icast n) = ∑' k : Fin 2 → ℤ, ∫ u, chi (-k) u * g u := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hdec 0)
    simpa using h
  -- uniform bound on translates over a compact cube
  have htr : ∀ (R : ℝ), 0 ≤ R → ∀ (n : Fin 2 → ℤ) (u : Fin 2 → ℝ), (∀ i, |u i| ≤ R) →
      ‖g (u + icast n)‖ ≤ (C * ((2 + 2 * R ^ 2) ^ 2)) * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹ := by
    intro R hR n u hu
    refine (hdec _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 : ∀ i, (1 + (u + icast n) i ^ 2)⁻¹ ≤ (2 + 2 * R ^ 2) * (1 + (n i : ℝ) ^ 2)⁻¹ := by
      intro i
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      have hu2 : u i ^ 2 ≤ R ^ 2 := by
        have := abs_le.mp (hu i)
        nlinarith [this.1, this.2]
      simp only [Pi.add_apply, icast]
      nlinarith [sq_nonneg ((n i : ℝ) + 2 * u i), sq_nonneg (u i), sq_nonneg (n i : ℝ),
        mul_nonneg (sq_nonneg R) (sq_nonneg ((n i : ℝ) + u i))]
    calc ∏ i, (1 + (u + icast n) i ^ 2)⁻¹
        ≤ ∏ i, ((2 + 2 * R ^ 2) * (1 + (n i : ℝ) ^ 2)⁻¹) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => h1 i)
      _ = (2 + 2 * R ^ 2) ^ 2 * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹ := by
          rw [Finset.prod_mul_distrib]; simp
  obtain ⟨F, hFdef⟩ : ∃ F : (Fin 2 → ℝ) → ℂ,
      F = fun u => ∑' n : Fin 2 → ℤ, g (u + icast n) := ⟨_, rfl⟩
  have hsum : ∀ u, Summable (fun n : Fin 2 → ℤ => g (u + icast n)) := by
    intro u
    have hR : ∀ i, |u i| ≤ ‖u‖ := fun i => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i
    exact Summable.of_norm_bounded (summable_prod_majorant.mul_left _)
      (fun n => htr ‖u‖ (norm_nonneg _) n u hR)
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u0
    have hU : Metric.ball u0 1 ∈ nhds u0 := Metric.ball_mem_nhds _ one_pos
    refine ContinuousOn.continuousAt ?_ hU
    rw [hFdef]
    refine continuousOn_tsum (f := fun (n : Fin 2 → ℤ) (u : Fin 2 → ℝ) => g (u + icast n))
      (u := fun n => (C * ((2 + 2 * (‖u0‖ + 1) ^ 2) ^ 2)) * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹)
      (fun n => (hg.comp (continuous_id.add continuous_const)).continuousOn)
      (summable_prod_majorant.mul_left _) (fun n u hu => ?_)
    refine htr (‖u0‖ + 1) (by positivity) n u (fun i => ?_)
    have h1 : ‖u‖ ≤ ‖u0‖ + 1 := by
      have h2 := norm_le_norm_add_norm_sub' u u0
      have h3 : ‖u - u0‖ < 1 := by rw [← dist_eq_norm]; exact hu
      linarith
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u i).trans h1
  have hper : ∀ (m : Fin 2 → ℤ) u, F (u + icast m) = F u := by
    intro m u
    simp only [hFdef]
    rw [← (Equiv.addLeft m).tsum_eq (fun n => g (u + icast n))]
    refine tsum_congr (fun n => ?_)
    congr 1
    funext i
    simp [icast, add_assoc]
  -- descend to the torus
  set q : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u i => (u i : UnitAddCircle) with hq
  have hqo : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap (f := fun (_ : Fin 2) (x : ℝ) => (x : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  have hqs : Function.Surjective q := hqo.surjective
  have hFq : Function.FactorsThrough F q := by
    intro u v h
    have hm : ∀ i, ∃ m : ℤ, v i = u i + m := by
      intro i
      have hi : ((v i - u i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact (congrFun h i).symm
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hi
      refine ⟨m, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      linarith
    choose m hm using hm
    have : v = u + icast m := by
      funext i; simpa [icast] using hm i
    rw [this, hper]
  let qc : C(Fin 2 → ℝ, UnitAddTorus (Fin 2)) := ⟨q, hqo.continuous⟩
  have hqc : Topology.IsQuotientMap qc := hqo.isQuotientMap
  let Fc : C(Fin 2 → ℝ, ℂ) := ⟨F, hFcont⟩
  have hFq' : Function.FactorsThrough Fc qc := hFq
  let G : C(UnitAddTorus (Fin 2), ℂ) := hqc.lift Fc hFq'
  have hG : ∀ u, G (q u) = F u := by
    intro u
    exact DFunLike.congr_fun (hqc.lift_comp Fc hFq') u
  have hcoeff : ∀ k : Fin 2 → ℤ, mFourierCoeff G k = ∫ u, chi (-k) u * g u := by
    intro k
    rw [mFourierCoeff_eq_integral G k 0]
    have hbox : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
        box 0 := by
      ext u; simp [box]
    rw [hbox]
    have hint : ∀ u : Fin 2 → ℝ,
        mFourier (-k) (fun i => (u i : UnitAddCircle)) • G (fun i => (u i : UnitAddCircle)) =
          ∑' n : Fin 2 → ℤ, chi (-k) (u + icast n) * g (u + icast n) := by
      intro u
      rw [mFourier_coe, show G (fun i => (u i : UnitAddCircle)) = F u from hG u, smul_eq_mul]
      rw [hFdef]
      dsimp only
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => by rw [chi_add_int])
    simp_rw [hint]
    have hcomp : ∀ n : Fin 2 → ℤ, IntegrableOn
        (fun u => chi (-k) (u + icast n) * g (u + icast n)) (box 0) := by
      intro n
      have hc : Continuous (fun u => chi (-k) (u + icast n) * g (u + icast n)) :=
        ((continuous_chi _).comp (continuous_id.add continuous_const)).mul
          (hg.comp (continuous_id.add continuous_const))
      refine (hc.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_closedBall (0 : Fin 2 → ℝ) 1)).mono_set (fun u hu => ?_)
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have := hu i
      simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc] at this
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, this.2⟩
    have hvol : volume (box 0) = 1 := by
      have : box 0 = Set.univ.pi (fun _ : Fin 2 => Ioc (0 : ℝ) 1) := by
        ext u; simp [box, Set.mem_univ_pi]
      rw [this, volume_pi_pi]
      simp
    have hbound : ∀ n : Fin 2 → ℤ,
        ∫ u in box 0, ‖chi (-k) (u + icast n) * g (u + icast n)‖ ≤
          (C * ((2 + 2 * (1 : ℝ) ^ 2) ^ 2)) * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹ := by
      intro n
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := box 0)
        (f := fun u => ‖chi (-k) (u + icast n) * g (u + icast n)‖)
        (C := (C * ((2 + 2 * (1 : ℝ) ^ 2) ^ 2)) * ∏ i, (1 + (n i : ℝ) ^ 2)⁻¹)
        (by rw [hvol]; exact ENNReal.one_lt_top) (fun u hu => by
          rw [norm_norm, norm_mul, norm_chi, one_mul]
          refine htr 1 zero_le_one n u (fun i => ?_)
          have := hu i
          simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc] at this
          rw [abs_le]
          exact ⟨by linarith, this.2⟩)
      rw [measureReal_def, hvol, ENNReal.toReal_one, mul_one] at h
      exact (Real.le_norm_self _).trans h
    have hsn : Summable (fun n : Fin 2 → ℤ =>
        ∫ u in box 0, ‖chi (-k) (u + icast n) * g (u + icast n)‖) :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _)) hbound
        (summable_prod_majorant.mul_left _)
    rw [← integral_tsum_of_summable_integral_norm hcomp hsn]
    have hgi : Integrable (fun u => chi (-k) u * g u) := by
      have hdecint : Integrable (fun u : Fin 2 → ℝ => C * ∏ i, (1 + u i ^ 2)⁻¹) :=
        (Integrable.fintype_prod (fun _ : Fin 2 => integrable_inv_one_add_sq)).const_mul C
      refine hdecint.mono' ((continuous_chi _).mul hg).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun u => ?_))
      rw [norm_mul, norm_chi, one_mul]
      exact hdec u
    have huni := integral_iUnion measurableSet_box pairwise_disjoint_box
      (f := fun u => chi (-k) u * g u) (μ := volume) (by rw [iUnion_box]; exact hgi.integrableOn)
    rw [iUnion_box, setIntegral_univ] at huni
    rw [huni]
    exact tsum_congr (fun n => (setIntegral_box_translate (fun u => chi (-k) u * g u) n).symm)
  have hsc : Summable (mFourierCoeff G) := by
    simpa only [funext hcoeff] using hF
  have h := hasSum_mFourier_series_apply_of_summable (f := G) hsc (q 0)
  have h0 : G (q 0) = ∑' n : Fin 2 → ℤ, g (icast n) := by
    rw [hG, hFdef]
    exact tsum_congr (fun n => by rw [zero_add])
  have h1 : ∀ k : Fin 2 → ℤ, mFourierCoeff G k • mFourier k (q 0) =
      ∫ u, chi (-k) u * g u := by
    intro k
    rw [hcoeff, mFourier_coe]
    have : chi k 0 = 1 := by simp [chi]
    rw [this, smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [zero_add] using hsum 0
  · rw [← h0, ← h.tsum_eq]
    exact tsum_congr h1

/-! ### General lattices -/

section General

variable (B : Module.Basis (Fin 2) ℝ Plane)

/-- Matrix whose columns are the basis vectors. -/
noncomputable def bmat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B j i

/-- The lattice vector with integer coordinates `n`. -/
noncomputable def lvec (n : Fin 2 → ℤ) : Plane := ∑ j, (n j : ℝ) • B j

/-- The covolume of the lattice. -/
noncomputable def covol : ℝ := |(bmat B).det|

/-- The dual lattice vector with integer coordinates `k`. -/
noncomputable def dvec (k : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (Matrix.mulVec (bmat B)⁻¹.transpose (icast k))

lemma toLp_mulVec_bmat (u : Fin 2 → ℝ) :
    WithLp.toLp 2 (Matrix.mulVec (bmat B) u) = ∑ j, u j • B j := by
  ext i
  simp [Matrix.mulVec, dotProduct, bmat, Fin.sum_univ_two, mul_comm]

lemma det_bmat_ne_zero : (bmat B).det ≠ 0 := by
  have h : LinearIndependent ℝ (bmat B).col := by
    have hli := B.linearIndependent
    have : (bmat B).col = fun j => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)) (B j) := by
      funext j i; rfl
    rw [this]
    exact hli.map' _ (LinearEquiv.ker _)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp h)).ne_zero

lemma covol_pos : 0 < covol B := abs_pos.mpr (det_bmat_ne_zero B)

lemma bmat_inv_mul : (bmat B)⁻¹ * bmat B = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_bmat_ne_zero B))

lemma bmat_mul_inv : bmat B * (bmat B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_bmat_ne_zero B))

lemma inner_dvec (k : Fin 2 → ℤ) (u : Fin 2 → ℝ) :
    inner ℝ (WithLp.toLp 2 (Matrix.mulVec (bmat B) u)) (dvec B k) = ∑ i, (k i : ℝ) * u i := by
  have h : inner ℝ (WithLp.toLp 2 (Matrix.mulVec (bmat B) u)) (dvec B k) =
      dotProduct (Matrix.mulVec (bmat B)⁻¹.transpose (icast k)) (Matrix.mulVec (bmat B) u) := by
    rw [dvec, EuclideanSpace.inner_toLp_toLp]
    simp
  rw [h, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    bmat_inv_mul, Matrix.one_mulVec]
  rfl

/-- Change of variables `z = B u`. -/
lemma integral_comp_bmat (F : Plane → ℂ) :
    ∫ u : Fin 2 → ℝ, F (WithLp.toLp 2 (Matrix.mulVec (bmat B) u)) =
      ((covol B)⁻¹ : ℝ) • ∫ z : Plane, F z := by
  have h1 : ∫ z : Plane, F z = ∫ v : Fin 2 → ℝ, F (WithLp.toLp 2 v) :=
    ((PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding F).symm
  rw [h1]
  have hdet : LinearMap.det (Matrix.toLin' (bmat B)) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact det_bmat_ne_zero B
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  have hemb : MeasurableEmbedding (Matrix.toLin' (bmat B)) := by
    have he : Topology.IsClosedEmbedding (Matrix.toLin' (bmat B)) := by
      apply LinearMap.isClosedEmbedding_of_injective
      refine LinearMap.ker_eq_bot.mpr (fun a b hab => ?_)
      have := congrArg (Matrix.mulVec (bmat B)⁻¹) hab
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, bmat_inv_mul B] using this
    exact he.measurableEmbedding
  have h2 := hemb.integral_map (μ := volume) (fun v => F (WithLp.toLp 2 v))
  rw [hmap, integral_smul_measure] at h2
  simp only [Matrix.toLin'_apply] at h2
  rw [← h2, LinearMap.det_toLin', ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  rfl

/-- Decay like `(1 + |z|²)⁻²`. -/
def QuadDecay (f : Plane → ℂ) : Prop := ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C / (1 + ‖z‖ ^ 2) ^ 2

lemma QuadDecay.nonneg {f : Plane → ℂ} {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C / (1 + ‖z‖ ^ 2) ^ 2) :
    0 ≤ C := by
  have := (norm_nonneg _).trans (h 0)
  simpa using this

/-- Coordinates of `z` are controlled by the norm of `z = x + B u`. -/
lemma coord_bound (x : Plane) : ∃ K : ℝ, 0 < K ∧ ∀ u : Fin 2 → ℝ, ∀ i,
    1 + u i ^ 2 ≤ K * (1 + ‖x + WithLp.toLp 2 (Matrix.mulVec (bmat B) u)‖ ^ 2) := by
  let T : Plane →ₗ[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (bmat B)⁻¹).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  obtain ⟨c, hc, hb⟩ := (LinearMap.toContinuousLinearMap T).bound
  refine ⟨1 + 2 * c ^ 2 + 2 * c ^ 2 * ‖x‖ ^ 2, by positivity, fun u i => ?_⟩
  set z := x + WithLp.toLp 2 (Matrix.mulVec (bmat B) u) with hz
  have hu : T (z - x) = u := by
    rw [hz, add_sub_cancel_left]
    change Matrix.mulVec (bmat B)⁻¹ (Matrix.mulVec (bmat B) u) = u
    rw [Matrix.mulVec_mulVec, bmat_inv_mul, Matrix.one_mulVec]
  have h1 : |u i| ≤ c * (‖z‖ + ‖x‖) := by
    rw [← Real.norm_eq_abs]
    calc ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
      _ = ‖(LinearMap.toContinuousLinearMap T) (z - x)‖ := by
          rw [LinearMap.coe_toContinuousLinearMap', hu]
      _ ≤ c * ‖z - x‖ := hb _
      _ ≤ c * (‖z‖ + ‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc.le
  have h2 : u i ^ 2 ≤ 2 * c ^ 2 * (‖z‖ ^ 2 + ‖x‖ ^ 2) := by
    have h3 : u i ^ 2 ≤ (c * (‖z‖ + ‖x‖)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (‖z‖ - ‖x‖))]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖x‖, sq_nonneg c,
    mul_nonneg (sq_nonneg c) (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖)),
    mul_nonneg (sq_nonneg c) (sq_nonneg ‖z‖)]

lemma prod_bound_of_decay {f : Plane → ℂ} (hf : QuadDecay f) (x : Plane) :
    ∃ C : ℝ, ∀ u : Fin 2 → ℝ,
      ‖f (x + WithLp.toLp 2 (Matrix.mulVec (bmat B) u))‖ ≤ C * ∏ i, (1 + u i ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := hf
  have hC0 := QuadDecay.nonneg hC
  obtain ⟨K, hK, hb⟩ := coord_bound B x
  refine ⟨C * K ^ 2, fun u => ?_⟩
  set z := x + WithLp.toLp 2 (Matrix.mulVec (bmat B) u) with hz
  refine (hC z).trans ?_
  have h0 := hb u 0
  have h1 := hb u 1
  rw [← hz] at h0 h1
  have hZ : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [Fin.prod_univ_two, ← mul_inv]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (1 + u 0 ^ 2) * (1 + u 1 ^ 2) ≤ (K * (1 + ‖z‖ ^ 2)) * (K * (1 + ‖z‖ ^ 2)) :=
    mul_le_mul h0 h1 (by positivity) (by positivity)
  calc C * ((1 + u 0 ^ 2) * (1 + u 1 ^ 2))
      ≤ C * ((K * (1 + ‖z‖ ^ 2)) * (K * (1 + ‖z‖ ^ 2))) := mul_le_mul_of_nonneg_left h2 hC0
    _ = C * K ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 := by ring

/-- Summability of a decaying function over the dual lattice. -/
lemma summable_dvec {f : Plane → ℂ} (hf : QuadDecay f) :
    Summable (fun k : Fin 2 → ℤ => f (dvec B k)) := by
  obtain ⟨C, hC⟩ := hf
  have hC0 := QuadDecay.nonneg hC
  let T : Plane →ₗ[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (bmat B).transpose).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  obtain ⟨c, hc, hb⟩ := (LinearMap.toContinuousLinearMap T).bound
  refine Summable.of_norm_bounded
    (summable_prod_majorant.mul_left (C * (1 + c ^ 2) ^ 2)) (fun k => ?_)
  set z := dvec B k with hz
  refine (hC z).trans ?_
  have hu : T z = icast k := by
    change Matrix.mulVec (bmat B).transpose (Matrix.mulVec (bmat B)⁻¹.transpose (icast k)) = icast k
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, bmat_inv_mul, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hi : ∀ i, 1 + (k i : ℝ) ^ 2 ≤ (1 + c ^ 2) * (1 + ‖z‖ ^ 2) := by
    intro i
    have h1 : |(k i : ℝ)| ≤ c * ‖z‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖(k i : ℝ)‖ ≤ ‖icast k‖ := norm_le_pi_norm (icast k) i
        _ = ‖(LinearMap.toContinuousLinearMap T) z‖ := by
            rw [LinearMap.coe_toContinuousLinearMap', hu]
        _ ≤ c * ‖z‖ := hb _
    have h2 : (k i : ℝ) ^ 2 ≤ c ^ 2 * ‖z‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg c, sq_nonneg ‖z‖]
  have h2 : (1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2) ≤
      ((1 + c ^ 2) * (1 + ‖z‖ ^ 2)) * ((1 + c ^ 2) * (1 + ‖z‖ ^ 2)) :=
    mul_le_mul (hi 0) (hi 1) (by positivity) (by positivity)
  rw [Fin.prod_univ_two, ← mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc C * ((1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2))
      ≤ C * (((1 + c ^ 2) * (1 + ‖z‖ ^ 2)) * ((1 + c ^ 2) * (1 + ‖z‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 hC0
    _ = C * (1 + c ^ 2) ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 := by ring

/-- Poisson summation over an arbitrary lattice of the plane, with a shift. -/
theorem poisson_lattice (f : Plane → ℂ) (hf : Continuous f) (hdec : QuadDecay f)
    (hFdec : QuadDecay (𝓕 f)) (x : Plane) :
    Summable (fun n : Fin 2 → ℤ => f (x + lvec B n)) ∧
    Summable (fun k : Fin 2 → ℤ =>
      Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)) * 𝓕 f (dvec B k)) ∧
    ∑' n : Fin 2 → ℤ, f (x + lvec B n) =
      ((covol B)⁻¹ : ℝ) * ∑' k : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)) * 𝓕 f (dvec B k) := by
  set g : (Fin 2 → ℝ) → ℂ := fun u => f (x + WithLp.toLp 2 (Matrix.mulVec (bmat B) u)) with hg
  have hgc : Continuous g := by
    refine hf.comp (continuous_const.add ?_)
    exact (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨C, hC⟩ := prod_bound_of_decay B hdec x
  have hsF : Summable (fun k : Fin 2 → ℤ =>
      Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)) * 𝓕 f (dvec B k)) := by
    refine Summable.of_norm ((summable_dvec B hFdec).norm.congr (fun k => ?_))
    rw [norm_mul, Complex.norm_exp]
    have : (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero, one_mul]
  have hcoef : ∀ k : Fin 2 → ℤ, ∫ u, chi (-k) u * g u =
      ((covol B)⁻¹ : ℝ) *
        (Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B k) : ℝ)) * 𝓕 f (dvec B k)) := by
    intro k
    set F : Plane → ℂ := fun w =>
      Complex.exp (-(2 * π * Complex.I * (inner ℝ w (dvec B k) : ℝ))) * f (x + w) with hF
    have hchi : ∀ u, chi (-k) u * g u = F (WithLp.toLp 2 (Matrix.mulVec (bmat B) u)) := by
      intro u
      simp only [hF, hg, chi, inner_dvec]
      congr 2
      push_cast
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    simp_rw [hchi]
    rw [integral_comp_bmat, Complex.real_smul]
    congr 1
    have htr : ∫ w, F w = ∫ z, F (z - x) :=
      (integral_sub_right_eq_self F x).symm
    rw [htr, Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    simp only [hF, add_sub_cancel, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast
    ring
  have hF2 : Summable (fun k : Fin 2 → ℤ => ∫ u, chi (-k) u * g u) := by
    simp_rw [hcoef]
    exact hsF.mul_left _
  have h := poisson_Z2 g hgc C hC hF2
  have hn : ∀ n : Fin 2 → ℤ, g (icast n) = f (x + lvec B n) := by
    intro n
    simp only [hg, toLp_mulVec_bmat, lvec, icast]
  refine ⟨by simpa only [hn] using h.1, hsF, ?_⟩
  rw [← tsum_congr hn, h.2, tsum_congr hcoef, tsum_mul_left]

end General

end SQ
