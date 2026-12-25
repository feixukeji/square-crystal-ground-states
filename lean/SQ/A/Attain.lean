import SQ.A.Theorems
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Attainment of `E_sq(α)`

`Θ(z) = 2^{1/4} e^{-π|z|²/2} e^{πz²/2} θ(z, i)` has `|Θ|² = sqDensity`; the pair
`(Θ, T_d Θ)`, `d = (1+i)/2`, is a square pair over the lattice `ℤ[i]`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate

namespace SQ

noncomputable def theta0 (z : ℂ) : ℂ := jacobiTheta₂ z I

/-- the square vortex lattice -/
noncomputable def thetaLLL (z : ℂ) : ℂ :=
  ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * Complex.exp (-(π * ‖z‖ ^ 2 / 2 : ℝ)) *
    Complex.exp (π * z ^ 2 / 2) * theta0 z

lemma im_I_pos : 0 < (I : ℂ).im := by simp

lemma theta0_add_int (z : ℂ) (k : ℤ) : theta0 (z + k) = theta0 z := by
  have h : ∀ w : ℂ, theta0 (w + 1) = theta0 w := fun w => jacobiTheta₂_add_left w I
  have hp : Function.Periodic theta0 1 := h
  have := hp.int_mul k z
  rwa [mul_one] at this

lemma theta0_add_int_I (z : ℂ) (k : ℤ) :
    theta0 (z - k * I) = Complex.exp (π * k ^ 2 + 2 * π * I * k * z) * theta0 z := by
  have step : ∀ w : ℂ, theta0 (w + I) = Complex.exp (-π * I * (I + 2 * w)) * theta0 w :=
    fun w => jacobiTheta₂_add_left' w I
  have down : ∀ w : ℂ, theta0 (w - I) = Complex.exp (π + 2 * π * I * w) * theta0 w := by
    intro w
    have h := step (w - I)
    rw [sub_add_cancel] at h
    have e : Complex.exp (π + 2 * π * I * w) * Complex.exp (-π * I * (I + 2 * (w - I))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring_nf
      rw [I_sq]
      ring
    rw [h, ← mul_assoc, e, one_mul]
  have nat : ∀ (n : ℕ) (w : ℂ),
      theta0 (w - n * I) = Complex.exp (π * n ^ 2 + 2 * π * I * n * w) * theta0 w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have e : w - ((n + 1 : ℕ) : ℂ) * I = (w - n * I) - I := by push_cast; ring
      rw [e, down, ih, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
      rw [I_sq]
      ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using nat n z
  · have h := nat n (z - ((-n : ℤ) : ℂ) * I)
    have e : z - ((-n : ℤ) : ℂ) * I - n * I = z := by push_cast; ring
    rw [e] at h
    have e2 : Complex.exp (π * ((-n : ℤ) : ℂ) ^ 2 + 2 * π * I * ((-n : ℤ) : ℂ) * z) *
        Complex.exp (π * n ^ 2 + 2 * π * I * n * (z - ((-n : ℤ) : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    conv_rhs => rw [h]
    rw [← mul_assoc, e2, one_mul]

lemma isLLL_thetaLLL : IsLLL thetaLLL := by
  have e : (fun z => thetaLLL z * (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ)) =
      fun z => (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (π * z ^ 2 / 2) * theta0 z := by
    funext z
    unfold thetaLLL
    rw [Complex.ofReal_exp]
    have h : Complex.exp (-((π * ‖z‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp ((π * ‖z‖ ^ 2 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (π * z ^ 2 / 2) * theta0 z * h
  unfold IsLLL
  rw [e]
  have hθ : Differentiable ℂ theta0 := fun z => differentiableAt_jacobiTheta₂_fst z im_I_pos
  exact ((differentiable_const _).mul ((differentiable_id.pow 2 |>.const_mul (π : ℂ)
    |>.div_const 2).cexp)).mul hθ

/-- lattice translations act on `Θ` by the signs `(-1)^{k₀k₁}` -/
lemma magTrans_thetaLLL (k0 k1 : ℤ) (z : ℂ) :
    magTrans ((k0 : ℂ) + (k1 : ℂ) * I) thetaLLL z =
      Complex.exp (π * I * k0 * k1) * thetaLLL z := by
  set a : ℂ := (k0 : ℂ) + (k1 : ℂ) * I with ha
  have hθ : theta0 (z - a) = Complex.exp (π * k1 ^ 2 + 2 * π * I * k1 * z) * theta0 z := by
    have h1 : z - a = (z - k1 * I) + ((-k0 : ℤ) : ℂ) := by rw [ha]; push_cast; ring
    rw [h1, theta0_add_int, theta0_add_int_I]
  unfold magTrans thetaLLL
  rw [hθ]
  have key : Complex.exp (π * I * ((conj a * z).im : ℂ)) *
        Complex.exp (-((π * ‖z - a‖ ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (π * (z - a) ^ 2 / 2) *
        Complex.exp (π * k1 ^ 2 + 2 * π * I * k1 * z) =
      Complex.exp (π * I * k0 * k1) * Complex.exp (-((π * ‖z‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (π * z ^ 2 / 2) := by
    simp only [← Complex.exp_add]
    congr 1
    have n1 : ‖z - a‖ ^ 2 = (z.re - k0) ^ 2 + (z.im - k1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ha]
      simp
      ring
    have n2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have im : (conj a * z).im = k0 * z.im - k1 * z.re := by
      rw [ha]
      simp [Complex.mul_im]
      ring
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
    rw [n1, n2, im, ha]
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_self, add_zero, zero_add]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  linear_combination (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * theta0 z * key

/-! ### The density -/

/-- `∑_m e^{-2π(m+t)²} = 2^{-1/2} ∑_l e^{-πl²/2} e^{2πilt}` -/
lemma tsum_gauss_half (t : ℝ) :
    ∑' m : ℤ, (Real.exp (-2 * π * (m + t) ^ 2) : ℂ) =
      ((Real.sqrt 2)⁻¹ : ℝ) * ∑' l : ℤ,
        (Real.exp (-π * (l : ℝ) ^ 2 / 2) : ℂ) * Complex.exp (2 * π * I * l * t) := by
  have h := Complex.tsum_exp_neg_quadratic (a := 2) (by norm_num) (-2 * t)
  have e1 : ∀ m : ℤ, (Real.exp (-2 * π * (m + t) ^ 2) : ℂ) =
      Complex.exp (-π * 2 * (m : ℂ) ^ 2 + 2 * π * (-2 * t) * m) *
        Complex.exp (-2 * π * t ^ 2) := by
    intro m
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have e2 : ∀ l : ℤ, Complex.exp (-π / 2 * ((l : ℂ) + I * (-2 * t)) ^ 2) *
      Complex.exp (-2 * π * t ^ 2) =
      (Real.exp (-π * (l : ℝ) ^ 2 / 2) : ℂ) * Complex.exp (2 * π * I * l * t) := by
    intro l
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have e3 : (1 : ℂ) / (2 : ℂ) ^ (1 / 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, Complex.ofReal_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    norm_num
  rw [tsum_congr e1, tsum_mul_right, h, e3, mul_assoc, ← tsum_mul_right]
  exact congrArg _ (tsum_congr e2)

lemma norm_theta_sq (x y : ℝ) :
    ‖thetaLLL (x + y * I)‖ ^ 2 =
      Real.sqrt 2 * ‖∑' n : ℤ, (Real.exp (-π * (n + y) ^ 2) : ℂ) *
        Complex.exp (2 * π * I * n * x)‖ ^ 2 := by
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (x + y * I) I *
      (Real.exp (-π * y ^ 2) : ℂ) =
      (Real.exp (-π * (n + y) ^ 2) : ℂ) * Complex.exp (2 * π * I * n * x) := by
    intro n
    unfold jacobiTheta₂_term
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hsum : theta0 (x + y * I) * (Real.exp (-π * y ^ 2) : ℂ) =
      ∑' n : ℤ, (Real.exp (-π * (n + y) ^ 2) : ℂ) * Complex.exp (2 * π * I * n * x) := by
    unfold theta0 jacobiTheta₂
    rw [← tsum_mul_right]
    exact tsum_congr hterm
  have hmod : ‖Complex.exp (-((π * ‖(x : ℂ) + y * I‖ ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (π * ((x : ℂ) + y * I) ^ 2 / 2)‖ = Real.exp (-π * y ^ 2) := by
    rw [← Complex.exp_add, Complex.norm_exp]
    congr 1
    have n2 : ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    have r : (π * ((x : ℂ) + y * I) ^ 2 / 2).re = π * (x ^ 2 - y ^ 2) / 2 := by
      have e : (π * ((x : ℂ) + y * I) ^ 2 / 2) =
          ((π * (x ^ 2 - y ^ 2) / 2 : ℝ) : ℂ) + ((π * x * y : ℝ) : ℂ) * I := by
        push_cast
        ring_nf
        rw [I_sq]
        ring
      rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [add_re, neg_re, ofReal_re, r, n2]
    ring
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← hsum]
  unfold thetaLLL
  rw [norm_mul, norm_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * Complex.exp _ : ℂ),
    norm_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ), norm_mul (theta0 _), Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ)),
    Real.norm_of_nonneg (Real.exp_pos _).le, ← h2]
  rw [norm_mul] at hmod
  rw [← hmod]
  ring

lemma summable_gauss_shift (c t : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n + t) ^ 2)) := by
  have hz : Summable (fun n : ℤ => Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
    have hn : Summable (fun n : ℕ => Real.exp (-(c / 2)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by
        rw [Real.exp_lt_one_iff]; linarith)
    have h2 : Summable (fun n : ℕ => Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hn
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      nlinarith
    refine Summable.of_nat_of_neg (by simpa using h2) (by simpa using h2)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (hz.mul_left (Real.exp (c * t ^ 2)))
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg ((n : ℝ) + 2 * t), mul_nonneg hc.le (sq_nonneg ((n : ℝ) + 2 * t))]

lemma norm_theta_eq_density (x y : ℝ) :
    ‖thetaLLL (x + y * I)‖ ^ 2 = sqDensity (x + y * I) := by
  set f : ℤ → ℂ := fun n => (Real.exp (-π * (n + y) ^ 2) : ℂ) * Complex.exp (2 * π * I * n * x)
    with hf
  have hnf : ∀ n : ℤ, ‖f n‖ = Real.exp (-π * (n + y) ^ 2) := by
    intro n
    have e : (2 : ℂ) * π * I * n * x = ((2 * π * n * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [hf]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, e,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsf : Summable (fun n => ‖f n‖) :=
    (summable_gauss_shift π y Real.pi_pos).congr (fun n => (hnf n).symm)
  -- `|∑ f|²` as a double sum, reindexed by `k = n - m`
  have hcf : ∀ n : ℤ, conj (f n) =
      (Real.exp (-π * (n + y) ^ 2) : ℂ) * Complex.exp (-(2 * π * I * n * x)) := by
    intro n
    rw [hf]
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  set g : ℤ × ℤ → ℂ := fun p => f p.1 * conj (f p.2) with hg
  have hsg : Summable g := by
    refine summable_mul_of_summable_norm hsf (g := fun n => conj (f n)) ?_
    exact hsf.congr (fun n => (RCLike.norm_conj (f n)).symm)
  have h1 : ((‖∑' n, f n‖ ^ 2 : ℝ) : ℂ) = ∑' p, g p := by
    have h := tsum_mul_tsum_of_summable_norm (f := f) (g := fun n => conj (f n)) hsf
      (hsf.congr (fun n => (RCLike.norm_conj (f n)).symm))
    rw [← conj_tsum] at h
    rw [hg, ← h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2 + p.1, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp } with he
  have h2 : ∑' p, g p = ∑' p, g (e p) := (e.tsum_eq g).symm
  have hge : ∀ k m : ℤ, g (e (k, m)) =
      ((Real.exp (-π * (k : ℝ) ^ 2 / 2) : ℂ) * Complex.exp (2 * π * I * k * x)) *
        (Real.exp (-2 * π * (m + (k / 2 + y)) ^ 2) : ℂ) := by
    intro k m
    have e1 : g (e (k, m)) = f (m + k) * conj (f m) := rfl
    rw [e1, hcf, hf]
    dsimp only
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : ∑' p, g (e p) = ∑' k : ℤ, ∑' m : ℤ, g (e (k, m)) :=
    (e.summable_iff.mpr hsg).tsum_prod
  have h4 : ∀ k : ℤ, ∑' m : ℤ, g (e (k, m)) = ((Real.sqrt 2)⁻¹ : ℝ) *
      ∑' l : ℤ, (-1 : ℂ) ^ (k * l) * (Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / 2) : ℂ)
        * Complex.exp (2 * π * I * ((k : ℝ) * x + (l : ℝ) * y : ℝ)) := by
    intro k
    rw [tsum_congr (hge k), tsum_mul_left, tsum_gauss_half]
    rw [← mul_assoc, mul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
    refine congrArg _ (tsum_congr (fun l => ?_))
    have hs : (-1 : ℂ) ^ (k * l) = Complex.exp (π * I * (k * l : ℤ)) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      congr 1; ring
    have hex : (Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / 2) : ℂ) =
        (Real.exp (-π * (k : ℝ) ^ 2 / 2) : ℂ) * (Real.exp (-π * (l : ℝ) ^ 2 / 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hph : Complex.exp (2 * π * I * k * x) * Complex.exp (2 * π * I * l * ((k / 2 + y : ℝ) : ℂ))
        = Complex.exp (π * I * (k * l : ℤ)) *
          Complex.exp (2 * π * I * ((k : ℝ) * x + (l : ℝ) * y : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hs, hex]
    linear_combination (Real.exp (-π * (k : ℝ) ^ 2 / 2) : ℂ) *
      (Real.exp (-π * (l : ℝ) ^ 2 / 2) : ℂ) * hph
  -- the density as an iterated sum
  have hD : sqDensity (x + y * I) = (∑' k : ℤ, ∑' l : ℤ, (-1 : ℂ) ^ (k * l) *
      (Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / 2) : ℂ) *
        Complex.exp (2 * π * I * ((k : ℝ) * x + (l : ℝ) * y : ℝ))).re := by
    rw [Torus.sqDensity_eq]
    congr 1
    set E : ℤ × ℤ ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm with hE
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hE2 : ∀ p : ℤ × ℤ, Torus.sqTerm (x + y * I) (E p) = (-1 : ℂ) ^ (p.1 * p.2) *
        (Real.exp (-π * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2) : ℂ) *
          Complex.exp (2 * π * I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℝ)) := by
      intro p
      unfold Torus.sqTerm
      rw [hre, him]
      rfl
    rw [← E.tsum_eq, tsum_congr hE2]
    exact ((E.summable_iff.mpr (Torus.summable_sqTerm _)).congr hE2).tsum_prod
  rw [norm_theta_sq, hD]
  have h5 : ((‖∑' n, f n‖ ^ 2 : ℝ) : ℂ) = ((Real.sqrt 2)⁻¹ : ℝ) * ∑' k : ℤ, ∑' l : ℤ,
      (-1 : ℂ) ^ (k * l) * (Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / 2) : ℂ) *
        Complex.exp (2 * π * I * ((k : ℝ) * x + (l : ℝ) * y : ℝ)) := by
    rw [h1, h2, h3, tsum_congr h4, tsum_mul_left]
  have h6 := congrArg Complex.re h5
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h6
  rw [h6, ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]

lemma norm_thetaLLL_sq (z : ℂ) : ‖thetaLLL z‖ ^ 2 = sqDensity z := by
  have h := norm_theta_eq_density z.re z.im
  rwa [re_add_im] at h

/-! ### Mass -/

lemma integral_character (k : ℤ) :
    ∫ s in (0 : ℝ)..1, Complex.exp (2 * π * I * k * s) = if k = 0 then 1 else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hc : (2 : ℂ) * π * I * k ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast h
      have := Real.pi_ne_zero
      simp [this, I_ne_zero, *]
    rw [integral_exp_mul_complex hc]
    have e : Complex.exp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- the average of the shifted density over the unit cell is one -/
lemma cellAvg_density (w : ℂ) :
    cellAvg Complex.basisOneI (fun z => sqDensity (z - w)) = 1 := by
  unfold cellAvg
  have hb : ∀ s t : ℝ, (s : ℂ) * Complex.basisOneI 0 + (t : ℂ) * Complex.basisOneI 1 =
      (s : ℂ) + t * I := by
    intro s t
    rw [Complex.coe_basisOneI]
    simp
  simp_rw [hb]
  set c : (Fin 2 → ℤ) → ℂ := fun k => (-1 : ℂ) ^ (k 0 * k 1) *
    (Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) / 2) : ℂ) *
      Complex.exp (-(2 * π * I * ((k 0 : ℝ) * w.re + (k 1 : ℝ) * w.im : ℝ))) with hc
  set T : (Fin 2 → ℤ) → ℝ → ℝ → ℂ := fun k s t =>
    c k * Complex.exp (2 * π * I * (k 0) * s) * Complex.exp (2 * π * I * (k 1) * t) with hT
  have hterm : ∀ s t : ℝ, sqDensity ((s : ℂ) + t * I - w) = (∑' k, T k s t).re := by
    intro s t
    unfold sqDensity
    congr 1
    refine tsum_congr (fun k => ?_)
    have hre : ((s : ℂ) + t * I - w).re = s - w.re := by simp
    have him : ((s : ℂ) + t * I - w).im = t - w.im := by simp
    rw [hT, hc, hre, him]
    dsimp only
    simp only [mul_assoc]
    congr 2
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hu : ∀ (x : ℝ) (k : ℤ), ‖Complex.exp (2 * π * I * k * x)‖ = 1 := by
    intro x k
    have e : (2 : ℂ) * π * I * k * x = ((2 * π * k * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hnT : ∀ k s t, ‖T k s t‖ = ‖c k‖ := by
    intro k s t
    rw [hT]
    dsimp only
    rw [norm_mul, norm_mul, hu, hu, mul_one, mul_one]
  have hsc : Summable (fun k => ‖c k‖) := by
    refine (Torus.summable_sqTerm 0).norm.congr (fun k => ?_)
    have e : -(2 * (π : ℂ) * I * ((k 0 : ℝ) * w.re + (k 1 : ℝ) * w.im : ℝ)) =
        ((-(2 * π * ((k 0 : ℝ) * w.re + (k 1 : ℝ) * w.im)) : ℝ) : ℂ) * I := by push_cast; ring
    rw [Torus.norm_sqTerm, hc]
    dsimp only
    rw [norm_mul, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, norm_zpow, norm_neg,
      norm_one, one_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hTc : ∀ k, Continuous (fun p : ℝ × ℝ => T k p.1 p.2) := by
    intro k
    rw [hT]
    fun_prop
  have hsT : ∀ s t, Summable (fun k => T k s t) := fun s t =>
    Summable.of_norm_bounded hsc (fun k => (hnT k s t).le)
  have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, sqDensity ((s : ℂ) + t * I - w) =
      (∑' k, c k * Complex.exp (2 * π * I * (k 0) * s) * (if k 1 = 0 then 1 else 0)).re := by
    intro s
    have h1 : ∫ t in (0 : ℝ)..1, (∑' k, T k s t) =
        ∑' k, ∫ t in (0 : ℝ)..1, T k s t := by
      refine (intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun k _ => ‖c k‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_).tsum_eq.symm
      · exact ((hTc k).comp (Continuous.prodMk_right s)).aestronglyMeasurable
      · exact Eventually.of_forall fun t _ => (hnT k s t).le
      · exact Eventually.of_forall fun t _ => hsc
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t _ => (hsT s t).hasSum
    have h2 : ∫ t in (0 : ℝ)..1, (∑' k, T k s t).re = (∫ t in (0 : ℝ)..1, ∑' k, T k s t).re := by
      have hci : Continuous (fun t => ∑' k, T k s t) :=
        continuous_tsum (fun k => (hTc k).comp (Continuous.prodMk_right s)) hsc
          (fun k t => (hnT k s t).le)
      exact Complex.reCLM.intervalIntegral_comp_comm (hci.intervalIntegrable _ _)
    rw [intervalIntegral.integral_congr (fun t _ => hterm s t), h2, h1]
    refine congrArg Complex.re (tsum_congr (fun k => ?_))
    rw [hT]
    dsimp only
    rw [intervalIntegral.integral_const_mul, integral_character]
  simp_rw [hinner]
  set U : (Fin 2 → ℤ) → ℝ → ℂ := fun k s =>
    c k * Complex.exp (2 * π * I * (k 0) * s) * (if k 1 = 0 then 1 else 0) with hU
  have hnU : ∀ k s, ‖U k s‖ ≤ ‖c k‖ := by
    intro k s
    rw [hU]
    dsimp only
    rw [norm_mul, norm_mul, hu, mul_one]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    split <;> simp
  have hUc : ∀ k, Continuous (U k) := by
    intro k
    rw [hU]
    fun_prop
  have h3 : ∫ s in (0 : ℝ)..1, (∑' k, U k s) = ∑' k, ∫ s in (0 : ℝ)..1, U k s := by
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ => ‖c k‖) (fun k => (hUc k).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun s _ => hnU k s)
      (Eventually.of_forall fun s _ => hsc) intervalIntegrable_const
      (Eventually.of_forall fun s _ =>
        (Summable.of_norm_bounded hsc (fun k => hnU k s)).hasSum)).tsum_eq.symm
  have h4 : ∫ s in (0 : ℝ)..1, (∑' k, U k s).re = (∫ s in (0 : ℝ)..1, ∑' k, U k s).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_tsum hUc hsc hnU).intervalIntegrable _ _)
  have h5 : ∑' k, ∫ s in (0 : ℝ)..1, U k s = 1 := by
    rw [tsum_eq_single (0 : Fin 2 → ℤ)]
    · rw [hU, hc]
      simp
    · intro k hk
      rw [hU]
      dsimp only
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_character]
      by_cases h0 : k 0 = 0
      · have h1 : k 1 ≠ 0 := by
          intro h1
          apply hk
          funext i
          fin_cases i
          exacts [h0, h1]
        rw [if_neg h1, mul_zero]
      · rw [if_neg h0, mul_zero, zero_mul]
  show ∫ s in (0 : ℝ)..1, (∑' k, U k s).re = 1
  rw [h4, h3, h5, Complex.one_re]

/-! ### The pair -/

noncomputable def dC : ℂ := (1 + I) / 2

lemma norm_magTrans_eq (a : ℂ) (u : ℂ → ℂ) (z : ℂ) : ‖magTrans a u z‖ = ‖u (z - a)‖ := by
  unfold magTrans
  rw [norm_mul]
  have e : (π : ℂ) * I * ((conj a * z).im : ℂ) = ((π * (conj a * z).im : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma isLLL_magTrans_const (a : ℂ) {u : ℂ → ℂ} (hu : IsLLL u) : IsLLL (magTrans a u) := by
  unfold IsLLL at hu ⊢
  have e : (fun z => magTrans a u z * (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ)) =
      fun z => Complex.exp (π * conj a * z - π * (‖a‖ ^ 2 / 2 : ℝ)) *
        (u (z - a) * (Real.exp (π * ‖z - a‖ ^ 2 / 2) : ℂ)) := by
    funext z
    unfold magTrans
    have key : Complex.exp (π * I * ((conj a * z).im : ℂ)) *
          (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ) =
        Complex.exp (π * conj a * z - π * (‖a‖ ^ 2 / 2 : ℝ)) *
          (Real.exp (π * ‖z - a‖ ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h1 : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj a * z).re + ‖a‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
        ring
      have h2 : conj a * z = ((conj a * z).re : ℂ) + ((conj a * z).im : ℂ) * I :=
        (re_add_im _).symm
      have h3 : (π : ℂ) * conj a * z = π * (((conj a * z).re : ℂ) + ((conj a * z).im : ℂ) * I) := by
        rw [← h2]; ring
      rw [h1, h3]
      push_cast
      ring
    linear_combination u (z - a) * key
  rw [e]
  have h1 : Differentiable ℂ (fun z => u (z - a) * (Real.exp (π * ‖z - a‖ ^ 2 / 2) : ℂ)) :=
    hu.comp (differentiable_id.sub_const a)
  exact ((differentiable_id.const_mul _ |>.sub_const _).cexp).mul h1

/-- magnetic translations commute up to a phase -/
lemma magTrans_comm (a b : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    magTrans a (magTrans b u) z =
      Complex.exp (2 * π * I * ((conj a * b).im : ℂ)) * magTrans b (magTrans a u) z := by
  unfold magTrans
  have e : z - a - b = z - b - a := by ring
  have key : Complex.exp (π * I * ((conj a * z).im : ℂ)) *
        Complex.exp (π * I * ((conj b * (z - a)).im : ℂ)) =
      Complex.exp (2 * π * I * ((conj a * b).im : ℂ)) *
        (Complex.exp (π * I * ((conj b * z).im : ℂ)) *
          Complex.exp (π * I * ((conj a * (z - b)).im : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h : (conj a * z).im + (conj b * (z - a)).im =
        2 * (conj a * b).im + ((conj b * z).im + (conj a * (z - b)).im) := by
      simp only [mul_im, conj_re, conj_im, sub_re, sub_im]
      ring
    have hc := congrArg (fun r : ℝ => (π : ℂ) * I * (r : ℂ)) h
    push_cast at hc
    linear_combination hc
  rw [e]
  linear_combination u (z - b - a) * key

lemma clat_basisOneI (k : Fin 2 → ℤ) :
    clat Complex.basisOneI k = (k 0 : ℂ) + (k 1 : ℂ) * I := by
  unfold clat
  rw [Complex.coe_basisOneI]
  simp

/-- **The square pair exists.**  There are admissible states over the unit square lattice which
form a square pair. -/
theorem exists_squarePair :
    ∃ (ω : Module.Basis (Fin 2) ℝ ℂ) (u₁ u₂ : ℂ → ℂ), carea ω = (1 : ℕ) ∧ IsLLL u₁ ∧ IsLLL u₂ ∧
      QuasiPeriodic ω u₁ ∧ QuasiPeriodic ω u₂ ∧ mass ω u₁ = 1 ∧ mass ω u₂ = 1 ∧
      IsSquarePair ω u₁ u₂ := by
  refine ⟨Complex.basisOneI, thetaLLL, magTrans dC thetaLLL, ?_, isLLL_thetaLLL,
    isLLL_magTrans_const _ isLLL_thetaLLL, ?_, ?_, ?_, ?_, ?_⟩
  · unfold carea
    rw [Complex.coe_basisOneI]
    simp
  · intro k
    refine ⟨Complex.exp (π * I * k 0 * k 1), ?_, fun z => ?_⟩
    · have e : (π : ℂ) * I * k 0 * k 1 = ((π * k 0 * k 1 : ℝ) : ℂ) * I := by push_cast; ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    · rw [clat_basisOneI, magTrans_thetaLLL]
  · intro k
    set a := clat Complex.basisOneI k with ha
    refine ⟨Complex.exp (2 * π * I * ((conj a * dC).im : ℂ)) *
      Complex.exp (π * I * k 0 * k 1), ?_, fun z => ?_⟩
    · have e1 : (2 : ℂ) * π * I * ((conj a * dC).im : ℂ) =
          ((2 * π * (conj a * dC).im : ℝ) : ℂ) * I := by push_cast; ring
      have e2 : (π : ℂ) * I * k 0 * k 1 = ((π * k 0 * k 1 : ℝ) : ℂ) * I := by push_cast; ring
      rw [norm_mul, e1, e2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [magTrans_comm]
      have h : magTrans a thetaLLL = fun z => Complex.exp (π * I * k 0 * k 1) * thetaLLL z := by
        funext w
        rw [ha, clat_basisOneI, magTrans_thetaLLL]
      rw [h]
      unfold magTrans
      ring
  · unfold mass
    simp_rw [norm_thetaLLL_sq]
    simpa using cellAvg_density 0
  · unfold mass
    simp_rw [norm_magTrans_eq, norm_thetaLLL_sq]
    exact cellAvg_density dC
  · refine ⟨1, 0, norm_one, fun k => ⟨k, ?_⟩, fun z => ?_, fun z => ?_⟩
    · rw [clat_basisOneI, one_mul]
    · rw [map_one, one_mul, sub_zero, norm_thetaLLL_sq]
    · rw [map_one, one_mul, sub_zero, norm_magTrans_eq, norm_thetaLLL_sq]
      rfl

/-- Given Theorem A, the value `E_sq(α)` is attained, so it is the minimum. -/
theorem eSqA_attained {α : ℝ} (h : TheoremA α) :
    ∃ (ω : Module.Basis (Fin 2) ℝ ℂ) (u₁ u₂ : ℂ → ℂ), carea ω = (1 : ℕ) ∧ IsLLL u₁ ∧ IsLLL u₂ ∧
      QuasiPeriodic ω u₁ ∧ QuasiPeriodic ω u₂ ∧ mass ω u₁ = 1 ∧ mass ω u₂ = 1 ∧
      energyA α ω u₁ u₂ = eSqA α := by
  obtain ⟨ω, u₁, u₂, hN, h1, h2, q1, q2, m1, m2, hp⟩ := exists_squarePair
  exact ⟨ω, u₁, u₂, hN, h1, h2, q1, q2, m1, m2,
    ((h ω 1 hN u₁ u₂ h1 h2 q1 q2 m1 m2).2).mpr hp⟩

end SQ
