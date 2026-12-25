import SQ.Interp.System

/-!
# Atoms grouped by frequency

`Π = ∑_{|l| ≤ k} q_l e^{πi t_l s}`, `t_l = 2l/P`.  For test functions with `Φ(-t) = conj Φ(t)` the
atoms `Π`, `Π/(s-m)`, `Π/(s-m)²` are sums over the atoms `t_l`, resp. integrals over the pieces
`[t_j, t_{j+1}]` of explicit densities.
-/

open MeasureTheory Set Complex intervalIntegral
open scoped Real ComplexConjugate

namespace SQ.Family

variable (F : Family)

def deg : Fin 3 → ℕ := ![1, 2, 0]
def swp : Fin 3 → Fin 3 := ![0, 2, 1]

noncomputable def tq (l : ℤ) : ℝ := 2 * l / F.P

open Polynomial in
noncomputable def Qr : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => (if h : j < F.k then C (F.fac ⟨j, h⟩ 2) + C 2 * X + C (F.fac ⟨j, h⟩ 1) * X ^ 2
      else 1) * Qr j

/-- `q_l` -/
noncomputable def qc (l : ℕ) : ℂ := (F.Qr F.k).coeff (F.k + l)

open Polynomial in
lemma Qr_eq_prod : ∀ j ≤ F.k, F.Qr j = ∏ i ∈ Finset.univ.filter (fun i : Fin F.k => i.val < j),
    ∑ e : Fin 3, C (F.fac i e) * X ^ deg e := by
  intro j
  induction j with
  | zero => intro _; simp [Qr]
  | succ j ih =>
    intro hj
    have hjk : j < F.k := hj
    have e : Finset.univ.filter (fun i : Fin F.k => i.val < j + 1) =
        insert ⟨j, hjk⟩ (Finset.univ.filter (fun i : Fin F.k => i.val < j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [e, Finset.prod_insert (by simp), ← ih (by omega), Qr, dif_pos hjk]
    congr 1
    have f0 : F.fac ⟨j, hjk⟩ 0 = 2 := rfl
    rw [Fin.sum_univ_three, f0]
    simp only [deg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, pow_one, pow_zero, mul_one]
    ring

open Polynomial in
lemma Qr_full : F.Qr F.k = ∑ ε : F.Mode, C (F.coef ε) * X ^ (∑ i, deg (ε i)) := by
  rw [F.Qr_eq_prod F.k le_rfl]
  have e : Finset.univ.filter (fun i : Fin F.k => i.val < F.k) = Finset.univ := by
    rw [Finset.filter_true_of_mem]; exact fun i _ => i.2
  rw [e, Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coef, map_prod]

lemma coeff_Qr (n : ℕ) : (F.Qr F.k).coeff n =
    ∑ ε : F.Mode, if n = ∑ i, deg (ε i) then F.coef ε else 0 := by
  rw [F.Qr_full, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl (fun ε _ => Polynomial.coeff_C_mul_X_pow _ _ _)

lemma sum_deg_le (ε : F.Mode) : ∑ i, deg (ε i) ≤ 2 * F.k := by
  have h : ∀ e : Fin 3, deg e ≤ 2 := by decide
  refine (Finset.sum_le_sum (fun i _ => h (ε i))).trans ?_
  simp [mul_comm]

lemma sum_coef_eq (Ψ : ℕ → ℂ) : ∑ ε : F.Mode, F.coef ε * Ψ (∑ i, deg (ε i)) =
    ∑ n ∈ Finset.range (2 * F.k + 1), (F.Qr F.k).coeff n * Ψ n := by
  simp_rw [F.coeff_Qr, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (2 * F.k + 1)), if_pos]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (F.sum_deg_le ε))

lemma freq_eq (ε : F.Mode) : F.freq ε = F.tq ((∑ i, deg (ε i) : ℕ) - (F.k : ℤ)) := by
  unfold freq tq
  have h : ∀ e : Fin 3, dlt e = (deg e : ℝ) - 1 := by
    intro e; fin_cases e <;> simp [dlt, deg] <;> norm_num
  congr 2
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  push_cast
  simp

lemma conj_fac (j : Fin F.k) (e : Fin 3) : conj (F.fac j e) = F.fac j (swp e) := by
  have h : ∀ x : ℝ, conj (Complex.exp (-(2 * π * I * x / F.P))) =
      Complex.exp (2 * π * I * x / F.P) := by
    intro x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h' : ∀ x : ℝ, conj (Complex.exp (2 * π * I * x / F.P)) =
      Complex.exp (-(2 * π * I * x / F.P)) := by
    intro x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  fin_cases e
  · show conj (2 : ℂ) = 2
    exact map_ofNat _ 2
  · show conj (-Complex.exp (-(2 * π * I * F.r j / F.P))) = -Complex.exp (2 * π * I * F.r j / F.P)
    rw [map_neg, h]
  · show conj (-Complex.exp (2 * π * I * F.r j / F.P)) = -Complex.exp (-(2 * π * I * F.r j / F.P))
    rw [map_neg, h']

lemma conj_coeff {n : ℕ} (hn : n ≤ 2 * F.k) :
    conj ((F.Qr F.k).coeff n) = (F.Qr F.k).coeff (2 * F.k - n) := by
  have hsw : Function.Involutive (fun ε : F.Mode => fun i => swp (ε i)) := by
    intro ε
    funext i
    have : ∀ e : Fin 3, swp (swp e) = e := by decide
    exact this _
  rw [F.coeff_Qr, F.coeff_Qr, map_sum]
  refine Fintype.sum_bijective _ hsw.bijective _ _ (fun ε => ?_)
  have hd : (∑ i, deg (swp (ε i))) + ∑ i, deg (ε i) = 2 * F.k := by
    rw [← Finset.sum_add_distrib]
    have : ∀ e : Fin 3, deg (swp e) + deg e = 2 := by decide
    simp [this, mul_comm]
  have hiff : n = ∑ i, deg (ε i) ↔ 2 * F.k - n = ∑ i, deg (swp (ε i)) := by
    have := F.sum_deg_le ε
    omega
  by_cases h : n = ∑ i, deg (ε i)
  · rw [if_pos h, if_pos (hiff.mp h), coef, coef, map_prod]
    exact Finset.prod_congr rfl (fun i _ => F.conj_fac i (ε i))
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), map_zero]

lemma sum_range_sym (f : ℕ → ℂ) (k : ℕ) : ∑ n ∈ Finset.range (2 * k + 1), f n =
    f k + ∑ i ∈ Finset.range k, (f (k + (i + 1)) + f (k - (i + 1))) := by
  rw [show 2 * k + 1 = k + (k + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    Finset.sum_add_distrib]
  have h : ∑ i ∈ Finset.range k, f (k - (i + 1)) = ∑ i ∈ Finset.range k, f i := by
    rw [← Finset.sum_range_reflect f k]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1; omega
  rw [h, add_zero]
  ring

lemma sum_Ioc_eq (f : ℕ → ℂ) (k : ℕ) :
    ∑ l ∈ Finset.Ico 1 (k + 1), f l = ∑ i ∈ Finset.range k, f (i + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- The central identity: grouping by frequency and pairing `±l`. -/
lemma sum_coef_sym (Ψ : ℤ → ℂ) (h : ∀ l, Ψ (-l) = conj (Ψ l)) :
    ∑ ε : F.Mode, F.coef ε * Ψ ((∑ i, deg (ε i) : ℕ) - (F.k : ℤ)) =
      F.qc 0 * Ψ 0 + ∑ l ∈ Finset.Ico 1 (F.k + 1), (F.qc l * Ψ l + conj (F.qc l * Ψ l)) := by
  rw [F.sum_coef_eq (fun n => Ψ (n - (F.k : ℤ))), sum_range_sym, sum_Ioc_eq]
  congr 1
  · rw [qc, add_zero, sub_self]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik := Finset.mem_range.mp hi
    have h1 : ((F.k + (i + 1) : ℕ) : ℤ) - F.k = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((F.k - (i + 1) : ℕ) : ℤ) - F.k = -((i + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]; ring
    have h3 : (F.Qr F.k).coeff (F.k - (i + 1)) = conj (F.qc (i + 1)) := by
      rw [qc, F.conj_coeff (by omega)]
      congr 1; omega
    rw [h1, h2, h, h3, map_mul]
    rfl

/-! ### The three atoms -/

noncomputable def psi0 (Φ : ℝ → ℂ) (f : ℝ) : ℂ := Φ f
noncomputable def psi1 (Φ : ℝ → ℂ) (m f : ℝ) : ℂ :=
  Complex.exp (π * I * f * m) * (π * I * f) *
    ∫ u in (0 : ℝ)..1, Complex.exp (-(π * I * f * m) * u) * Φ (f * u)
noncomputable def psi2 (Φ : ℝ → ℂ) (m f : ℝ) : ℂ :=
  Complex.exp (π * I * f * m) * (π * I * f) ^ 2 *
    ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * I * f * m) * u) * Φ (f * u)

lemma app_A0_eq (Φ : ℝ → ℂ) : F.A0.app Φ = ∑ ε : F.Mode, F.coef ε * psi0 Φ (F.freq ε) := by
  unfold Atom.app A0 psi0
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  simp

lemma app_A1_eq' (m : ℝ) (Φ : ℝ → ℂ) :
    (F.A1 m).app Φ = ∑ ε : F.Mode, F.coef ε * psi1 Φ m (F.freq ε) := by
  unfold Atom.app
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  unfold psi1
  rw [intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← mul_assoc,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show F.coef ε * Complex.exp (π * I * F.freq ε * m) * (π * I * F.freq ε)
    * Complex.exp (-(π * I * F.freq ε * m) * u) * Φ (F.freq ε * u) = _
  ring

lemma app_A2_eq' (m : ℝ) (Φ : ℝ → ℂ) :
    (F.A2 m).app Φ = ∑ ε : F.Mode, F.coef ε * psi2 Φ m (F.freq ε) := by
  unfold Atom.app
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  unfold psi2
  rw [intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← mul_assoc,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show F.coef ε * Complex.exp (π * I * F.freq ε * m) * (π * I * F.freq ε) ^ 2
    * ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * I * F.freq ε * m) * u) * Φ (F.freq ε * u) = _
  ring

/-- `Φ(-t) = conj Φ(t)` -/
def Sym (Φ : ℝ → ℂ) : Prop := ∀ t, Φ (-t) = conj (Φ t)

lemma tq_neg (l : ℤ) : F.tq (-l) = -F.tq l := by unfold tq; push_cast; ring
lemma tq_zero : F.tq 0 = 0 := by simp [tq]

lemma conj_exp_piI (a b : ℝ) :
    conj (Complex.exp (π * I * a * b)) = Complex.exp (π * I * (-a : ℝ) * b) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma conj_exp_neg (a b u : ℝ) : conj (Complex.exp (-(π * I * a * b) * u)) =
    Complex.exp (-(π * I * (-a : ℝ) * b) * u) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma psi1_neg {Φ : ℝ → ℂ} (h : Sym Φ) (m f : ℝ) : psi1 Φ m (-f) = conj (psi1 Φ m f) := by
  unfold psi1
  rw [map_mul, map_mul, conj_exp_piI, ← intervalIntegral_conj]
  congr 1
  · congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    show _ = _
    rw [map_mul, conj_exp_neg, neg_mul f u, h]

lemma psi2_neg {Φ : ℝ → ℂ} (h : Sym Φ) (m f : ℝ) : psi2 Φ m (-f) = conj (psi2 Φ m f) := by
  unfold psi2
  rw [map_mul, map_mul, conj_exp_piI, ← intervalIntegral_conj]
  congr 1
  · congr 1
    simp only [map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    show _ = _
    rw [map_mul, map_mul, conj_exp_neg, Complex.conj_ofReal, neg_mul f u, h]

noncomputable def Bm (j : ℕ) (m : ℝ) : ℂ :=
  ∑ l ∈ Finset.Ico (j + 1) (F.k + 1), F.qc l * Complex.exp (π * I * F.tq l * m)
noncomputable def Am (j : ℕ) (m : ℝ) : ℂ :=
  ∑ l ∈ Finset.Ico (j + 1) (F.k + 1), F.qc l * F.tq l * Complex.exp (π * I * F.tq l * m)

/-- The densities of `Π/(s-m)²` and `Π/(s-m)` on the piece `j`. -/
noncomputable def g2 (j : ℕ) (m : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(π * I * t * m)) * (-(π : ℂ) ^ 2 * (F.Am j m - t * F.Bm j m))
noncomputable def g1 (j : ℕ) (m : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(π * I * t * m)) * (π * I * F.Bm j m)

lemma continuous_g2 (j : ℕ) (m : ℝ) : Continuous (F.g2 j m) := by unfold g2; fun_prop
lemma continuous_g1 (j : ℕ) (m : ℝ) : Continuous (F.g1 j m) := by unfold g1; fun_prop

lemma tq_pos {l : ℕ} (hl : 1 ≤ l) : 0 < F.tq l := by
  unfold tq
  have := F.hP
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  positivity

lemma psi2_pos {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    psi2 Φ m T = Complex.exp (π * I * T * m) * (π * I) ^ 2 *
      ∫ t in (0 : ℝ)..T, ((T - t : ℝ) : ℂ) * Complex.exp (-(π * I * t * m)) * Φ t := by
  set g : ℝ → ℂ := fun t => ((T - t : ℝ) : ℂ) * Complex.exp (-(π * I * t * m)) * Φ t with hg
  have h := intervalIntegral.integral_comp_mul_left g (a := 0) (b := 1) hT.ne'
  rw [mul_zero, mul_one] at h
  have h2 : (∫ u in (0 : ℝ)..1, g (T * u)) = (T : ℂ) *
      ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * I * T * m) * u) * Φ (T * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have e : Complex.exp (-(π * I * ((T * u : ℝ) : ℂ) * m)) =
        Complex.exp (-(π * I * T * m) * u) := by
      congr 1; push_cast; ring
    simp only [hg]
    rw [e]
    push_cast; ring
  rw [h2, Complex.real_smul] at h
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h3 : (∫ t in (0 : ℝ)..T, g t) = (T : ℂ) ^ 2 *
      ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * I * T * m) * u) * Φ (T * u) := by
    rw [Complex.ofReal_inv] at h
    have := congrArg (fun z => (T : ℂ) * z) h
    simp only [← mul_assoc] at this
    rw [mul_inv_cancel₀ hT', one_mul] at this
    rw [← this]; ring
  unfold psi2
  rw [h3]
  ring

lemma psi1_pos {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    psi1 Φ m T = Complex.exp (π * I * T * m) * (π * I) *
      ∫ t in (0 : ℝ)..T, Complex.exp (-(π * I * t * m)) * Φ t := by
  set g : ℝ → ℂ := fun t => Complex.exp (-(π * I * t * m)) * Φ t with hg
  have h := intervalIntegral.integral_comp_mul_left g (a := 0) (b := 1) hT.ne'
  rw [mul_zero, mul_one] at h
  have h2 : (∫ u in (0 : ℝ)..1, g (T * u)) =
      ∫ u in (0 : ℝ)..1, Complex.exp (-(π * I * T * m) * u) * Φ (T * u) := by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have e : Complex.exp (-(π * I * ((T * u : ℝ) : ℂ) * m)) =
        Complex.exp (-(π * I * T * m) * u) := by
      congr 1; push_cast; ring
    simp only [hg]
    rw [e]
  rw [h2, Complex.real_smul] at h
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h3 : (∫ t in (0 : ℝ)..T, g t) = (T : ℂ) *
      ∫ u in (0 : ℝ)..1, Complex.exp (-(π * I * T * m) * u) * Φ (T * u) := by
    rw [h, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hT', one_mul]
  unfold psi1
  rw [h3]
  ring

lemma integral_pieces {g : ℝ → ℂ} (hg : Continuous g) (l : ℕ) :
    ∫ t in (0 : ℝ)..F.tq l, g t = ∑ j ∈ Finset.range l, ∫ t in F.tq j..F.tq (j + 1 : ℕ), g t := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => F.tq j)
    (fun _ _ => hg.intervalIntegrable _ _)]
  have h0 : F.tq ((0 : ℕ) : ℤ) = 0 := by rw [Nat.cast_zero, F.tq_zero]
  rw [h0]

lemma swap_pieces (G : ℕ → ℕ → ℂ) (k : ℕ) :
    ∑ l ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.range l, G l j =
      ∑ j ∈ Finset.range k, ∑ l ∈ Finset.Ico (j + 1) (k + 1), G l j := by
  refine Finset.sum_comm' (fun l j => ?_)
  simp only [Finset.mem_Ico, Finset.mem_range]
  omega

/-- `Π/(s-m)` through the densities `g1`. -/
theorem app_A1_grouped {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (h : Sym Φ) (m : ℝ) :
    (F.A1 m).app Φ =
      (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g1 j m t * Φ t) +
      conj (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g1 j m t * Φ t) := by
  rw [F.app_A1_eq']
  simp_rw [F.freq_eq]
  rw [F.sum_coef_sym (fun l => psi1 Φ m (F.tq l))
    (fun l => by rw [F.tq_neg]; exact psi1_neg h m _)]
  have h0 : psi1 Φ m (F.tq 0) = 0 := by
    rw [F.tq_zero]; unfold psi1; simp
  rw [h0, mul_zero, zero_add, Finset.sum_add_distrib, ← map_sum]
  have key : ∑ l ∈ Finset.Ico 1 (F.k + 1), F.qc l * psi1 Φ m (F.tq l) =
      ∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g1 j m t * Φ t := by
    set φ : ℝ → ℂ := fun t => Complex.exp (-(π * I * t * m)) * Φ t with hφ
    have hφc : Continuous φ := by rw [hφ]; fun_prop
    have h1 : ∀ l ∈ Finset.Ico 1 (F.k + 1), F.qc l * psi1 Φ m (F.tq l) =
        ∑ j ∈ Finset.range l, F.qc l * Complex.exp (π * I * F.tq l * m) * (π * I) *
          ∫ t in F.tq j..F.tq (j + 1 : ℕ), φ t := by
      intro l hl
      have hl1 := (Finset.mem_Ico.mp hl).1
      rw [psi1_pos hΦ m (F.tq_pos hl1), ← Finset.mul_sum, ← F.integral_pieces hφc]
      simp only [hφ]
      ring
    rw [Finset.sum_congr rfl h1, swap_pieces]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hφ, g1, Bm]
    ring
  rw [key]

/-- `Π/(s-m)²` through the densities `g2`. -/
theorem app_A2_grouped {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (h : Sym Φ) (m : ℝ) :
    (F.A2 m).app Φ =
      (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g2 j m t * Φ t) +
      conj (∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g2 j m t * Φ t) := by
  rw [F.app_A2_eq']
  simp_rw [F.freq_eq]
  rw [F.sum_coef_sym (fun l => psi2 Φ m (F.tq l))
    (fun l => by rw [F.tq_neg]; exact psi2_neg h m _)]
  have h0 : psi2 Φ m (F.tq 0) = 0 := by
    rw [F.tq_zero]; unfold psi2; simp
  rw [h0, mul_zero, zero_add, Finset.sum_add_distrib, ← map_sum]
  have key : ∑ l ∈ Finset.Ico 1 (F.k + 1), F.qc l * psi2 Φ m (F.tq l) =
      ∑ j ∈ Finset.range F.k, ∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g2 j m t * Φ t := by
    set φ : ℝ → ℂ := fun t => Complex.exp (-(π * I * t * m)) * Φ t with hφ
    set ψ : ℝ → ℂ := fun t => (t : ℂ) * (Complex.exp (-(π * I * t * m)) * Φ t) with hψ
    have hφc : Continuous φ := by rw [hφ]; fun_prop
    have hψc : Continuous ψ := by rw [hψ]; fun_prop
    have h1 : ∀ l ∈ Finset.Ico 1 (F.k + 1), F.qc l * psi2 Φ m (F.tq l) =
        ∑ j ∈ Finset.range l, F.qc l * Complex.exp (π * I * F.tq l * m) * (π * I) ^ 2 *
          ((F.tq l : ℂ) * (∫ t in F.tq j..F.tq (j + 1 : ℕ), φ t) -
            ∫ t in F.tq j..F.tq (j + 1 : ℕ), ψ t) := by
      intro l hl
      have hl1 := (Finset.mem_Ico.mp hl).1
      have e : (∫ t in (0 : ℝ)..F.tq l, ((F.tq l - t : ℝ) : ℂ) *
            Complex.exp (-(π * I * t * m)) * Φ t) =
          (F.tq l : ℂ) * (∫ t in (0 : ℝ)..F.tq l, φ t) - ∫ t in (0 : ℝ)..F.tq l, ψ t := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (f := fun t => (F.tq l : ℂ) * φ t)
            ((continuous_const.mul hφc).intervalIntegrable _ _) (hψc.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        simp only [hφ, hψ]
        push_cast; ring
      rw [psi2_pos hΦ m (F.tq_pos hl1), e, F.integral_pieces hφc, F.integral_pieces hψc,
        Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl h1, swap_pieces]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    set Iφ := ∫ t in F.tq j..F.tq (j + 1 : ℕ), φ t with hIφ
    set Iψ := ∫ t in F.tq j..F.tq (j + 1 : ℕ), ψ t with hIψ
    have e : (∫ t in F.tq j..F.tq (j + 1 : ℕ), F.g2 j m t * Φ t) =
        -(π : ℂ) ^ 2 * (F.Am j m * Iφ - F.Bm j m * Iψ) := by
      rw [hIφ, hIψ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (f := fun t => F.Am j m * φ t)
          (g := fun t => F.Bm j m * ψ t) ((continuous_const.mul hφc).intervalIntegrable _ _)
          ((continuous_const.mul hψc).intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [hφ, hψ, g2]
      ring
    rw [e]
    unfold Am Bm
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_pow, Complex.I_sq]
    ring
  rw [key]

/-- `Π` through its atoms. -/
theorem app_A0_grouped {Φ : ℝ → ℂ} (h : Sym Φ) :
    F.A0.app Φ = F.qc 0 * Φ 0 + ∑ l ∈ Finset.Ico 1 (F.k + 1),
      (F.qc l * Φ (F.tq l) + conj (F.qc l * Φ (F.tq l))) := by
  rw [F.app_A0_eq]
  simp_rw [F.freq_eq]
  rw [F.sum_coef_sym (fun l => psi0 Φ (F.tq l))
    (fun l => by unfold psi0; rw [F.tq_neg]; exact h _)]
  simp only [psi0, F.tq_zero]

/-! ### Mass bounds -/

/-- `∑_{0 ≤ l ≤ k} |q_l|` -/
noncomputable def qsum : ℝ := ∑ l ∈ Finset.range (F.k + 1), ‖F.qc l‖

lemma sum_norm_coeff_le : ∑ n ∈ Finset.range (2 * F.k + 1), ‖(F.Qr F.k).coeff n‖ ≤
    2 * F.qsum := by
  have e := sum_range_sym (fun n => (‖(F.Qr F.k).coeff n‖ : ℂ)) F.k
  have e' : ∑ n ∈ Finset.range (2 * F.k + 1), ‖(F.Qr F.k).coeff n‖ =
      ‖(F.Qr F.k).coeff F.k‖ + ∑ i ∈ Finset.range F.k,
        (‖(F.Qr F.k).coeff (F.k + (i + 1))‖ + ‖(F.Qr F.k).coeff (F.k - (i + 1))‖) := by
    exact_mod_cast e
  have h3 : ∀ i ∈ Finset.range F.k,
      ‖(F.Qr F.k).coeff (F.k + (i + 1))‖ + ‖(F.Qr F.k).coeff (F.k - (i + 1))‖ =
        2 * ‖F.qc (i + 1)‖ := by
    intro i hi
    have hik := Finset.mem_range.mp hi
    have : (F.Qr F.k).coeff (F.k - (i + 1)) = conj (F.qc (i + 1)) := by
      rw [qc, F.conj_coeff (by omega)]
      congr 1; omega
    rw [this, RCLike.norm_conj, two_mul]
    rfl
  rw [e', Finset.sum_congr rfl h3, ← Finset.mul_sum]
  unfold qsum
  rw [Finset.sum_range_succ']
  have h0 : (F.Qr F.k).coeff F.k = F.qc 0 := rfl
  rw [h0]
  nlinarith [norm_nonneg (F.qc 0)]

lemma norm_sum_le_of_psi (ψ : ℝ → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ f, |f| ≤ F.band → ‖ψ f‖ ≤ B) :
    ‖∑ ε : F.Mode, F.coef ε * ψ (F.freq ε)‖ ≤ 2 * F.qsum * B := by
  simp_rw [F.freq_eq]
  rw [F.sum_coef_eq (fun n => ψ (F.tq (n - (F.k : ℤ))))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun n => ‖(F.Qr F.k).coeff n‖ * B) (fun n hn => ?_)) ?_
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (hB _ ?_) (norm_nonneg _)
    have hn' := Finset.mem_range.mp hn
    unfold tq band
    have hP := F.hP
    rw [abs_div, abs_of_pos hP, abs_mul, abs_two]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hP.le
    rw [abs_le]
    have h1 : (n : ℝ) ≤ 2 * F.k := by exact_mod_cast (by omega : n ≤ 2 * F.k)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right F.sum_norm_coeff_le hB0

lemma norm_phase (a b : ℝ) : ‖Complex.exp (π * I * a * b)‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]

lemma norm_phase_neg (a b u : ℝ) : ‖Complex.exp (-(π * I * a * b) * u)‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]

lemma norm_piI (f : ℝ) : ‖(π : ℂ) * I * f‖ = π * |f| := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one]

lemma norm_app_A0_le {Φ : ℝ → ℂ} {S : ℝ} (hS : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ S) :
    ‖F.A0.app Φ‖ ≤ 2 * F.qsum * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by rw [abs_zero]; exact F.band_nonneg))
  rw [F.app_A0_eq]
  exact F.norm_sum_le_of_psi (psi0 Φ) hS0 hS

lemma abs_mul_unit {f u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : |f * u| ≤ |f| := by
  rw [abs_mul, abs_of_pos hu.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hu.2

lemma norm_app_A1_le (m : ℝ) {Φ : ℝ → ℂ} {S : ℝ} (hS : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ S) :
    ‖(F.A1 m).app Φ‖ ≤ 2 * F.qsum * (π * F.band * S) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by rw [abs_zero]; exact F.band_nonneg))
  have hb := F.band_nonneg
  rw [F.app_A1_eq']
  refine F.norm_sum_le_of_psi (psi1 Φ m) (by positivity) (fun f hf => ?_)
  unfold psi1
  rw [norm_mul, norm_mul, norm_phase, one_mul, norm_piI]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hf Real.pi_pos.le) ?_ (norm_nonneg _)
    (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := S) (a := 0) (b := 1)
    (f := fun u : ℝ => Complex.exp (-(π * I * f * m) * u) * Φ (f * u)) (fun u hu => ?_)
  · simpa using h
  · rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul, norm_phase_neg, one_mul]
    exact hS _ ((abs_mul_unit hu).trans hf)

lemma norm_app_A2_le (m : ℝ) {Φ : ℝ → ℂ} {S : ℝ} (hS : ∀ t, |t| ≤ F.band → ‖Φ t‖ ≤ S) :
    ‖(F.A2 m).app Φ‖ ≤ 2 * F.qsum * ((π * F.band) ^ 2 * S) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by rw [abs_zero]; exact F.band_nonneg))
  have hb := F.band_nonneg
  rw [F.app_A2_eq']
  refine F.norm_sum_le_of_psi (psi2 Φ m) (by positivity) (fun f hf => ?_)
  unfold psi2
  rw [norm_mul, norm_mul, norm_phase, one_mul, norm_pow, norm_piI]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hf Real.pi_pos.le) 2) ?_ (norm_nonneg _) (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := S) (a := 0) (b := 1)
    (f := fun u : ℝ => ((1 - u : ℝ) : ℂ) * Complex.exp (-(π * I * f * m) * u) * Φ (f * u))
    (fun u hu => ?_)
  · simpa using h
  · rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul, norm_mul, norm_phase_neg, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hu.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])).trans
      (hS _ ((abs_mul_unit hu).trans hf))

end SQ.Family
