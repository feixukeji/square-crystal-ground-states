import SQ.B.Tail
import SQ.Num.Reference
import SQ.Num.Signs
import SQ.Cert.Pi

/-!
# The certificate of theorem B from the checks
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ SQ.Family

/-! ### The families -/

lemma famOk_ofNat (P : ℕ) (hP : 0 < P) (R : Finset ℕ) (hR : ∀ r ∈ R, r < P) (B : Blk) (l : List ℕ)
    (k : ℕ) (hk : R.card = k) (hmem : ∀ i : Fin k, l.getD i.val 0 ∈ R)
    (hmono : StrictMono (fun i : Fin k => l.getD i.val 0)) (hBP : B.P = P)
    (hBres : B.res = (l.map (2 * ·)).toArray) (hlen : l.length = k) :
    FamOk (Family.ofNat P hP R hR) B := by
  have hu := Finset.orderEmbOfFin_unique (s := R) (k := k) hk (f := fun i => l.getD i.val 0)
    hmem hmono
  refine ⟨?_, ?_, fun j => ?_⟩
  · show (P : ℝ) = (B.P : ℝ)
    rw [hBP]
  · show R.card = B.res.size
    rw [hBres, List.size_toArray, List.length_map, hlen, hk]
  · have hj : j.val < k := hk ▸ j.2
    have e : R.orderEmbOfFin rfl j = l.getD j.val 0 := by
      have h1 := congrFun hu ⟨j.val, hj⟩
      rw [h1]
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    show ((R.orderEmbOfFin rfl j : ℕ) : ℝ) = (B.res.getD j.val 0 : ℝ) / 2
    have hjl : j.val < l.length := hlen ▸ hj
    rw [e, hBres, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
    simp only [Option.map_some, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
    ring

lemma famOk_B (D : DataB) (a : Fin 4) : FamOk (famB a) (aget (blksB D) a) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by revert a; decide) with h | h | h | h <;> subst h
  · exact famOk_ofNat 72 (by norm_num) resB1 resB1_lt _ resB1n 35 resB1_card (by decide)
      (by decide) rfl rfl rfl
  · refine ⟨?_, rfl, fun j => ?_⟩
    · show (18 : ℝ) = ((18 : ℕ) : ℝ)
      norm_num
    · show ((![1, 5, 9, 13, 17, 25, 29] j : ℕ) : ℝ) / 2 = _
      have e : (aget (blksB D) 1).res = #[1, 5, 9, 13, 17, 25, 29] := rfl
      show _ = (((aget (blksB D) 1).res.getD j.val 0 : ℕ) : ℝ) / 2
      rw [e]
      obtain ⟨v, hv⟩ := j
      have hv7 : v < 7 := hv
      interval_cases v <;> rfl
  · exact famOk_ofNat 72 (by norm_num) resBp resBp_lt _ resBpn 21 resBp_card (by decide)
      (by decide) rfl rfl rfl
  · refine ⟨?_, rfl, fun j => ?_⟩
    · show (((4 : ℕ)) : ℝ) = _
      rfl
    · show ((({1} : Finset ℕ).orderEmbOfFin rfl j : ℕ) : ℝ) = _
      have h : ({1} : Finset ℕ).orderEmbOfFin rfl j = 1 := by
        have := Finset.orderEmbOfFin_mem ({1} : Finset ℕ) rfl j
        simpa using this
      rw [h]
      have e : (aget (blksB D) 3).res = #[2] := rfl
      show _ = (((aget (blksB D) 3).res.getD j.val 0 : ℕ) : ℝ) / 2
      rw [e]
      obtain ⟨v, hv⟩ := j
      have hv1 : v < 1 := hv
      interval_cases v
      norm_num

/-! ### Near the singularity -/

/-- the lower bound of `valCheck` -/
lemma value_lb {lo0 : ℕ} {f : Jf} {F : ℕ → ℝ → ℝ} (h : JfOk lo0 f F) {cn rn : ℕ}
    (hc : cellOk cn rn = true) (hlo : lo0 ≤ cn - rn) :
    ∀ y ∈ Icc ((cn : ℝ) / 4096 - rn / 4096) ((cn : ℝ) / 4096 + rn / 4096),
      (lbVal (f cn rn).1 (f cn rn).2 KT : ℝ) ≤ F 0 y * 2 ^ 128 := by
  obtain ⟨h0, -, -, -⟩ := cellOk_spec hc
  intro y hy
  have hρ : (0 : ℝ) < rn / 4096 := by
    have : (0 : ℝ) < rn := by exact_mod_cast h0
    positivity
  set c : ℝ := cn / 4096 with hcd
  set ρ : ℝ := rn / 4096 with hρd
  set σ := (y - c) / ρ with hσd
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hy' : y = c + ρ * σ := by rw [hσd]; field_simp; ring
  have ht := taylor_units h hc hlo hσ
  rw [← hcd, ← hρd, ← hy'] at ht
  set T : ℕ → ℝ := fun k => F k c * ρ ^ k * 2 ^ 128 with hT
  have hKT : KT = 23 + 1 := rfl
  have hsum : ∑ k ∈ Finset.range KT, F k c * ρ ^ k * 2 ^ 128 * σ ^ k =
      T 0 + ∑ k ∈ Finset.range 23, T (k + 1) * σ ^ (k + 1) := by
    rw [hKT, Finset.sum_range_succ', add_comm, pow_zero, mul_one]
    congr 1
    simp [hT]
  have h1 : |∑ k ∈ Finset.range 23, T (k + 1) * σ ^ (k + 1)| ≤
      (sumNat (fun k => (aget (f cn rn).1 (k + 1)).absHi) (KT - 1) : ℝ) := by
    rw [sumNat_eq, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    have hk' : k + 1 < KT := by have := Finset.mem_range.mp hk; rw [hKT]; omega
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)).trans
      (abs_coeff_le h hc hlo hk')
  have h2 := lo_le' (h.coeff cn rn hc hlo 0 (by decide))
  have h3 : ((f cn rn).2 : ℝ) * |σ| ^ KT ≤ ((f cn rn).2 : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)
  unfold lbVal
  rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hT0 : F 0 c * ρ ^ 0 * 2 ^ 128 = T 0 := rfl
  rw [hT0] at h2
  have ha := (abs_le.mp ht).1
  rw [hsum] at ha
  have hb := (abs_le.mp h1).1
  linarith

lemma isJet_zero : IsJet (fun _ _ => (0 : ℝ)) := fun k x => by
  simpa using hasDerivAt_const x (0 : ℝ)

lemma tgtOk_zero (pr : Prob) (u : ℝ) :
    TgtOk pr 4 tgtZero (fun _ _ _ => 0) u (fun _ => 0) := by
  refine ⟨fun _ => Nat.zero_le _, fun _ => isJet_zero, fun a cn rn K _ _ _ _ => ?_,
    fun a cn rn K _ _ _ _ y _ => ?_⟩
  · refine ⟨fun _ _ => 0, fun j _ i hi => ?_, fun i _ => ?_⟩
    · show (aget (memo K (fun _ => RB.zero)) i).Mem 0
      rw [aget_memo _ hi]
      exact RB.mem_zero
    · simp [tgtZero]
  · simp [tgtZero]

/-- `VS - W`, increasing in `δ` and decreasing in `y` -/
lemma Iint_sub_mono {y y' c c' : ℝ} (hy : 0 < y) (hyy : y ≤ y') (hc : 0 ≤ c) (hcc : c ≤ c') :
    Iint 0 y' 0 - Iint 0 y' c ≤ Iint 0 y 0 - Iint 0 y c' := by
  have hy' : 0 < y' := hy.trans_le hyy
  unfold Iint
  rw [← integral_sub (integrable_Ig _ hy' le_rfl) (integrable_Ig _ hy' hc),
    ← integral_sub (integrable_Ig _ hy le_rfl) (integrable_Ig _ hy (hc.trans hcc))]
  refine setIntegral_mono_on ((integrable_Ig _ hy' le_rfl).sub (integrable_Ig _ hy' hc))
    ((integrable_Ig _ hy le_rfl).sub (integrable_Ig _ hy (hc.trans hcc))) measurableSet_Ioi
    (fun u hu => ?_)
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hπ := Real.pi_pos
  have e : ∀ z w : ℝ, Ig 0 z w u = u ^ (((0 : ℤ) : ℝ) - 1 / 2) * Real.exp (-π * z * u) *
      Real.exp (-(π * w / u)) := by
    intro z w; unfold Ig; rw [mul_assoc (u ^ _), ← Real.exp_add]; ring_nf
  have e1 : ∀ z w : ℝ, Ig 0 z 0 u - Ig 0 z w u =
      u ^ (((0 : ℤ) : ℝ) - 1 / 2) * Real.exp (-π * z * u) * (1 - Real.exp (-(π * w / u))) := by
    intro z w; rw [e, e, mul_zero, zero_div, neg_zero, Real.exp_zero]; ring
  rw [e1, e1]
  have h0 : 0 ≤ u ^ (((0 : ℤ) : ℝ) - 1 / 2) := Real.rpow_nonneg hu0.le _
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0) ?_ ?_
    (mul_nonneg h0 (Real.exp_pos _).le)
  · have : π * y * u ≤ π * y' * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyy hπ.le) hu0.le
    linarith
  · have : π * c / u ≤ π * c' / u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hπ.le) hu0.le
    have := Real.exp_le_exp.mpr (neg_le_neg this)
    linarith
  · have h1 : 0 ≤ π * c / u := by positivity
    have := Real.exp_le_one_iff.mpr (show -(π * c / u) ≤ 0 by linarith)
    linarith

lemma Zh_le_zero (d : ℝ) {y : ℝ} (hy : 0 ≤ y) : Zh d y ≤ Zh d 0 := by
  have hπ := Real.pi_pos
  have key : ∀ z : ℝ, 0 ≤ z → IntegrableOn (fun τ => wgt τ * (π / τ) * (1 - Real.exp (-τ * d ^ 2))
      * Real.exp (-(π ^ 2 * z) / τ)) (Ioc 0 π) ∧
      ∀ τ ∈ Ioc 0 π, 0 ≤ wgt τ * (π / τ) * (1 - Real.exp (-τ * d ^ 2)) := by
    intro z hz
    have hb : ∀ τ ∈ Ioc 0 π, 0 ≤ (π / τ) * (1 - Real.exp (-τ * d ^ 2)) ∧
        (π / τ) * (1 - Real.exp (-τ * d ^ 2)) ≤ π * d ^ 2 := by
      intro τ hτ
      have hτ0 := hτ.1
      have h1 : Real.exp (-τ * d ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg d])
      have h2 := Real.add_one_le_exp (-τ * d ^ 2)
      refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hτ0]
      have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-τ * d ^ 2) ≤ τ * d ^ 2 by linarith)
        hπ.le
      linarith
    refine ⟨?_, fun τ hτ => ?_⟩
    · refine (integrableOn_wgt.mul_const (π * d ^ 2)).mono' ?_ ?_
      · exact ((((measurable_wgt.mul (measurable_const.div measurable_id)).mul
          (measurable_const.sub (by fun_prop : Continuous fun τ : ℝ =>
            Real.exp (-τ * d ^ 2)).measurable)).mul
          (Real.measurable_exp.comp (measurable_const.div measurable_id)))).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_)
        have hτ0 := hτ.1
        have he : Real.exp (-(π ^ 2 * z) / τ) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ hτ0.le)
          have := mul_nonneg (sq_nonneg π) hz
          linarith
        have h3 := hb τ hτ
        have h4 := wgt_nonneg τ
        rw [mul_assoc (wgt τ), Real.norm_of_nonneg (mul_nonneg (mul_nonneg h4 h3.1)
          (Real.exp_pos _).le)]
        exact (mul_le_of_le_one_right (mul_nonneg h4 h3.1) he).trans
          (mul_le_mul_of_nonneg_left h3.2 h4)
    · rw [mul_assoc]
      exact mul_nonneg (wgt_nonneg τ) (hb τ hτ).1
  unfold Zh
  refine setIntegral_mono_on (key y hy).1 (key 0 le_rfl).1 measurableSet_Ioc (fun τ hτ => ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ((key 0 le_rfl).2 τ hτ)
  have : 0 ≤ π ^ 2 * y / τ := div_nonneg (mul_nonneg (sq_nonneg π) hy) hτ.1.le
  rw [mul_zero, neg_zero, zero_div, neg_div]
  linarith

end SQC
