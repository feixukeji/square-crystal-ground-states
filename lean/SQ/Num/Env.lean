import SQ.Num.Sine
import SQ.Num.Quad
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Soundness of the spectral data of a block

`mkSpec`, `massOf` and `expJet` enclose the spectral masses and the jets of the functions of a
block.
-/

open MeasureTheory Set Complex intervalIntegral
open scoped Real ComplexConjugate

namespace SQC

open SQ SQ.Family

/-! ### Blocks and families -/

structure BlkOk (B : Blk) : Prop where
  P_pos : 0 < B.P
  P_le : B.P ≤ 256
  k_pos : 0 < B.k
  k_lt : 2 * B.k < B.P
  res_lt : ∀ i < B.k, B.res.getD i 0 < 2 * B.P
  sorted : ∀ i j, i ≤ j → j < B.k → B.res.getD i 0 ≤ B.res.getD j 0
  td_pos : 0 < B.td
  sd_pos : 0 < B.sd
  sn_pos : 0 < B.sn
  th_gt : B.td < 8 * B.tn
  th_lt : B.tn < B.td
  sub_pos : 0 < B.sub
  fine : 64 ≤ B.P * B.sub
  gap : B.sn * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td))
    < B.sd * (B.tn * B.td * (B.P * B.P))

lemma blkOk_of_check {B : Blk} (h : checkBlk B = true) : BlkOk B := by
  unfold checkBlk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩ := h
  refine ⟨h1, h1', h2, h3, fun i hi => decide_eq_true_eq.mp (allUpto_spec h4 i hi), ?_, h6, h7, h8, h9,
    h10, h11, h12, h13⟩
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step n hn ih =>
    intro hk
    have h := decide_eq_true_eq.mp (allUpto_spec h5 n (by omega)) hk
    exact (ih (by omega)).trans h.le

/-- the family `F` has the period and the residues of the block `B` -/
structure FamOk (F : Family) (B : Blk) : Prop where
  P_eq : F.P = B.P
  k_eq : F.k = B.k
  r_eq : ∀ i : Fin F.k, F.r i = (B.res.getD i.val 0 : ℝ) / 2

noncomputable def thR (B : Blk) : ℝ := B.tn / B.td
noncomputable def thR' (B : Blk) : ℝ := B.sn / B.sd

variable {F : Family} {B : Blk}

lemma thR_pos (hB : BlkOk B) : 0 < thR B := by
  unfold thR
  have h1 : (0 : ℝ) < B.td := by exact_mod_cast hB.td_pos
  have h2 : (0 : ℝ) < B.tn := by
    have := hB.th_gt
    have := hB.td_pos
    exact_mod_cast (by omega : 0 < B.tn)
  positivity

lemma thR_gt (hB : BlkOk B) : 1 / 8 < thR B := by
  unfold thR
  have h1 : (0 : ℝ) < B.td := by exact_mod_cast hB.td_pos
  have h2 : (B.td : ℝ) < 8 * B.tn := by exact_mod_cast hB.th_gt
  rw [div_lt_div_iff₀ (by norm_num) h1]; linarith

lemma thR_lt (hB : BlkOk B) : thR B < 1 := by
  unfold thR
  rw [div_lt_one (by exact_mod_cast hB.td_pos)]
  exact_mod_cast hB.th_lt

lemma thR'_pos (hB : BlkOk B) : 0 < thR' B := by
  unfold thR'
  have h1 : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
  have h2 : (0 : ℝ) < B.sn := by exact_mod_cast hB.sn_pos
  positivity

lemma band_eq (hF : FamOk F B) : F.band = 2 * B.k / B.P := by
  unfold Family.band; rw [hF.P_eq, hF.k_eq]

lemma band_lt_one (hF : FamOk F B) (hB : BlkOk B) : F.band < 1 := by
  rw [band_eq hF, div_lt_one (by exact_mod_cast hB.P_pos)]
  exact_mod_cast hB.k_lt

lemma gap_eq (hF : FamOk F B) (hB : BlkOk B) :
    gap (thR B) (thR' B) F.band =
      ((B.sd * (B.tn * B.td * (B.P * B.P)) : ℕ) -
        (B.sn * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td)) : ℕ) : ℝ) /
      ((B.sd : ℝ) * (B.tn * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td) : ℕ)) := by
  have h1 : (0 : ℝ) < B.td := by exact_mod_cast hB.td_pos
  have h2 : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
  have h3 : (0 : ℝ) < B.P := by exact_mod_cast hB.P_pos
  have h4 : (0 : ℝ) < B.tn := by
    have := hB.th_gt
    have := hB.td_pos
    exact_mod_cast (by omega : 0 < B.tn)
  unfold gap thR thR'
  rw [band_eq hF]
  push_cast
  have h5 : (0 : ℝ) < (B.tn : ℝ) * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td) := by
    positivity
  have h6 : (2 * (B.k : ℝ) / B.P) ^ 2 + (B.tn / B.td) ^ 2 =
      ((B.tn : ℝ) * B.tn * (B.P * B.P) + 4 * B.k * B.k * (B.td * B.td)) /
        ((B.td : ℝ) ^ 2 * (B.P : ℝ) ^ 2) := by
    field_simp; ring
  rw [h6]
  field_simp

lemma gap_pos' (hF : FamOk F B) (hB : BlkOk B) : 0 < gap (thR B) (thR' B) F.band := by
  have h3 : (0 : ℝ) < B.P := by exact_mod_cast hB.P_pos
  have h4 : (0 : ℝ) < B.tn := by
    have := hB.th_gt
    have := hB.td_pos
    exact_mod_cast (by omega : 0 < B.tn)
  have h2 : (0 : ℝ) < B.sd := by exact_mod_cast hB.sd_pos
  rw [gap_eq hF hB]
  refine div_pos (sub_pos.mpr (by exact_mod_cast hB.gap)) (mul_pos h2 ?_)
  push_cast
  positivity

/-! ### Kernels -/

noncomputable def wk (d : Bool) (θ : ℝ) (t : ℂ) : ℂ := if d then ((θ : ℂ) - t * I)⁻¹ else 1
noncomputable def fk (d : Bool) (θ θ' : ℝ) (t : ℂ) : ℂ :=
  if d then -((t + θ * I)⁻¹) - θ' * I else t

/-- `w(t) (πi f(t))^i/i! e^{πi f(t) s}` for complex `t` -/
noncomputable def phiC (d : Bool) (θ θ' : ℝ) (i : ℕ) (s : ℝ) (t : ℂ) : ℂ :=
  wk d θ t * ((π * I * fk d θ θ' t) ^ i / (i.factorial : ℂ)) *
    Complex.exp (π * I * fk d θ θ' t * s)

noncomputable def phi (d : Bool) (θ θ' : ℝ) (i : ℕ) (s : ℝ) : ℝ → ℂ :=
  fun t => phiC d θ θ' i s (t : ℂ)

lemma phi_wave (θ θ' s : ℝ) : phi false θ θ' 0 s = wave s := by
  funext t; simp [phi, phiC, wk, fk, wave]

lemma phi_dwave (θ θ' s : ℝ) : phi false θ θ' 1 s = dwave s := by
  funext t; simp [phi, phiC, wk, fk, dwave]

lemma phi_kwave (θ θ' s : ℝ) : phi true θ θ' 0 s = kwave θ θ' s := by
  funext t; simp [phi, phiC, wk, fk, kwave, lam, zz]

lemma phi_dkwave (θ θ' s : ℝ) : phi true θ θ' 1 s = dkwave θ θ' s := by
  funext t; simp [phi, phiC, wk, fk, dkwave, lam, zz]; ring

lemma continuous_fk (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) :
    Continuous (fun t : ℝ => fk d θ θ' (t : ℂ)) := by
  cases d
  · simpa [fk] using Complex.continuous_ofReal
  · show Continuous (zz θ θ')
    exact continuous_zz hθ θ'

lemma continuous_wk (d : Bool) {θ : ℝ} (hθ : 0 < θ) :
    Continuous (fun t : ℝ => wk d θ (t : ℂ)) := by
  cases d
  · simpa [wk] using continuous_const
  · show Continuous (lam θ)
    exact continuous_lam hθ

lemma continuous_phi (d : Bool) {θ : ℝ} (hθ : 0 < θ) (θ' : ℝ) (i : ℕ) (s : ℝ) :
    Continuous (phi d θ θ' i s) := by
  unfold phi phiC
  have h1 := continuous_fk d hθ θ'
  have h2 := continuous_wk d hθ
  exact (h2.mul (((continuous_const.mul h1).pow i).div_const _)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul h1).mul continuous_const))

lemma sym_phi (d : Bool) (θ θ' : ℝ) (i : ℕ) (s : ℝ) : Sym (phi d θ θ' i s) := by
  intro t
  have hw : wk d θ ((-t : ℝ) : ℂ) = conj (wk d θ (t : ℂ)) := by
    cases d
    · simp [wk]
    · simp only [wk, if_true, map_inv₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
  have hf : (π : ℂ) * I * fk d θ θ' ((-t : ℝ) : ℂ) = conj ((π : ℂ) * I * fk d θ θ' (t : ℂ)) := by
    cases d
    · simp [fk]
    · simp only [fk, if_true, map_mul, map_sub, map_neg, map_inv₀, map_add, Complex.conj_ofReal,
        Complex.conj_I]
      have e : ((-t : ℝ) : ℂ) + (θ : ℂ) * I = -((t : ℂ) + (θ : ℂ) * -I) := by push_cast; ring
      rw [e, inv_neg]
      ring
  unfold phi phiC
  rw [hw, hf]
  generalize wk d θ (t : ℂ) = w
  generalize (π : ℂ) * I * fk d θ θ' (t : ℂ) = a
  rw [map_mul, map_mul, map_div₀, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    map_natCast]

lemma hasDerivAt_phi (d : Bool) (θ θ' : ℝ) (i : ℕ) (s t : ℝ) :
    HasDerivAt (fun s => phi d θ θ' i s t) ((i + 1) * phi d θ θ' (i + 1) s t) s := by
  unfold phi phiC
  set a := (π : ℂ) * I * fk d θ θ' (t : ℂ) with ha
  have h := (hasDerivAt_cexp_mul a s).const_mul (wk d θ (t : ℂ) * (a ^ i / (i.factorial : ℂ)))
  refine h.congr_deriv ?_
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp

/-! ### Integer bounds -/

lemma exp_pi_le {y : ℝ} {n : ℕ} (h : 5 * y ≤ n) : Real.exp (π * y) ≤ 2 ^ n := by
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, Real.exp_le_exp]
  have hl := Real.log_two_gt_d9
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total y 0 with hy | hy
  · exact (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy).trans
      (mul_nonneg hn (Real.log_nonneg one_le_two))
  · have h3 : π * y ≤ 3.15 * y := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hy
    have h4 : (n : ℝ) * 0.69 ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hn
    nlinarith

lemma exp_neg_le_two_pow {x : ℝ} {n : ℕ} (h : (n : ℝ) * 0.6932 ≤ x) :
    Real.exp (-x) ≤ (2 ^ n)⁻¹ := by
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  have hl := Real.log_two_lt_d9
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.log 2 ≤ 0.6932) (Nat.cast_nonneg n)).trans h

lemma le_div_succ (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 :=
  natDiv_bound a b hb

lemma powFac_bound (Z rn K : ℕ) :
    (π * Z * (rn / 4096)) ^ K / (K.factorial : ℝ) * 2 ^ 128 ≤ (powFac Z rn K : ℝ) := by
  unfold powFac
  have hu : (unit.natAbs : ℝ) = 2 ^ 128 := by
    have : unit.natAbs = 2 ^ 128 := by decide
    rw [this]; push_cast; ring
  induction K with
  | zero => simp [hu]
  | succ K ih =>
    rw [Nat.fold_succ]
    set p := Nat.fold K (fun i _ p => p * (22 * Z * rn) / (7 * 4096 * (i + 1)) + 1) unit.natAbs
      with hp
    have h1 := le_div_succ (p * (22 * Z * rn)) (7 * 4096 * (K + 1)) (by positivity)
    have h2 : (π * Z * (rn / 4096)) ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 ^ 128 ≤
        ((p * (22 * Z * rn) : ℕ) : ℝ) / ((7 * 4096 * (K + 1) : ℕ) : ℝ) := by
      have hx : π * Z * (rn / 4096) ≤ 22 / 7 * Z * (rn / 4096) := by
        have := Real.pi_lt_d4
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num at this ⊢; linarith)
          (Nat.cast_nonneg _)) (by positivity)
      have e : (π * Z * (rn / 4096)) ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 ^ 128 =
          ((π * Z * (rn / 4096)) ^ K / (K.factorial : ℝ) * 2 ^ 128) *
            (π * Z * (rn / 4096) / (K + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
        have h1 : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
        field_simp
      have e2 : ((p * (22 * Z * rn) : ℕ) : ℝ) / ((7 * 4096 * (K + 1) : ℕ) : ℝ) =
          (p : ℝ) * (22 / 7 * Z * (rn / 4096) / (K + 1)) := by
        push_cast; field_simp; ring
      rw [e, e2]
      refine mul_le_mul ih (div_le_div_of_nonneg_right hx (by positivity)) ?_ (Nat.cast_nonneg _)
      have := Real.pi_pos
      positivity
    refine h2.trans (h1.trans (le_of_eq ?_))
    push_cast; ring

/-! ### Spectral data -/

noncomputable def qc0 (B : Blk) (q : Quad) (r : ℕ) : ℝ :=
  if r < B.k * B.sub * nQ then
    (((2 * (r / nQ) + 1 : ℕ) : ℝ) + qx q (r % nQ)) / ((B.P : ℝ) * B.sub)
  else (2 * (r - B.k * B.sub * nQ : ℕ) : ℝ) / B.P

/-- half width of the subintervals -/
noncomputable def hw (B : Blk) : ℝ := 1 / ((B.P : ℝ) * B.sub)

lemma hw_pos (hB : BlkOk B) : 0 < hw B := by
  unfold hw
  have h1 : (0 : ℝ) < B.P := by exact_mod_cast hB.P_pos
  have h2 : (0 : ℝ) < B.sub := by exact_mod_cast hB.sub_pos
  positivity

lemma hw_le (hB : BlkOk B) : hw B ≤ 1 / 64 := by
  unfold hw
  have h : (64 : ℝ) ≤ (B.P : ℝ) * B.sub := by exact_mod_cast hB.fine
  exact one_div_le_one_div_of_le (by norm_num) h

variable (q : Quad)

lemma mem_omegaP (hP : 0 < B.P) (m : ℕ) :
    (omegaP B.P m).Mem (Complex.exp (π * I * (m / B.P : ℝ))) := by
  have h1 := RB.mem_mul mem_piR (RB.mem_ofFrac (m : ℤ) hP)
  have h2 := CB.mem_mulI (CB.mem_ofRB h1)
  have h3 := mem_cbexp h2
  have e : I * ((π * (((m : ℤ) : ℝ) / B.P) : ℝ) : ℂ) = π * I * ((m : ℝ) / B.P : ℝ) := by
    push_cast; ring
  rw [e] at h3
  unfold omegaP
  refine mem_refineRoot h3 ?_ ?_
  · rw [← Complex.exp_nat_mul]
    have hP0 : (B.P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have e2 : ((2 * B.P : ℕ) : ℂ) * (π * I * ((m : ℝ) / B.P : ℝ)) =
        (m : ℕ) * (2 * π * I) := by
      push_cast; field_simp
    rw [e2, Complex.exp_nat_mul_two_pi_mul_I]
  · have e2 : (π : ℂ) * I * ((m : ℝ) / B.P : ℝ) = ((π * ((m : ℝ) / B.P) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e2, Complex.norm_exp_ofReal_mul_I]

/-- the table of `e^{πim/P}` -/
noncomputable def omT (B : Blk) : Array CB := memo (2 * B.P) (omegaP B.P)

lemma mem_omT (hP : 0 < B.P) (m : ℕ) :
    (aget (omT B) (m % (2 * B.P))).Mem (Complex.exp (π * I * (m / B.P : ℝ))) := by
  have hm : m % (2 * B.P) < 2 * B.P := Nat.mod_lt _ (by omega)
  unfold omT
  rw [aget_memo _ hm]
  have h := mem_omegaP (B := B) hP (m % (2 * B.P))
  have e : Complex.exp (π * I * ((m % (2 * B.P) : ℕ) / B.P : ℝ)) =
      Complex.exp (π * I * (m / B.P : ℝ)) := by
    have hP' : (B.P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have h1 : (m : ℂ) = (m % (2 * B.P) : ℕ) + (2 * B.P) * (m / (2 * B.P) : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m (2 * B.P)).symm
    have e2 : (π : ℂ) * I * ((m / B.P : ℝ) : ℂ) =
        π * I * (((m % (2 * B.P) : ℕ) / B.P : ℝ) : ℂ) +
          (m / (2 * B.P) : ℕ) * (2 * π * I) := by
      rw [Complex.ofReal_div, Complex.ofReal_div]
      simp only [Complex.ofReal_natCast]
      conv_lhs => rw [h1]
      field_simp
    rw [e2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rwa [e] at h

/-! ### The spectral data -/

structure SpecOk (F : Family) (B : Blk) (q : Quad) (S : Spec) : Prop where
  blk : S.blk = B
  npt : S.npt = B.k * B.sub * nQ
  ntot : S.ntot = B.k * B.sub * nQ + B.k + 1
  t : ∀ r < S.ntot, (aget S.t r).Mem (qc0 B q r)
  wt : ∀ r < S.npt, (aget S.wt r).Mem (2 * (hw B * qw q (r % nQ)))
  lam : ∀ r < S.ntot, (aget S.lam r).Mem (wk true (thR B) (qc0 B q r))
  z : ∀ r < S.ntot, (aget S.z r).Mem (fk true (thR B) (thR' B) (qc0 B q r))
  pt : ∀ r < S.ntot, ∀ n < 2 ^ 20, (powBits (aget S.pt r) 20 0 n).Mem
    (Complex.exp (π * I * qc0 B q r * (n / 4096 : ℝ)))
  pz : ∀ r < S.ntot, ∀ n < 2 ^ 20, (powBits (aget S.pz r) 20 0 n).Mem
    (Complex.exp (π * I * fk true (thR B) (thR' B) (qc0 B q r) * (n / 4096 : ℝ)))
  hp : ∀ r < S.npt, ∀ n < 2 ^ 10, (powBits (aget S.hp r) 10 0 n).Mem
    (Complex.exp (π * I * qc0 B q r * (n / 2 : ℝ)))
  q_mem : ∀ l ≤ B.k, (aget S.q l).Mem (F.qc l)
  A : ∀ j < B.k, ∀ ri : Fin F.k, (aget S.A (j * B.k + ri)).Mem (F.Am j (F.r ri))
  Bq : ∀ j < B.k, ∀ ri : Fin F.k, (aget S.Bq (j * B.k + ri)).Mem (F.Bm j (F.r ri))
  s0 : ∀ j < B.k, ∑ l ∈ Finset.Ico (j + 1) (B.k + 1), ‖F.qc l‖ ≤ ((aget S.s0 j : ℕ) : ℝ)
  stot : F.qsum ≤ (S.stot : ℝ)
  neg : ∀ s < B.k * B.sub, aget S.neg s = negOf B s

lemma mem_qsum (N : ℕ) (a : ℕ → ℕ) (z : ℕ → ℂ) (h : ∀ i < N, ‖z i‖ * 2 ^ 128 ≤ (a i : ℝ)) :
    ∑ i ∈ Finset.range N, ‖z i‖ ≤ ((sumNat a N >>> (128 : ℕ) + 1 : ℕ) : ℝ) := by
  have h1 : (∑ i ∈ Finset.range N, ‖z i‖) * 2 ^ 128 ≤ (sumNat a N : ℝ) := by
    rw [sumNat_eq, Finset.sum_mul, Nat.cast_sum]
    exact Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
  have h2 := natShift128 (sumNat a N)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ h2
  rw [le_div_iff₀ (by positivity)]; exact h1
where
  natShift128 (N : ℕ) : (N : ℝ) / 2 ^ 128 ≤ ((N >>> 128 : ℕ) : ℝ) + 1 := natShift_bound N

lemma norm_le_nrm {a : CB} {z : ℂ} (h : a.Mem z) : ‖z‖ * 2 ^ 128 ≤ ((a.nrm + a.rad : ℕ) : ℝ) := by
  have h1 := norm_le_norm_add_norm_sub' (z * 2 ^ 128) ((a.re : ℂ) + a.im * I)
  have e : ‖(2 : ℂ) ^ 128‖ = 2 ^ 128 := by simp
  rw [norm_mul, e] at h1
  rw [Nat.cast_add]
  exact h1.trans (add_le_add (CB.norm_mid_le a) h)

lemma specOk (hF : FamOk F B) (hB : BlkOk B)
    (hden : ∀ r < (mkSpec q B).ntot, (den2 B (aget (mkSpec q B).t r)).pos = true) :
    SpecOk F B q (mkSpec q B) := by
  set S := mkSpec q B with hS
  have hk : F.k = B.k := hF.k_eq
  have hntot : S.ntot = B.k * B.sub * nQ + B.k + 1 := rfl
  have hnpt : S.npt = B.k * B.sub * nQ := rfl
  have hP := hB.P_pos
  have hθ := thR_pos hB
  have hden' : (0 : ℕ) < B.P * B.sub * unitQ.natAbs := by
    have h1 : 0 < unitQ.natAbs := by decide
    exact Nat.mul_pos (Nat.mul_pos hP hB.sub_pos) h1
  have hu : (unitQ.natAbs : ℝ) = 2 ^ 240 := by
    have : unitQ.natAbs = 2 ^ 240 := by decide
    rw [this, Nat.cast_pow, Nat.cast_ofNat]
  have htr : ∀ r < S.ntot, aget S.t r =
      if r < S.npt then tPt q B r else RB.ofFrac (2 * (r - S.npt) : ℕ) B.P := by
    intro r hr
    have hr' : r < B.k * B.sub * nQ + B.k + 1 := hr
    show aget (memo (B.k * B.sub * nQ + B.k + 1) _) r = _
    rw [aget_memo _ hr']
    rfl
  have ht : ∀ r < S.ntot, (aget S.t r).Mem (qc0 B q r) := by
    intro r hr
    rw [htr r hr]
    unfold qc0
    rw [hnpt]
    split
    · unfold tPt
      have h := RB.mem_ofFrac (((2 * (r / nQ) + 1 : ℕ) : ℤ) * unitQ + q.X.getD (r % nQ) 0) hden'
      refine cast (congrArg _ ?_) h
      rw [Int.cast_add, Int.cast_mul, unitQ_cast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, hu]
      unfold qx
      have h1 : (B.P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
      have h2 : (B.sub : ℝ) ≠ 0 := by exact_mod_cast hB.sub_pos.ne'
      field_simp
    · have h := RB.mem_ofFrac ((2 * (r - B.k * B.sub * nQ) : ℕ) : ℤ) hP
      refine cast (congrArg _ ?_) h
      rw [Int.cast_natCast]; push_cast; ring
  have hlamr : ∀ r < S.ntot, aget S.lam r = lamOf B (aget S.t r) := by
    intro r hr
    exact aget_memo (fun r => lamOf B (aget S.t r)) hr
  have hzr : ∀ r < S.ntot, aget S.z r = zOf B (aget S.t r) := by
    intro r hr
    exact aget_memo (fun r => zOf B (aget S.t r)) hr
  have hth : (RB.ofFrac B.tn B.td).Mem (thR B) := by
    have h := RB.mem_ofFrac (B.tn : ℤ) hB.td_pos
    simpa [thR] using h
  have hth' : (RB.ofFrac B.sn B.sd).Mem (thR' B) := by
    have h := RB.mem_ofFrac (B.sn : ℤ) hB.sd_pos
    simpa [thR'] using h
  have hw : ∀ r < S.ntot, (RB.inv (den2 B (aget S.t r))).Mem
      ((qc0 B q r) ^ 2 + thR B ^ 2)⁻¹ := by
    intro r hr
    refine RB.mem_inv ?_ (hden r hr)
    rw [sq, sq]
    exact RB.mem_add (RB.mem_mul (ht r hr) (ht r hr)) (RB.mem_mul hth hth)
  have hne : ∀ t : ℝ, t ^ 2 + thR B ^ 2 ≠ 0 := fun t => by positivity
  have hlam : ∀ r < S.ntot, (aget S.lam r).Mem (wk true (thR B) (qc0 B q r)) := by
    intro r hr
    rw [hlamr r hr]
    unfold lamOf
    set t := qc0 B q r
    have h := CB.mem_mk2 (RB.mem_mul hth (hw r hr)) (RB.mem_mul (ht r hr) (hw r hr))
    refine cast (congrArg _ ?_) h
    have h2 : ((t : ℂ) ^ 2 + (thR B : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hne t
    have e : ((thR B : ℂ) - (t : ℂ) * I)⁻¹ =
        ((thR B : ℂ) + (t : ℂ) * I) * ((t : ℂ) ^ 2 + (thR B : ℂ) ^ 2)⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_assoc]
      have : ((thR B : ℂ) - (t : ℂ) * I) * ((thR B : ℂ) + (t : ℂ) * I) =
          (t : ℂ) ^ 2 + (thR B : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, mul_inv_cancel₀ h2]
    show _ = ((thR B : ℂ) - (t : ℂ) * I)⁻¹
    rw [e]
    push_cast
    ring
  have hz : ∀ r < S.ntot, (aget S.z r).Mem (fk true (thR B) (thR' B) (qc0 B q r)) := by
    intro r hr
    rw [hzr r hr]
    unfold zOf
    set t := qc0 B q r
    have h := CB.mem_mk2 (RB.mem_neg (RB.mem_mul (ht r hr) (hw r hr)))
      (RB.mem_sub (RB.mem_mul hth (hw r hr)) hth')
    refine cast (congrArg _ ?_) h
    have h1 : ((t : ℂ) + (thR B : ℂ) * I) ≠ 0 := den_ne hθ t
    have h2 : ((t : ℂ) ^ 2 + (thR B : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hne t
    have e : ((t : ℂ) + (thR B : ℂ) * I)⁻¹ =
        ((t : ℂ) - (thR B : ℂ) * I) * ((t : ℂ) ^ 2 + (thR B : ℂ) ^ 2)⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_assoc]
      have : ((t : ℂ) + (thR B : ℂ) * I) * ((t : ℂ) - (thR B : ℂ) * I) =
          (t : ℂ) ^ 2 + (thR B : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, mul_inv_cancel₀ h2]
    simp only [fk, if_true]
    rw [e]
    push_cast
    ring
  have hph : ∀ (f : CB) (x : ℂ), f.Mem x → ∀ n < 2 ^ 20,
      (powBits (sqTab (phBase f) 20) 20 0 n).Mem (Complex.exp (π * I * x * (n / 4096 : ℝ))) := by
    intro f x hf n hn
    have h1 := CB.mem_divNat (k := 4096) (by norm_num) (CB.mem_mulI (CB.mem_mulRB mem_piR hf))
    have h2 := mem_cbexp h1
    have h3 := mem_powBits (tab := sqTab (phBase f) 20) (len := 20)
      (z := Complex.exp (I * ((π : ℂ) * x) / (4096 : ℕ)))
      (fun j hj => mem_sqTab h2 (le_of_lt hj)) 20 0 n (by norm_num) hn
    refine cast (congrArg _ ?_) h3
    rw [pow_zero, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hqm : ∀ l ≤ B.k, (aget S.q l).Mem (F.qc l) := by
    intro l hl
    exact mem_sineCoeffs F (omT B) B.P B.k B.res hk hF.P_eq hF.r_eq
      (fun m => mem_omT (B := B) hP m) hP l hl
  have hidx : ∀ j < B.k, ∀ ri : Fin F.k, j * B.k + ri.val < B.k * B.k ∧
      (j * B.k + ri.val) / B.k = j ∧ (j * B.k + ri.val) % B.k = ri.val := by
    intro j hj ri
    have h1 : ri.val < B.k := hk ▸ ri.2
    have hk0 := hB.k_pos
    refine ⟨?_, ?_, ?_⟩
    · calc j * B.k + ri.val < (j + 1) * B.k := by rw [add_mul, one_mul]; omega
        _ ≤ B.k * B.k := Nat.mul_le_mul_right _ hj
    · rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt h1, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  have hphase : ∀ (ri : Fin F.k) (l : ℕ),
      (aget (omT B) ((l * B.res.getD ri.val 0) % (2 * B.P))).Mem
        (Complex.exp (π * I * F.tq l * F.r ri)) := by
    intro ri l
    have h := mem_omT (B := B) hP (l * B.res.getD ri.val 0)
    refine cast (congrArg _ ?_) h
    congr 1
    rw [hF.r_eq ri]
    unfold Family.tq
    rw [hF.P_eq]
    push_cast
    ring
  refine
    { blk := rfl
      npt := hnpt
      ntot := hntot
      t := ht
      wt := fun r hr => ?_
      lam := hlam
      z := hz
      pt := fun r hr n hn => ?_
      pz := fun r hr n hn => ?_
      hp := fun r hr n hn => ?_
      q_mem := fun l hl => ?_
      A := fun j hj ri => ?_
      Bq := fun j hj ri => ?_
      s0 := fun j hj => ?_
      stot := ?_
      neg := fun s hs => ?_ }
  · have e : aget S.wt r = wPt q B r := aget_memo (wPt q B) hr
    rw [e]
    unfold wPt
    have h := RB.mem_ofFrac (2 * q.W.getD (r % nQ) 0) hden'
    refine cast (congrArg _ ?_) h
    rw [Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_mul, hu]
    unfold qw SQC.hw
    have h1 : (B.P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    have h2 : (B.sub : ℝ) ≠ 0 := by exact_mod_cast hB.sub_pos.ne'
    field_simp
  · have e : aget S.pt r = sqTab (phBase (CB.ofRB (aget S.t r))) 20 :=
      aget_memo (fun r => sqTab (phBase (CB.ofRB (aget S.t r))) 20) hr
    rw [e]
    exact hph _ _ (CB.mem_ofRB (ht r hr)) n hn
  · have e : aget S.pz r = sqTab (phBase (aget S.z r)) 20 :=
      aget_memo (fun r => sqTab (phBase (aget S.z r)) 20) hr
    rw [e]
    exact hph _ _ (hz r hr) n hn
  · have e : aget S.hp r =
        sqTab (cbexp ((CB.ofRB (piR * aget S.t r)).mulI.divNat 2)) 10 :=
      aget_memo (fun r => sqTab (cbexp ((CB.ofRB (piR * aget S.t r)).mulI.divNat 2)) 10) hr
    rw [e]
    have hr' : r < S.ntot := by rw [hnpt] at hr; rw [hntot]; omega
    have h1 := CB.mem_divNat (k := 2) (by norm_num)
      (CB.mem_mulI (CB.mem_ofRB (RB.mem_mul mem_piR (ht r hr'))))
    have h2 := mem_cbexp h1
    have h3 := mem_powBits (len := 10) (fun j hj => mem_sqTab h2 (le_of_lt hj)) 10 0 n
      (by norm_num) hn
    refine cast (congrArg _ ?_) h3
    rw [pow_zero, one_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  · exact hqm l hl
  · obtain ⟨hjk, hdiv, hmod⟩ := hidx j hj ri
    have hA : aget S.A (j * B.k + ri) = sumCB (fun i => CB.mulRB
        (RB.ofFrac (2 * (j + 1 + i) : ℕ) B.P) (aget S.q (j + 1 + i) *
          aget (omT B) (((j + 1 + i) * B.res.getD ri.val 0) % (2 * B.P)))) (B.k - j) := by
      show aget (memo (B.k * B.k) _) _ = _
      rw [aget_memo _ hjk]
      simp only [hdiv, hmod]
      rfl
    rw [hA]
    unfold Family.Am
    rw [show Finset.Ico (j + 1) (F.k + 1) = Finset.Ico (j + 1) (B.k + 1) by rw [hk],
      Finset.sum_Ico_eq_sum_range, show B.k + 1 - (j + 1) = B.k - j by omega]
    refine mem_sumCB (fun i hi => ?_)
    have h1 : (RB.ofFrac (2 * (j + 1 + i) : ℕ) B.P).Mem (F.tq ((j + 1 + i : ℕ) : ℤ)) := by
      have h := RB.mem_ofFrac ((2 * (j + 1 + i) : ℕ) : ℤ) hP
      refine cast (congrArg _ ?_) h
      unfold Family.tq
      rw [hF.P_eq]; push_cast; ring
    have h2 := CB.mem_mulRB h1 (CB.mem_mul (hqm (j + 1 + i) (by omega)) (hphase ri (j + 1 + i)))
    refine cast (congrArg _ ?_) h2
    ring
  · obtain ⟨hjk, hdiv, hmod⟩ := hidx j hj ri
    have hA : aget S.Bq (j * B.k + ri) = sumCB (fun i => aget S.q (j + 1 + i) *
          aget (omT B) (((j + 1 + i) * B.res.getD ri.val 0) % (2 * B.P))) (B.k - j) := by
      show aget (memo (B.k * B.k) _) _ = _
      rw [aget_memo _ hjk]
      simp only [hdiv, hmod]
      rfl
    rw [hA]
    unfold Family.Bm
    rw [show Finset.Ico (j + 1) (F.k + 1) = Finset.Ico (j + 1) (B.k + 1) by rw [hk],
      Finset.sum_Ico_eq_sum_range, show B.k + 1 - (j + 1) = B.k - j by omega]
    exact mem_sumCB (fun i hi => CB.mem_mul (hqm (j + 1 + i) (by omega)) (hphase ri (j + 1 + i)))
  · set ab := memo (B.k + 1) (fun l => (aget S.q l).nrm + (aget S.q l).rad) with hab
    have e : aget S.s0 j = sumNat (fun i => aget ab (j + 1 + i)) (B.k - j) >>> (128 : ℕ) + 1 :=
      aget_memo (fun j => sumNat (fun i => aget ab (j + 1 + i)) (B.k - j) >>> (128 : ℕ) + 1) hj
    rw [e, Finset.sum_Ico_eq_sum_range, show B.k + 1 - (j + 1) = B.k - j by omega]
    refine mem_qsum (B.k - j) _ (fun i => F.qc (j + 1 + i)) (fun i hi => ?_)
    rw [hab, aget_memo _ (by omega : j + 1 + i < B.k + 1)]
    exact norm_le_nrm (hqm _ (by omega))
  · set ab := memo (B.k + 1) (fun l => (aget S.q l).nrm + (aget S.q l).rad) with hab
    have e : S.stot = sumNat (aget ab) (B.k + 1) >>> (128 : ℕ) + 1 := rfl
    rw [e]
    unfold Family.qsum
    rw [hk]
    refine mem_qsum (B.k + 1) _ (fun l => F.qc l) (fun l hl => ?_)
    rw [hab, aget_memo _ hl]
    exact norm_le_nrm (hqm _ (by omega))
  · exact aget_memo (negOf B) hs

end SQC
