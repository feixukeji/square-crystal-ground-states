import SQ.Num.Signs
import SQ.Check.ProbA
import SQ.Cert.AData
import SQ.A.Certificate

/-!
# The certificate for theorem A from the checks
-/

open MeasureTheory Set Complex
open scoped Real

namespace SQC

open SQ SQ.Family SQCert

/-! ### The families -/

lemma famOk_E (tn td : ℕ) : FamOk famE (aget (blksA tn td) 0) := by
  have h : ∀ j : Fin resE.card, resE.orderEmbOfFin rfl j = ![0, 2, 4] j := by
    have h3 : resE.card = 3 := rfl
    have hu := Finset.orderEmbOfFin_unique (s := resE) (k := 3) h3 (f := ![0, 2, 4])
      (fun i => by fin_cases i <;> decide) (by decide)
    intro j
    rw [hu]
    rfl
  refine ⟨?_, rfl, fun j => ?_⟩
  · show (((8 : ℕ)) : ℝ) = _
    rfl
  · show ((resE.orderEmbOfFin rfl j : ℕ) : ℝ) = _
    rw [h j]
    have e : (aget (blksA tn td) 0).res = #[0, 4, 8] := rfl
    rw [e]
    obtain ⟨v, hv⟩ := j
    have hv3 : v < 3 := hv
    interval_cases v <;> norm_num [Fin.cast] <;> rfl

lemma famOk_Bm (tn td : ℕ) : FamOk famBm (aget (blksA tn td) 1) := by
  refine ⟨?_, rfl, fun j => ?_⟩
  · show (((4 : ℕ)) : ℝ) = _
    rfl
  · show ((({1} : Finset ℕ).orderEmbOfFin rfl j : ℕ) : ℝ) = _
    have h : ({1} : Finset ℕ).orderEmbOfFin rfl j = 1 := by
      have := Finset.orderEmbOfFin_mem ({1} : Finset ℕ) rfl j
      simpa using this
    rw [h]
    have e : (aget (blksA tn td) 1).res = #[2] := rfl
    rw [e]
    obtain ⟨v, hv⟩ := j
    have hv1 : v < 1 := hv
    interval_cases v
    norm_num

lemma famOk_half (tn td : ℕ) : FamOk Family.half (aget (blksA tn td) 2) := by
  refine ⟨?_, rfl, fun j => ?_⟩
  · show (18 : ℝ) = ((18 : ℕ) : ℝ)
    norm_num
  · show ((![1, 5, 9, 13, 17, 25, 29] j : ℕ) : ℝ) / 2 = _
    have e : (aget (blksA tn td) 2).res = #[1, 5, 9, 13, 17, 25, 29] := rfl
    rw [e]
    obtain ⟨v, hv⟩ := j
    have hv7 : v < 7 := hv
    interval_cases v <;> rfl

lemma famOk_A (tn td : ℕ) (a : Fin 3) : FamOk (famA a) (aget (blksA tn td) a) := by
  fin_cases a
  · exact famOk_E tn td
  · exact famOk_Bm tn td
  · exact famOk_half tn td

/-! ### Free data and reference coefficients -/

noncomputable def qval (p : ℤ × ℕ) : ℝ := (p.1 : ℝ) / p.2

lemma mem_ofQ {p : ℤ × ℕ} (h : 0 < p.2) : (ofQ p).Mem (qval p) := RB.mem_ofFrac p.1 h

structure FreeOk (B : Blk) (f : FQ) : Prop where
  C : 0 < f.C.2
  ent : ∀ e ∈ f.ent.toList, e.1 ≤ 0 ∧ -1024 < e.1 ∧
    (e.1.emod (2 * B.P : ℕ)).toNat ∈ B.res.toList ∧ 0 < e.2.1.2 ∧ 0 < e.2.2.2

lemma freeOk_of_check {B : Blk} {f : FQ} (h : checkFree B f = true) : FreeOk B f := by
  unfold checkFree at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_def.mpr he)
  have h2 := (Array.all_eq_true.mp h.2) i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  exact ⟨a1, a2, by simpa [Array.contains_iff_mem] using a3, a4, a5⟩

lemma riOfI_spec {F : Family} {B : Blk} (hF : FamOk F B) (hP : 0 < B.P) {m2 : ℤ}
    (h : (m2.emod (2 * B.P : ℕ)).toNat ∈ B.res.toList) :
    ∃ hk : riOfI B m2 < F.k, ∃ z : ℤ, (m2 : ℝ) / 2 = F.r ⟨riOfI B m2, hk⟩ + z * F.P := by
  set t := (m2.emod (2 * B.P : ℕ)).toNat with ht
  have hPos : (0 : ℤ) < (2 * B.P : ℕ) := by exact_mod_cast (by omega : 0 < 2 * B.P)
  have h0 : 0 ≤ m2.emod (2 * B.P : ℕ) := Int.emod_nonneg _ hPos.ne'
  have h1 : m2.emod (2 * B.P : ℕ) < (2 * B.P : ℕ) := Int.emod_lt_of_pos _ hPos
  have htc : (t : ℤ) = m2.emod (2 * B.P : ℕ) := Int.toNat_of_nonneg h0
  have htm : t % (2 * B.P) = t := Nat.mod_eq_of_lt (by omega)
  obtain ⟨hk, hr⟩ := riOf_spec (b := B) (m2 := t) (htm.symm ▸ h)
  have e : riOfI B m2 = riOf B t := rfl
  have hkF : riOfI B m2 < F.k := by rw [e, hF.k_eq]; exact hk
  refine ⟨hkF, m2 / (2 * B.P : ℕ), ?_⟩
  rw [hF.r_eq ⟨_, hkF⟩, hF.P_eq]
  dsimp only
  rw [e, hr, htm]
  have h2 := Int.mul_ediv_add_emod m2 (2 * B.P : ℕ)
  have h3 : m2 % ((2 * B.P : ℕ) : ℤ) = (t : ℤ) := htc.symm
  rw [h3] at h2
  generalize m2 / ((2 * B.P : ℕ) : ℤ) = Q at h2 ⊢
  have h4 : (2 * B.P : ℝ) * Q + t = m2 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h2
    push_cast at this
    exact this
  linarith

/-- the free data of a block as a `FreeData` -/
noncomputable def freeData {F : Family} {B : Blk} (hF : FamOk F B) (hP : 0 < B.P) {f : FQ}
    (hf : FreeOk B f) : F.FreeData where
  C := qval f.C
  K := f.ent.size
  node i := ((f.ent[i.val]'i.2).1 : ℝ) / 2
  zero i := by
    have h := hf.ent _ (Array.getElem_mem_toList i.2)
    obtain ⟨hk, z, e⟩ := riOfI_spec hF hP h.2.2.1
    exact ⟨⟨_, hk⟩, z, e⟩
  nonpos i := by
    have h := (hf.ent _ (Array.getElem_mem_toList i.2)).1
    have : (((f.ent[i.val]'i.2).1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  c i := qval (f.ent[i.val]'i.2).2.1
  d i := qval (f.ent[i.val]'i.2).2.2

noncomputable def freeSL (f : FQ) : List SEnt :=
  f.ent.toList.map (fun e => (e.1, qval e.2.1, qval e.2.2))

section Ref

variable (blks : Array Blk) (M2 : ℕ) (ref : Array ℤ) (b : ℕ)

noncomputable def refSL : List SEnt :=
  let nd := (nodeList (aget blks b) M2).toArray
  let off := refOff blks M2 b
  List.ofFn (fun i : Fin nd.size => (((nd.getD i.val 0 : ℕ) : ℤ),
    (ref.getD (off + 2 * i.val) 0 : ℝ) / 2 ^ 128,
    (ref.getD (off + 2 * i.val + 1) 0 : ℝ) / 2 ^ 128))

lemma refSL_length : (refSL blks M2 ref b).length = (nodeList (aget blks b) M2).length := by
  unfold refSL
  rw [List.length_ofFn, List.size_toArray]

end Ref

lemma listOk_mkList {F : Family} {blks : Array Blk} {M2 b : ℕ} (hF : FamOk F (aget blks b))
    (hP : 0 < (aget blks b).P) {f : FQ} (hf : FreeOk (aget blks b) f) (ref : Array ℤ)
    (hM : M2 ≤ 250) :
    ListOk F (mkList blks M2 f ref b) (qval f.C) (freeSL f ++ refSL blks M2 ref b) := by
  set B := aget blks b with hB
  refine ⟨mem_ofQ hf.C, ?_⟩
  unfold mkList
  dsimp only
  rw [← hB, Array.toList_append]
  refine List.rel_append ?_ ?_
  · unfold freeSL
    rw [Array.toList_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro e he
    obtain ⟨h0, h1, h2, h3, h4⟩ := hf.ent e he
    refine ⟨rfl, riOfI_spec hF hP h2, mem_ofQ h3, mem_ofQ h4, ?_⟩
    show e.1.natAbs < 1024
    omega
  · unfold refSL
    rw [← hB]
    set nd := (nodeList B M2).toArray with hnd
    set off := refOff blks M2 b with hoff
    have e : (memo nd.size (fun i => (⟨nd.getD i 0, riOf B (nd.getD i 0),
          RB.exact (ref.getD (off + 2 * i) 0), RB.exact (ref.getD (off + 2 * i + 1) 0)⟩
          : Ent))).toList = List.ofFn (fun i : Fin nd.size => (⟨nd.getD i.val 0,
          riOf B (nd.getD i.val 0), RB.exact (ref.getD (off + 2 * i.val) 0),
          RB.exact (ref.getD (off + 2 * i.val + 1) 0)⟩ : Ent)) := by
      unfold memo
      rw [Array.toList_ofFn]
    rw [e, List.forall₂_iff_get]
    refine ⟨by rw [List.length_ofFn, List.length_ofFn], fun i h1 h2 => ?_⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
    have hi : i < nd.size := by rwa [List.length_ofFn] at h1
    have hmem : nd.getD i 0 ∈ nodeList B M2 := by
      have hi' : i < (nodeList B M2).length := by rwa [hnd, List.size_toArray] at hi
      rw [hnd, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi',
        Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨_, hle, hres⟩ := mem_nodeList.mp hmem
    obtain ⟨hk, hr⟩ := riOf_spec hres
    have hkF : riOf B (nd.getD i 0) < F.k := hF.k_eq.symm ▸ hk
    refine ⟨rfl, ⟨hkF, ((nd.getD i 0 / (2 * B.P) : ℕ) : ℤ), ?_⟩, mem_exact _, mem_exact _, ?_⟩
    · rw [hF.r_eq ⟨_, hkF⟩, hF.P_eq]
      dsimp only
      rw [hr, Int.cast_natCast, Int.cast_natCast]
      have h3 := Nat.mod_add_div (nd.getD i 0) (2 * B.P)
      have h4 := congrArg (fun k : ℕ => (k : ℝ)) h3
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h4
      linarith
    · show ((nd.getD i 0 : ℕ) : ℤ).natAbs < 1024
      rw [Int.natAbs_natCast]
      omega

/-! ### Specs over finite supports -/

lemma serSpec_single {F : Family} (p : F.Node × Bool) (v : ℝ) (Φ : ℝ → ℂ) :
    (serSpec (lp.single 1 p v : F.Xsp)).app Φ =
      (v : ℂ) * ((serSpec (F := F) 0).A p).app Φ := by
  classical
  unfold Family.Spec.app
  rw [tsum_eq_single p]
  · show (((lp.single 1 p v : F.Xsp) p : ℝ) : ℂ) * _ = _
    rw [lp.single_apply_self]
    rfl
  · intro p' hp'
    show (((lp.single 1 p v : F.Xsp) p' : ℝ) : ℂ) * _ = _
    rw [lp.single_apply_ne _ _ _ hp', Complex.ofReal_zero, zero_mul]

lemma fixSpec_app {F : Family} (D : F.FreeData) (Φ : ℝ → ℂ) :
    (fixSpec D).app Φ = (D.C : ℂ) * F.A0.app Φ +
      ∑ i : Fin D.K, ((D.c i : ℂ) * (F.A2 (D.node i)).app Φ
        + (D.d i : ℂ) * (F.A1 (D.node i)).app Φ) := by
  unfold Family.Spec.app
  rw [tsum_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Fintype.sum_unique]; rfl
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_bool, add_comm]
    rfl

/-! ### The target -/

noncomputable def ampR (α : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 2 * (1 + α) else if a = 1 then 2 * (1 - α) else 0

noncomputable def tjA (θ α : ℝ) (a : Fin 3) (i : ℕ) (s : ℝ) : ℝ :=
  ampR α a * ((-(π * (1 - θ))) ^ i / i.factorial) * Real.exp (-(π * (1 - θ)) * s)

lemma isJet_tjA (θ α : ℝ) (a : Fin 3) : IsJet (tjA θ α a) := by
  intro i s
  unfold tjA
  set r := π * (1 - θ) with hr
  have h : HasDerivAt (fun s => Real.exp (-r * s)) (Real.exp (-r * s) * (-r)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-r)).exp
  refine (h.const_mul _).congr_deriv ?_
  have h1 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp

lemma mem_expoJet {amp rate : RB} {A r : ℝ} (hA : amp.Mem A) (hr : rate.Mem r) (cn rn K : ℕ) :
    ∀ i < K, (aget (expoJet amp rate cn rn K) i).Mem
      (A * ((-r) ^ i / i.factorial) * Real.exp (-r * (cn / 4096)) * (rn / 4096 : ℝ) ^ i) := by
  have hρ : (RB.ofFrac rn 4096).Mem ((rn : ℝ) / 4096) := by
    have h := RB.mem_ofFrac (rn : ℤ) (q := 4096) (by norm_num)
    simpa using h
  have hc : (RB.ofFrac cn 4096).Mem ((cn : ℝ) / 4096) := by
    have h := RB.mem_ofFrac (cn : ℤ) (q := 4096) (by norm_num)
    simpa using h
  set ρ : ℝ := rn / 4096 with hρd
  set c : ℝ := cn / 4096 with hcd
  set V : ℕ → ℝ := fun i => A * ((-r) ^ i / i.factorial) * Real.exp (-r * c) * ρ ^ i with hV
  set g : RB := -(rate * RB.ofFrac rn 4096) with hg
  have hgm : g.Mem (-(r * ρ)) := RB.mem_neg (RB.mem_mul hr hρ)
  set v0 : RB := amp * rbexp (-(rate * RB.ofFrac cn 4096)) with hv0
  have hv0m : v0.Mem (V 0) := by
    have h := RB.mem_mul hA (mem_rbexp (RB.mem_neg (RB.mem_mul hr hc)))
    refine cast (congrArg _ ?_) h
    rw [hV]; dsimp only
    rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_one, neg_mul]
  set step : ℕ → Array RB × RB → Array RB × RB :=
    fun k p => (p.1.set! k p.2, (p.2 * g).divNat (k + 1)) with hstep
  have key : ∀ k, (iterFn (memo K (fun _ => RB.zero), v0) step k).1.size = K ∧
      (iterFn (memo K (fun _ => RB.zero), v0) step k).2.Mem (V k) ∧
      ∀ i < K, i < k → (aget (iterFn (memo K (fun _ => RB.zero), v0) step k).1 i).Mem (V i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, hv0m, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
      show (memo K (fun _ => RB.zero)).size = K
      unfold memo; rw [Array.size_ofFn]
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set p := iterFn (memo K (fun _ => RB.zero), v0) step k with hp
      have e : iterFn (memo K (fun _ => RB.zero), v0) step (k + 1) = step k p := rfl
      rw [e, hstep]
      dsimp only
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, h1], ?_,
        fun i hiK hik => ?_⟩
      · have h := RB.mem_divNat (k := k + 1) (Nat.succ_pos k) (RB.mem_mul h2 hgm)
        refine cast (congrArg _ ?_) h
        rw [hV]; dsimp only
        have f1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have f2 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp
      · unfold aget
        rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds]
        split
        · rename_i h
          rw [if_pos (by rw [h1]; omega), Option.getD_some, ← h]
          exact h2
        · rename_i h
          have := h3 i hiK (by omega)
          unfold aget at this
          rwa [Array.getD_eq_getD_getElem?] at this
  intro i hi
  have h := (key K).2.2 i hi hi
  exact h

lemma tgtOk_A (D : DataA) (pr : Prob) (hJ : pr.lists.size = 1) (htd : 0 < D.td)
    (htn : D.tn < D.td) (had : 0 < D.ad) (u : ℝ) :
    TgtOk pr 3 (tgtA D) (tjA ((D.tn : ℝ) / D.td) ((D.an : ℝ) / D.ad)) u (fun _ => 0) := by
  set θ : ℝ := (D.tn : ℝ) / D.td with hθ
  set α : ℝ := (D.an : ℝ) / D.ad with hα
  have hrate : (rateA D.tn D.td).Mem (π * (1 - θ)) := by
    have h := RB.mem_mul mem_piR (RB.mem_ofFrac ((D.td : ℤ) - D.tn) htd)
    refine cast (congrArg _ ?_) h
    have : (D.td : ℝ) ≠ 0 := by exact_mod_cast htd.ne'
    rw [hθ]; push_cast; field_simp
  have hamp : ∀ a : ℕ, (ampA D.an D.ad a).Mem (ampR α a) := by
    intro a
    unfold ampA ampR
    have hadr : (D.ad : ℝ) ≠ 0 := by exact_mod_cast had.ne'
    split
    · have h := RB.mem_ofFrac (2 * ((D.ad : ℤ) + D.an)) had
      refine cast (congrArg _ ?_) h
      rw [hα]; push_cast; field_simp
    · split
      · have h := RB.mem_ofFrac (2 * ((D.ad : ℤ) - D.an)) had
        refine cast (congrArg _ ?_) h
        rw [hα]; push_cast; field_simp
      · exact RB.mem_zero
  have hjet : ∀ (a : Fin 3) (cn rn K : ℕ), ∀ i < K,
      (aget (expoJet (ampA D.an D.ad a) (rateA D.tn D.td) cn rn K) i).Mem
        (tjA θ α a i (cn / 4096) * (rn / 4096 : ℝ) ^ i) := fun a cn rn K i hi =>
    mem_expoJet (hamp a) hrate cn rn K i hi
  refine ⟨fun _ => Nat.zero_le _, isJet_tjA θ α, fun a cn rn K _ _ _ _ => ?_,
    fun a cn rn K _ hrc _ _ y hy => ?_⟩
  · refine ⟨fun _ i => tjA θ α a i (cn / 4096) * (rn / 4096 : ℝ) ^ i, fun j _ i hi => ?_,
      fun i _ => ?_⟩
    · exact hjet a cn rn K i hi
    · rw [hJ, Finset.sum_range_one, pow_zero, one_mul, sub_self, abs_zero, zero_mul]
      exact Nat.cast_nonneg _
  · have h := abs_le_absHi_nat (hjet a (cn - rn) rn (K + 1) K (Nat.lt_succ_self K))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    have hρ0 : (0 : ℝ) ≤ (rn / 4096) ^ K := by positivity
    rw [abs_mul (tjA θ α a K _), abs_of_nonneg hρ0]
    refine mul_le_mul_of_nonneg_right ?_ hρ0
    have hy1 : (((cn - rn : ℕ)) : ℝ) / 4096 ≤ y := by
      rw [Nat.cast_sub hrc, sub_div]; exact hy.1
    have hr : 0 ≤ π * (1 - θ) := by
      refine mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ?_)
      rw [hθ, div_le_one (by exact_mod_cast htd)]
      exact_mod_cast htn.le
    unfold tjA
    rw [abs_mul, abs_mul, abs_mul (ampR α a * _), abs_mul (ampR α a),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left hy1 hr
    linarith

/-! ### The second derivative and the tail of the target -/

lemma ampA_mem (D : DataA) (had : 0 < D.ad) (a : ℕ) :
    (ampA D.an D.ad a).Mem (ampR ((D.an : ℝ) / D.ad) a) := by
  unfold ampA ampR
  have hadr : (D.ad : ℝ) ≠ 0 := by exact_mod_cast had.ne'
  split
  · have h := RB.mem_ofFrac (2 * ((D.ad : ℤ) + D.an)) had
    refine cast (congrArg _ ?_) h
    push_cast; field_simp
  · split
    · have h := RB.mem_ofFrac (2 * ((D.ad : ℤ) - D.an)) had
      refine cast (congrArg _ ?_) h
      push_cast; field_simp
    · exact RB.mem_zero

lemma rateA_mem (D : DataA) (htd : 0 < D.td) :
    (rateA D.tn D.td).Mem (π * (1 - (D.tn : ℝ) / D.td)) := by
  have h := RB.mem_mul mem_piR (RB.mem_ofFrac ((D.td : ℤ) - D.tn) htd)
  refine cast (congrArg _ ?_) h
  have : (D.td : ℝ) ≠ 0 := by exact_mod_cast htd.ne'
  push_cast; field_simp

lemma sup2_A (D : DataA) (htd : 0 < D.td) (htn : D.tn < D.td) (had : 0 < D.ad) (a : Fin 3)
    (yn : ℕ) (y : ℝ) (hy : (yn : ℝ) / 4096 ≤ y) :
    |2 * tjA ((D.tn : ℝ) / D.td) ((D.an : ℝ) / D.ad) a 2 y| * 2 ^ 128 ≤
      ((tgtA D).sup2 a yn : ℝ) := by
  set θ : ℝ := (D.tn : ℝ) / D.td with hθ
  set α : ℝ := (D.an : ℝ) / D.ad with hα
  have h2 := abs_le_absHi_nat (mem_expoJet (ampA_mem D had a) (rateA_mem D htd) yn 4096 3 2
    (by norm_num))
  have h1 : ((4096 : ℕ) : ℝ) / 4096 = 1 := by norm_num
  rw [h1, one_pow, mul_one, ← hθ, ← hα] at h2
  have e : (tgtA D).sup2 a yn = 2 * (aget (expoJet (ampA D.an D.ad a) (rateA D.tn D.td)
      yn 4096 3) 2).absHi := rfl
  rw [e, Nat.cast_mul, Nat.cast_ofNat, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2)
    zero_le_two
  have hr : 0 ≤ π * (1 - θ) := by
    refine mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ?_)
    rw [hθ, div_le_one (by exact_mod_cast htd)]
    exact_mod_cast htn.le
  have e2 : ∀ z : ℝ, tjA θ α a 2 z = ampR α a * ((-(π * (1 - θ))) ^ 2 / (Nat.factorial 2 : ℕ)) *
      Real.exp (-(π * (1 - θ)) * z) := fun z => rfl
  rw [e2, abs_mul, abs_mul (ampR α a * _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left hy hr
  linarith

lemma tail_A (D : DataA) (pr : Prob) (hM : pr.M2 = D.M2) (htd : 0 < D.td) (htn : D.tn < D.td)
    (had : 0 < D.ad) :
    TailOk (m := 3) pr (tgtA D) (tjA ((D.tn : ℝ) / D.td) ((D.an : ℝ) / D.ad)) := by
  set θ : ℝ := (D.tn : ℝ) / D.td with hθ
  set α : ℝ := (D.an : ℝ) / D.ad with hα
  intro a l hnd hl
  rw [hM] at hl ⊢
  set r := π * (1 - θ) with hr
  have htdR : (0 : ℝ) < D.td := by exact_mod_cast htd
  have htnR : (D.tn : ℝ) < D.td := by exact_mod_cast htn
  have h1θ : 0 < 1 - θ := by
    rw [hθ, sub_pos, div_lt_one htdR]; exact htnR
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hr0 : 0 < r := mul_pos Real.pi_pos h1θ
  have hr4 : r ≤ 4 := by
    have h1 : 1 - θ ≤ 1 := by linarith
    have := mul_le_mul Real.pi_lt_four.le h1 h1θ.le (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hamp := ampA_mem D had a
  rw [← hα] at hamp
  set A := |ampR α a| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set s := Real.exp (-(r / 2)) with hs
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; linarith
  have hterm : ∀ t : ℕ, |tjA θ α a 0 ((t : ℝ) / 2)| + |tjA θ α a 1 ((t : ℝ) / 2)| ≤
      A * 5 * s ^ t := by
    intro t
    have e : Real.exp (-r * ((t : ℝ) / 2)) = s ^ t := by
      rw [hs, ← Real.exp_nat_mul]; congr 1; ring
    have e0 : tjA θ α a 0 ((t : ℝ) / 2) = ampR α a * s ^ t := by
      unfold tjA
      rw [← hr, e]; simp
    have e1 : tjA θ α a 1 ((t : ℝ) / 2) = ampR α a * (-r) * s ^ t := by
      unfold tjA
      rw [← hr, e]; simp
    rw [e0, e1, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hr0,
      abs_of_nonneg (pow_nonneg hs0 t), ← hA]
    have h1 : 0 ≤ A * s ^ t := mul_nonneg hA0 (pow_nonneg hs0 t)
    nlinarith [mul_le_mul_of_nonneg_left hr4 h1]
  have hsum : (l.map (fun t : ℕ => |tjA θ α a 0 ((t : ℝ) / 2)| +
      |tjA θ α a 1 ((t : ℝ) / 2)|)).sum ≤ A * 5 * (s ^ (2 * D.M2) * (1 - s)⁻¹) := by
    rw [← List.sum_toFinset _ hnd]
    refine (Finset.sum_le_sum (fun t _ => hterm t)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_exp_half hs0 hs1 (2 * D.M2) l.toFinset
      (fun t ht => (hl t (List.mem_toFinset.mp ht)).le)
  set dec := (9 * (D.td - D.tn) * D.M2) / (2 * D.td) with hdec
  set T := 4 * (2 * D.td / (9 * (D.td - D.tn)) + 1) + 4 with hT
  have hgeom : (1 - s)⁻¹ ≤ (T : ℝ) := by
    have h2 := Real.add_one_le_exp (r / 2)
    have h3 : s ≤ (1 + r / 2)⁻¹ := by
      rw [hs, Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith)
    have h4 : r / 2 / (1 + r / 2) ≤ 1 - s := by
      have e : r / 2 / (1 + r / 2) = 1 - (1 + r / 2)⁻¹ := by
        have : (1 : ℝ) + r / 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [e]; linarith
    have h5 : (1 - s)⁻¹ ≤ 1 + 2 / r := by
      have h6 : 0 < r / 2 / (1 + r / 2) := div_pos (by linarith) (by linarith)
      refine (inv_anti₀ h6 h4).trans (le_of_eq ?_)
      rw [inv_div]; field_simp; ring
    have h7 : 2 / r ≤ 2 / (3 * (1 - θ)) := by
      refine div_le_div_of_nonneg_left zero_le_two (by linarith) ?_
      exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le h1θ.le
    have h8 : ((2 * D.td : ℕ) : ℝ) / ((9 * (D.td - D.tn) : ℕ) : ℝ) ≤
        (((2 * D.td) / (9 * (D.td - D.tn)) : ℕ) : ℝ) + 1 := le_div_succ _ _ (by omega)
    have e9 : ((2 * D.td : ℕ) : ℝ) / ((9 * (D.td - D.tn) : ℕ) : ℝ) = 2 / (9 * (1 - θ)) := by
      have : (D.td : ℝ) - D.tn ≠ 0 := by linarith
      rw [hθ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub htn.le]
      push_cast
      field_simp
    rw [e9] at h8
    have h9 : 2 / (3 * (1 - θ)) = 3 * (2 / (9 * (1 - θ))) := by field_simp; ring
    have h10 : 0 ≤ 2 / (9 * (1 - θ)) := div_nonneg zero_le_two (by linarith)
    rw [hT, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [h9] at h7
    linarith
  have hexp : s ^ (2 * D.M2) ≤ (2 ^ dec)⁻¹ := by
    have e : s ^ (2 * D.M2) = Real.exp (-(r * D.M2)) := by
      rw [hs, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    refine exp_neg_le_two_pow ?_
    have h1 : dec * (2 * D.td) ≤ 9 * (D.td - D.tn) * D.M2 := Nat.div_mul_le_self _ _
    have h2 : (dec : ℝ) * (2 * D.td) ≤ 9 * ((D.td : ℝ) - D.tn) * D.M2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub htn.le] at this
      exact this
    have h3 : (dec : ℝ) ≤ 9 / 2 * (1 - θ) * D.M2 := by
      have e3 : 9 / 2 * (1 - θ) * D.M2 = 9 * ((D.td : ℝ) - D.tn) * D.M2 / (2 * D.td) := by
        rw [hθ]; field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      exact h2
    have h4 : 3.14 * ((1 - θ) * D.M2) ≤ π * ((1 - θ) * D.M2) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (mul_nonneg h1θ.le (Nat.cast_nonneg _))
    have h5 : 0 ≤ (1 - θ) * D.M2 := mul_nonneg h1θ.le (Nat.cast_nonneg _)
    rw [hr]
    nlinarith
  set N := (ampA D.an D.ad a).absHi * 5 * T with hN
  have e : (tgtA D).tail a D.M2 = (N >>> dec) + 1 := rfl
  rw [e]
  have hAhi : A * 2 ^ 128 ≤ ((ampA D.an D.ad a).absHi : ℝ) := abs_le_absHi_nat hamp
  have htot : (l.map (fun t : ℕ => |tjA θ α a 0 ((t : ℝ) / 2)| +
      |tjA θ α a 1 ((t : ℝ) / 2)|)).sum * 2 ^ 128 ≤ (N : ℝ) / 2 ^ dec := by
    refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
    have h1 : s ^ (2 * D.M2) * (1 - s)⁻¹ ≤ (2 ^ dec)⁻¹ * T :=
      mul_le_mul hexp hgeom (inv_nonneg.mpr (by linarith)) (by positivity)
    have h2 : (A * 2 ^ 128) * 5 * (s ^ (2 * D.M2) * (1 - s)⁻¹) ≤
        ((ampA D.an D.ad a).absHi : ℝ) * 5 * ((2 ^ dec)⁻¹ * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hAhi (by norm_num)) h1
        (mul_nonneg (pow_nonneg hs0 _) (inv_nonneg.mpr (by linarith)))
        (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    rw [hN, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  refine htot.trans ?_
  have h := natDiv_bound N (2 ^ dec) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [Nat.shiftRight_eq_div_pow, Nat.cast_add, Nat.cast_one]
  exact h

/-! ### The certificate -/

/-- cut-offs of the barrier and tail checks of one block -/
structure TailP where
  Sstar : ℕ
  nlow : ℕ
  kn : ℕ
  kd : ℕ
  rn : ℕ
  rd : ℕ

theorem certA_of_checks (D : DataA) (ref : String) (inv : String) (lamB : ℕ)
    (t : Fin 3 → TailP) (had : 0 < D.ad)
    (hfree : checkFrees D = true)
    (hsetup : checkSetup quad (D.prob ref) = true)
    (hblock : checkBlock quad (D.prob ref) lamB inv = true)
    (hres : checkRes quad (D.prob ref) (tgtA D) lamB = true)
    (hcells : ∀ a : Fin 3, checkCells quad (D.prob ref) (tgtA D) a 0 ((t a).Sstar * 2048) = true)
    (hbar : ∀ a : Fin 3, checkBarrier quad (aget (blksA D.tn D.td) a) (t a).kn (t a).kd = true)
    (htail : ∀ a : Fin 3, checkTail quad (D.prob ref) (tgtA D) a (t a).Sstar (t a).nlow (t a).kn
      (t a).kd (t a).rn (t a).rd = true) :
    Nonempty (CertificateA ((D.an : ℝ) / D.ad)) := by
  classical
  unfold checkFrees at hfree
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfree
  obtain ⟨⟨⟨hf, htd⟩, htn⟩, htn0⟩ := hfree
  unfold checkSetup at hsetup
  rw [Bool.and_eq_true] at hsetup
  obtain ⟨hq, hspec⟩ := hsetup
  have hQ := quadOk_of_check quad hq
  set pr := D.prob ref with hpr
  set rz := parseInts ref with hrz
  have hblks : pr.blks = blksA D.tn D.td := rfl
  have hspeca : ∀ a : Fin 3, checkSpec quad (aget (blksA D.tn D.td) a) = true := by
    intro a
    have ha : (a : ℕ) < pr.blks.size := a.2
    have h := (Array.all_eq_true.mp hspec) a ha
    have e : aget (blksA D.tn D.td) a = pr.blks[(a : ℕ)] := by
      unfold aget
      rw [← hblks, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha, Option.getD_some]
    rw [e]; exact h
  have hblk : ∀ a : Fin 3, BlkOk (aget pr.blks a) ∧
      ∀ r < (mkSpec quad (aget pr.blks a)).ntot,
        (den2 (aget pr.blks a) (aget (mkSpec quad (aget pr.blks a)).t r)).pos = true := by
    intro a
    have h := hspeca a
    unfold checkSpec at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    exact ⟨blkOk_of_check h.1, fun r hr => allUpto_spec h.2 r hr⟩
  have hfam : ∀ a : Fin 3, FamOk (famA a) (aget pr.blks a) := fun a => famOk_A D.tn D.td a
  have hfr : ∀ a : Fin 3, FreeOk (aget pr.blks a) (aget D.free a) := fun a =>
    freeOk_of_check (allUpto_spec hf a a.2)
  set θ : ℝ := (D.tn : ℝ) / D.td with hθ
  set α : ℝ := (D.an : ℝ) / D.ad with hα
  have htdR : (0 : ℝ) < D.td := by exact_mod_cast htd
  have hθ0 : 0 < θ := by
    have : (0 : ℝ) < D.tn := by exact_mod_cast htn0
    rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one htdR]; exact_mod_cast htn
  have hgap : 0 < gap θ θ (7 / 9) := by
    have h := gap_pos' (hfam 2) (hblk 2).1
    have e1 : thR (aget pr.blks (2 : Fin 3)) = θ := rfl
    have e2 : thR' (aget pr.blks (2 : Fin 3)) = θ := rfl
    have e3 : (famA 2).band = 7 / 9 := half_band
    rw [e1, e2, e3] at h
    exact h
  set par : ParamsA :=
    { θ := θ
      θ_pos := hθ0
      θ_lt := hθ1
      gap_h := hgap
      free := fun a => freeData (hfam a) (hblk a).1.P_pos (hfr a) } with hpar
  set S : Blocks 3 := par.blocks with hS
  have hlists : ∀ (a : Fin 3), aget (aget pr.lists 0) a =
      mkList (blksA D.tn D.td) D.M2 (aget D.free a) rz a := by
    intro a
    have e : aget pr.lists 0 = memo 3 (fun b => mkList (blksA D.tn D.td) D.M2 (aget D.free b) rz b)
      := rfl
    rw [e, aget_memo _ a.2]
  have hJ : pr.lists.size = 1 := rfl
  have hM2 : pr.M2 = D.M2 := rfl
  have hMle : D.M2 ≤ 250 := by
    have h := hres
    unfold checkRes at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  -- the reference solution
  have hnd : ∀ (a : Fin 3) (i : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size),
      (nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 ∈ nodeList (aget pr.blks a) pr.M2 := by
    intro a i
    have hi : i.val < (nodeList (aget pr.blks a) pr.M2).length := by
      simpa using i.2
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact List.getElem_mem _
  set node : ∀ (a : Fin 3), Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → (S.fam a).Node :=
    fun a i => (exists_node (hfam a) (hnd a i)).choose with hnode
  have hnodev : ∀ a i, Family.nval (node a i) =
      (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) / 2 := fun a i =>
    (exists_node (hfam a) (hnd a i)).choose_spec.1
  have hnodeinj : ∀ a, Function.Injective (node a) := by
    intro a i j h
    have h1 := hnodev a i
    have h2 := hnodev a j
    rw [h] at h1
    rw [h1] at h2
    have h3 : (nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 =
        (nodeList (aget pr.blks a) pr.M2).toArray.getD j.val 0 := by
      have : (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) =
          (((nodeList (aget pr.blks a) pr.M2).toArray.getD j.val 0 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hi : i.val < (nodeList (aget pr.blks a) pr.M2).length := by
      simpa using i.2
    have hj : j.val < (nodeList (aget pr.blks a) pr.M2).length := by
      simpa using j.2
    have eg : ∀ k : ℕ, ∀ hk : k < (nodeList (aget pr.blks a) pr.M2).length,
        (nodeList (aget pr.blks a) pr.M2).toArray.getD k 0 =
          (nodeList (aget pr.blks a) pr.M2)[k] := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hk,
        Option.getD_some]
    rw [eg _ hi, eg _ hj] at h3
    exact Fin.ext ((nodup_nodeList _ _).getElem_inj_iff.mp h3)
  set cval : ∀ (a : Fin 3), Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → Bool → ℝ :=
    fun a i β => (rz.getD (refOff (blksA D.tn D.td) D.M2 a + 2 * i.val +
      (if β then 1 else 0)) 0 : ℝ) / 2 ^ 128 with hcval
  set xr : S.Unknown := fun a => ∑ i, (lp.single 1 (node a i, false) (cval a i false) +
    lp.single 1 (node a i, true) (cval a i true)) with hxr
  set C : ℕ → Fin 3 → ℝ := fun _ a => qval (aget D.free a).C with hC
  set sl : ℕ → Fin 3 → List SEnt := fun _ a =>
    freeSL (aget D.free a) ++ refSL (blksA D.tn D.td) D.M2 rz a with hsl
  have hlist : ∀ a : Fin 3, ListOk (S.fam a) (aget (aget pr.lists 0) a) (C 0 a) (sl 0 a) := by
    intro a
    rw [hlists a]
    exact listOk_mkList (hfam a) (hblk a).1.P_pos (hfr a) rz hMle
  have hfree_sum : ∀ (a : Fin 3) (Φ : ℝ → ℂ), (fixSpec (S.free a)).app Φ =
      (C 0 a : ℂ) * (S.fam a).A0.app Φ + ((freeSL (aget D.free a)).map (fun s =>
        (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
          + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum := by
    intro a Φ
    rw [fixSpec_app]
    congr 1
    unfold freeSL
    rw [List.map_map, ← Array.toList_map]
    have e : ∀ (arr : Array (ℤ × (ℤ × ℕ) × (ℤ × ℕ))) (g : ℤ × (ℤ × ℕ) × (ℤ × ℕ) → ℂ),
        (arr.toList.map g).sum = ∑ i : Fin arr.size, g (arr[i.val]'i.2) := by
      intro arr g
      have h : arr.toList = List.ofFn (fun i : Fin arr.size => arr[i.val]'i.2) := by
        refine List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      conv_lhs => rw [h]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    rw [Array.toList_map, e]
    rfl
  have href : ∀ (a : Fin 3) (Φ : ℝ → ℂ), Continuous Φ → val (S.free a) (xr a) Φ =
      ∑ j ∈ Finset.range pr.lists.size, (0 : ℝ) ^ j *
        (sval (S.fam a) (C j a) (sl j a) Φ).re := by
    intro a Φ hΦ
    rw [hJ, Finset.sum_range_one, pow_zero, one_mul]
    unfold val
    rw [← Complex.add_re]
    congr 1
    have hser : (serSpec (xr a)).app Φ = ((refSL (blksA D.tn D.td) D.M2 rz a).map (fun s =>
        (s.2.1 : ℂ) * ((S.fam a).A2 ((s.1 : ℝ) / 2)).app Φ
          + (s.2.2 : ℂ) * ((S.fam a).A1 ((s.1 : ℝ) / 2)).app Φ)).sum := by
      have h1 : ∀ (s : Finset (Fin (nodeList (aget pr.blks a) pr.M2).toArray.size))
          (f : Fin (nodeList (aget pr.blks a) pr.M2).toArray.size → (S.fam a).Xsp),
          (serSpec (∑ i ∈ s, f i)).app Φ = ∑ i ∈ s, (serSpec (f i)).app Φ := by
        intro s f
        induction s using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          unfold Family.Spec.app
          have h0 : ∀ p, (((serSpec (0 : (S.fam a).Xsp)).c p : ℝ) : ℂ) = 0 := by
            intro p
            show (((0 : (S.fam a).Xsp) p : ℝ) : ℂ) = 0
            rw [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero]
          rw [tsum_congr (fun p => by rw [h0, zero_mul]), tsum_zero]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, serSpec_add _ _ hΦ, ih]
      rw [hxr]
      dsimp only
      rw [h1]
      unfold refSL
      rw [List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [serSpec_add _ _ hΦ, serSpec_single, serSpec_single]
      dsimp only [Function.comp_def]
      have e2 : ((serSpec (F := S.fam a) 0).A (node a i, false)) =
          (S.fam a).A2 (Family.nval (node a i)) := rfl
      have e1 : ((serSpec (F := S.fam a) 0).A (node a i, true)) =
          (S.fam a).A1 (Family.nval (node a i)) := rfl
      rw [e1, e2, hnodev a i, hcval]
      dsimp only
      simp only [Bool.false_eq_true, if_false, if_true, add_zero, Int.cast_natCast]
      rfl
    rw [hfree_sum, hser]
    unfold sval
    rw [hsl]
    dsimp only
    rw [List.map_append, List.sum_append, add_assoc]
  set P : Setup pr quad S :=
    { size := rfl
      quad := hQ
      blk := fun a => (hblk a).1
      fam := hfam
      th := fun a => by fin_cases a <;> rfl
      th' := fun a => by fin_cases a <;> rfl
      den := fun a => (hblk a).2
      terms := fun a => by
        fin_cases a
        · refine ⟨[⟨true, 2, 2⟩, ⟨true, 0, -1⟩, ⟨true, 1, -1⟩], rfl, by simp, by decide,
            fun G => ?_⟩
          have c0 : S.coup (0 : Fin 3) 0 = -(1 / 2) := rfl
          have c1 : S.coup (0 : Fin 3) 1 = -(1 / 2) := rfl
          have c2 : S.coup (0 : Fin 3) 2 = 1 := rfl
          show _ = ∑ b, S.coup (0 : Fin 3) b * G b
          rw [Fin.sum_univ_three, c0, c1, c2]
          simp [ext0]; ring
        · refine ⟨[⟨true, 2, -2⟩, ⟨true, 0, -1⟩, ⟨true, 1, -1⟩], rfl, by simp, by decide,
            fun G => ?_⟩
          have c0 : S.coup (1 : Fin 3) 0 = -(1 / 2) := rfl
          have c1 : S.coup (1 : Fin 3) 1 = -(1 / 2) := rfl
          have c2 : S.coup (1 : Fin 3) 2 = -1 := rfl
          show _ = ∑ b, S.coup (1 : Fin 3) b * G b
          rw [Fin.sum_univ_three, c0, c1, c2]
          simp [ext0]; ring
        · refine ⟨[⟨true, 0, 1⟩, ⟨true, 1, -1⟩], rfl, by simp, by decide, fun G => ?_⟩
          have c0 : S.coup (2 : Fin 3) 0 = 1 / 2 := rfl
          have c1 : S.coup (2 : Fin 3) 1 = -(1 / 2) := rfl
          have c2 : S.coup (2 : Fin 3) 2 = 0 := rfl
          show _ = ∑ b, S.coup (2 : Fin 3) b * G b
          rw [Fin.sum_univ_three, c0, c1, c2]
          simp [ext0]; ring
      sgn := fun a => by
        fin_cases a
        exacts [Or.inr rfl, Or.inr rfl, Or.inl rfl]
      J_pos := by rw [hJ]; norm_num
      C := C
      sl := sl
      list := fun j hj a => by
        have : j = 0 := by omega
        subst this
        exact hlist a
      xr := xr
      u := 0
      u_le := by simp
      ref := href } with hPdef
  have hR : RefOk P := by
    have hnref : ∀ a : Fin 3, nref pr a = (nodeList (aget pr.blks a) pr.M2).toArray.size := by
      intro a; rw [List.size_toArray]; rfl
    have hsllen : ∀ a : Fin 3, (sl 0 a).length = (freeSL (aget D.free a)).length +
        (nodeList (aget pr.blks a) pr.M2).length := by
      intro a
      rw [hsl]
      dsimp only
      rw [List.length_append, refSL_length]
      rfl
    have hxrap : ∀ (a : Fin 3) (p : (S.fam a).Node × Bool), (xr a : (S.fam a).Node × Bool → ℝ) p =
        ∑ i, ((if p = (node a i, false) then cval a i false else 0) +
          (if p = (node a i, true) then cval a i true else 0)) := by
      intro a p
      rw [hxr]
      dsimp only
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, lp.coeFn_single, Pi.single_apply,
        Pi.single_apply]
    refine ⟨fun j hj a => ?_, fun a i hi n hn β => ?_, fun a p hp => ?_⟩
    · have h0 : j = 0 := by
        have : j < 1 := hj
        omega
      subst h0
      show nref pr a ≤ (sl 0 a).length
      rw [hsllen, hnref, List.size_toArray]
      exact Nat.le_add_left _ _
    · have hi' : i < (nodeList (aget pr.blks a) pr.M2).toArray.size := hnref a ▸ hi
      have hn' : n = node a ⟨i, hi'⟩ := by
        refine Family.nval_injective ?_
        rw [hn, hnodev]
        congr 2
        rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      show (xr a : (S.fam a).Node × Bool → ℝ) (n, β) =
        ∑ j ∈ Finset.range pr.lists.size, (0 : ℝ) ^ j * refC P j a i β
      rw [hJ, Finset.sum_range_one, pow_zero, one_mul, hxrap]
      have hval : ∑ k, ((if (n, β) = (node a k, false) then cval a k false else 0) +
          (if (n, β) = (node a k, true) then cval a k true else 0)) = cval a ⟨i, hi'⟩ β := by
        rw [Finset.sum_eq_single ⟨i, hi'⟩]
        · rw [hn']
          cases β
          · rw [if_pos rfl, if_neg (by simp), add_zero]
          · rw [if_neg (by simp), if_pos rfl, zero_add]
        · intro k _ hk
          have hne : n ≠ node a k := by
            rw [hn']
            exact fun h => hk (hnodeinj a h).symm
          rw [if_neg (fun h => hne (Prod.ext_iff.mp h).1),
            if_neg (fun h => hne (Prod.ext_iff.mp h).1), add_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [hval]
      unfold refC
      dsimp only
      have hPsl : P.sl 0 a = sl 0 a := rfl
      have hidx : (sl 0 a).length - nref pr a + i = (freeSL (aget D.free a)).length + i := by
        rw [hsllen, hnref, List.size_toArray]; omega
      have hget : (sl 0 a).getD ((freeSL (aget D.free a)).length + i) (0, 0, 0) =
          ((((nodeList (aget pr.blks a) pr.M2).toArray.getD i 0 : ℕ) : ℤ),
            (rz.getD (refOff (blksA D.tn D.td) D.M2 a + 2 * i) 0 : ℝ) / 2 ^ 128,
            (rz.getD (refOff (blksA D.tn D.td) D.M2 a + 2 * i + 1) 0 : ℝ) / 2 ^ 128) := by
        rw [hsl]
        dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        unfold refSL
        rw [List.getElem?_ofFn, dif_pos (show i < (nodeList (aget (blksA D.tn D.td) a)
          D.M2).toArray.size from hi'), Option.getD_some]
        rfl
      rw [hPsl, hidx, hget, hcval]
      cases β <;> simp
    · show (xr a : (S.fam a).Node × Bool → ℝ) p = 0
      rw [hxrap]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : p.1 ≠ node a i := by
        intro h
        have h1 := hnodev a i
        rw [← h] at h1
        have h2 := (mem_nodeList.mp (hnd a i)).2.1
        have h3 : (((nodeList (aget pr.blks a) pr.M2).toArray.getD i.val 0 : ℕ) : ℝ) ≤
            2 * pr.M2 := by exact_mod_cast h2
        rw [h1] at hp
        linarith
      rw [if_neg (fun h => hne (Prod.ext_iff.mp h).1),
        if_neg (fun h => hne (Prod.ext_iff.mp h).1), add_zero]
  set T : S.Target := targetA par α with hTdef
  have hTt : T.t = tA par α := targetA_t par α
  set tj : Fin 3 → ℕ → ℝ → ℝ := tjA θ α with htj
  have htA : ∀ a : Fin 3, T.t a = tj a 0 := by
    intro a
    rw [hTt]
    funext s
    rw [htj]
    fin_cases a
    · show 2 * (1 + α) * Real.exp (-(π * (1 - θ)) * s) = tjA θ α 0 0 s
      simp [tjA, ampR]
    · show 2 * (1 - α) * Real.exp (-(π * (1 - θ)) * s) = tjA θ α 1 0 s
      simp [tjA, ampR]
    · show (0 : ℝ) = tjA θ α 2 0 s
      simp [tjA, ampR]
  have htj' : ∀ (a : Fin 3) (n : (S.fam a).Node),
      T.t a (Family.nval n) = tj a 0 (Family.nval n) ∧
      T.t' a (Family.nval n) = tj a 1 (Family.nval n) := by
    intro a n
    refine ⟨by rw [htA], ?_⟩
    have h1 := T.deriv a n
    rw [htA] at h1
    have h2 := (isJet_tjA θ α a) 0 (Family.nval n)
    rw [Nat.cast_zero, zero_add, one_mul] at h2
    exact h1.unique h2
  have hTg : TgtOk pr 3 (tgtA D) tj P.u (fun _ => 0) := tgtOk_A D pr hJ htd htn had 0
  have htailT : TailOk (m := 3) pr (tgtA D) tj := tail_A D pr hM2 htd htn had
  have hsys := system_sound P hR T hTg htj' htailT hblock hres
  obtain ⟨hbij, hclose, heta⟩ := hsys
  have hsg : ∀ x, S.L x = T.rhs → ∀ (a : Fin 3) (s : ℝ), ((0 : ℕ) : ℝ) / 2048 ≤ s →
      0 ≤ Fj pr S tj x a 0 s ∧
      (Fj pr S tj x a 0 s = 0 → ∃ n : (S.fam a).Node, s = Family.nval n) := by
    intro x hx a
    exact signs P T hTg htj' (fun a yn y _ => sup2_A D htd htn had a yn y) hx (hclose x hx) heta a (hcells a) (hbar a)
      (htail a) (Nat.zero_le _)
  have hF0 : ∀ x s, Fj pr S tj x (0 : Fin 3) 0 s = tA par α 0 s - S.H x 0 s := by
    intro x s
    unfold Fj
    rw [Hj_zero, ← hTt, htA]
    have : (pr.sgn.getD ((0 : Fin 3) : ℕ) 1 : ℤ) = -1 := rfl
    rw [this]; push_cast; ring
  have hF1 : ∀ x s, Fj pr S tj x (1 : Fin 3) 0 s = tA par α 1 s - S.H x 1 s := by
    intro x s
    unfold Fj
    rw [Hj_zero, ← hTt, htA]
    have : (pr.sgn.getD ((1 : Fin 3) : ℕ) 1 : ℤ) = -1 := rfl
    rw [this]; push_cast; ring
  have hF2 : ∀ x s, Fj pr S tj x (2 : Fin 3) 0 s = S.H x 2 s := by
    intro x s
    unfold Fj
    rw [Hj_zero]
    have : (pr.sgn.getD ((2 : Fin 3) : ℕ) 1 : ℤ) = 1 := rfl
    have h2 : tj (2 : Fin 3) 0 s = 0 := by rw [htj]; simp [tjA, ampR]
    rw [this, h2]; push_cast; ring
  have h00 : ((0 : ℕ) : ℝ) / 2048 = 0 := by norm_num
  rw [h00] at hsg
  refine ⟨{
    toParamsA := par
    bijective := hbij
    Fe_nonneg := fun x hx s hs => ?_
    Fe_zero := fun x hx s hs h => ?_
    Fo_nonneg := fun x hx s hs => ?_
    Fo_zero := fun x hx s hs h => ?_
    Fh_nonneg := fun x hx s hs => ?_ }⟩
  · have h := (hsg x hx 0 s hs.le).1
    rw [hF0] at h
    linarith
  · refine (hsg x hx 0 s hs.le).2 ?_
    rw [hF0]
    linarith
  · have h := (hsg x hx 1 s hs).1
    rw [hF1] at h
    linarith
  · refine (hsg x hx 1 s hs).2 ?_
    rw [hF1]
    linarith
  · have h := (hsg x hx 2 s hs).1
    rwa [hF2] at h

end SQC
