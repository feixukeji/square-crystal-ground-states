import SQ.B.Assemble

/-!
# `CertificateB d` for every `d` in an interval, from the checks
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace SQC

open SQ SQ.Family SQCert

lemma half_le_nval {F : Family} {B : Blk} (hF : FamOk F B) (n : F.Node) :
    1 / 2 ≤ Family.nval n := by
  have h := Family.nval_pos n
  set k : ℕ := B.res.getD n.1.1.val 0 + 2 * n.1.2 * B.P with hk
  have e : Family.nval n = (k : ℝ) / 2 := by
    have e1 : Family.nval n = F.r n.1.1 + (n.1.2 : ℝ) * F.P := rfl
    have e2 := hF.r_eq n.1.1
    have e3 := hF.P_eq
    rw [e1, hk]
    push_cast
    linear_combination e2 + (n.1.2 : ℝ) * e3
  rw [e] at h ⊢
  have h1 : (0 : ℝ) < k := by linarith
  have h2 : 1 ≤ k := by exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast h2
  linarith

/-- left end of the cells (units `2^-11`) -/
def loB : Fin 4 → ℕ := ![20, 0, 40, 40]

theorem certB_of_checks (D : DataB) (ref inv : String) (lamB : ℕ) (t : Fin 4 → TailP) (d : ℝ)
    (hd : dminR D ^ 2 ≤ d ^ 2) (hd' : d ^ 2 ≤ dmaxR D ^ 2)
    (hfree : checkFreesB D = true)
    (hsetup : checkSetup quad (D.prob ref) = true)
    (hblock : checkBlock quad (D.prob ref) lamB inv = true)
    (hres : checkRes quad (D.prob ref) (tgtB D) lamB = true)
    (hcells : ∀ a : Fin 4, checkCells quad (D.prob ref) (tgtB D) a (loB a) ((t a).Sstar * 2048)
      = true)
    (hbar : ∀ a : Fin 4, checkBarrier quad (aget (blksB D) a) (t a).kn (t a).kd = true)
    (htail : ∀ a : Fin 4, checkTail quad (D.prob ref) (tgtB D) a (t a).Sstar (t a).nlow (t a).kn
      (t a).kd (t a).rn (t a).rd = true)
    (hnear0 : checkNear quad (D.prob ref) D 0 20 = true)
    (hnear2 : checkNear quad (D.prob ref) D 2 40 = true)
    (hnear3 : checkNear quad (D.prob ref) D 3 40 = true) :
    Nonempty (CertificateB d) := by
  classical
  have hD := DataOk.ofCheck hfree
  have hf := hfree
  unfold checkFreesB at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr0, hsame0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ :=
    hf
  unfold checkSetup at hsetup
  rw [Bool.and_eq_true] at hsetup
  obtain ⟨hq, hspec⟩ := hsetup
  have hQ := quadOk_of_check quad hq
  set pr := D.prob ref with hpr
  set rz := parseInts ref with hrz
  have hblks : pr.blks = blksB D := rfl
  have hspeca : ∀ a : Fin 4, checkSpec quad (aget (blksB D) a) = true := by
    intro a
    have ha : (a : ℕ) < pr.blks.size := a.2
    have h := (Array.all_eq_true.mp hspec) a ha
    have e : aget (blksB D) a = pr.blks[(a : ℕ)] := by
      unfold aget
      rw [← hblks, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha, Option.getD_some]
    rw [e]; exact h
  have hblk : ∀ a : Fin 4, BlkOk (aget pr.blks a) ∧
      ∀ r < (mkSpec quad (aget pr.blks a)).ntot,
        (den2 (aget pr.blks a) (aget (mkSpec quad (aget pr.blks a)).t r)).pos = true := by
    intro a
    have h := hspeca a
    unfold checkSpec at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    exact ⟨blkOk_of_check h.1, fun r hr => allUpto_spec h.2 r hr⟩
  have hfam : ∀ a : Fin 4, FamOk (famB a) (aget pr.blks a) := fun a => famOk_B D a
  have hJ : pr.lists.size = D.J + 1 := by
    show (memo (D.J + 1) _).size = D.J + 1
    unfold memo; rw [Array.size_ofFn]
  set f : ℕ → Fin 4 → FQ := fun j a => aget (aget D.free j) a with hfdef
  set len := refLen (blksB D) D.M2 with hlen
  set rf : ℕ → Array ℤ := fun j => rz.extract (j * len) ((j + 1) * len) with hrf
  have hfr : ∀ j < pr.lists.size, ∀ a : Fin 4, FreeOk (aget pr.blks a) (f j a) := by
    intro j hj a
    rw [hJ] at hj
    exact freeOk_of_check (allUpto_spec (allUpto_spec hfr0 j hj) a a.2)
  have hsame : ∀ a : Fin 4, SameNodes pr.lists.size (fun j => f j a) := by
    intro a j hj
    rw [hJ] at hj
    unfold sameNodes at hsame0
    have h := allUpto_spec (allUpto_spec hsame0 j hj) a a.2
    have h2 : (f j a).ent.map (·.1) = (f 0 a).ent.map (·.1) := by simpa using h
    have h3 := congrArg Array.toList h2
    rwa [Array.toList_map, Array.toList_map] at h3
  have hlists : ∀ j < pr.lists.size, ∀ a : Fin 4,
      aget (aget pr.lists j) a = mkList pr.blks pr.M2 (f j a) (rf j) a := by
    intro j hj a
    rw [hJ] at hj
    have e : aget pr.lists j = memo 4 (fun b => mkList (blksB D) D.M2 (aget (aget D.free j) b)
        (rf j) b) := by
      show aget (memo (D.J + 1) _) j = _
      rw [aget_memo _ hj]
    rw [e, aget_memo _ a.2]
    rfl
  have hM2 : pr.M2 = D.M2 := rfl
  -- the parameter
  obtain ⟨b1, b2, b3, b4, b5⟩ := hD.dc_bounds
  set u : ℝ := (d ^ 2 - dcR D) / wR D with hu
  have hw0 := hD.w_pos
  have hu1 : |u| ≤ 1 := by
    have e1 : dcR D + wR D = dmaxR D ^ 2 := by unfold dcR wR; ring
    have e2 : dcR D - wR D = dminR D ^ 2 := b3
    rw [hu, abs_div, abs_of_pos hw0, div_le_one hw0, abs_le]
    constructor <;> linarith
  -- the parameters of the blocks
  have hthx : thB D 0 = (D.txn : ℝ) / D.txd := rfl
  have hthy : thB D 2 = (D.tyn : ℝ) / D.tyd := rfl
  set θx : ℝ := thB D 0 with hθx
  set θy : ℝ := thB D 2 with hθy
  have hx := hD.thB_mem 0
  have hy := hD.thB_mem 2
  have hgapx : 0 < gap θx θy (35 / 36) := by
    have h := gap_pos' (hfam 0) (hblk 0).1
    have e1 : thR (aget pr.blks (0 : Fin 4)) = θx := rfl
    have e2 : thR' (aget pr.blks (0 : Fin 4)) = θy := rfl
    have e3 : (famB 0).band = 35 / 36 := famB1_band
    rw [e1, e2, e3] at h
    exact h
  have hgapy : 0 < gap θy θx (7 / 12) := by
    have h := gap_pos' (hfam 2) (hblk 2).1
    have e1 : thR (aget pr.blks (2 : Fin 4)) = θy := rfl
    have e2 : thR' (aget pr.blks (2 : Fin 4)) = θx := rfl
    have e3 : (famB 2).band = 7 / 12 := famBp_band
    rw [e1, e2, e3] at h
    exact h
  have h0fr : ∀ a : Fin 4, FreeOk (aget pr.blks a) (f 0 a) := fun a =>
    hfr 0 (by rw [hJ]; omega) a
  set par : ParamsB :=
    { θx := θx
      θy := θy
      θx_pos := hx.1
      θx_lt := hx.2
      θy_pos := hy.1
      θy_lt := hy.2
      gap_x := hgapx
      gap_y := hgapy
      free := fun a => freeU (hfam a) (hblk a).1.P_pos pr.lists.size (fun j => f j a) (h0fr a) u }
    with hpar
  set S : Blocks 4 := par.blocks with hS
  obtain ⟨P, hPu, hR⟩ := exists_setup (S := S) (pr := pr) (q := quad) rfl hQ
    (fun a => (hblk a).1) hfam
    (fun a => by fin_cases a <;> rfl) (fun a => by fin_cases a <;> rfl)
    (fun a => (hblk a).2)
    (fun a => by
      fin_cases a
      · refine ⟨[⟨true, 2, 1⟩, ⟨true, 3, 1⟩], rfl, by simp, by decide, fun G => ?_⟩
        have c0 : S.coup (0 : Fin 4) 0 = 0 := rfl
        have c1 : S.coup (0 : Fin 4) 1 = 0 := rfl
        have c2 : S.coup (0 : Fin 4) 2 = 1 / 2 := rfl
        have c3 : S.coup (0 : Fin 4) 3 = 1 / 2 := rfl
        show _ = ∑ b, S.coup (0 : Fin 4) b * G b
        rw [Fin.sum_univ_four, c0, c1, c2, c3]
        simp [ext0]
      · refine ⟨[⟨true, 2, 1⟩, ⟨true, 3, -1⟩], rfl, by simp, by decide, fun G => ?_⟩
        have c0 : S.coup (1 : Fin 4) 0 = 0 := rfl
        have c1 : S.coup (1 : Fin 4) 1 = 0 := rfl
        have c2 : S.coup (1 : Fin 4) 2 = 1 / 2 := rfl
        have c3 : S.coup (1 : Fin 4) 3 = -(1 / 2) := rfl
        show _ = ∑ b, S.coup (1 : Fin 4) b * G b
        rw [Fin.sum_univ_four, c0, c1, c2, c3]
        simp [ext0]; ring
      · refine ⟨[⟨true, 0, 2⟩, ⟨true, 1, 2⟩], rfl, by simp, by decide, fun G => ?_⟩
        have c0 : S.coup (2 : Fin 4) 0 = 1 := rfl
        have c1 : S.coup (2 : Fin 4) 1 = 1 := rfl
        have c2 : S.coup (2 : Fin 4) 2 = 0 := rfl
        have c3 : S.coup (2 : Fin 4) 3 = 0 := rfl
        show _ = ∑ b, S.coup (2 : Fin 4) b * G b
        rw [Fin.sum_univ_four, c0, c1, c2, c3]
        simp [ext0]
      · refine ⟨[⟨true, 0, 2⟩, ⟨true, 1, -2⟩], rfl, by simp, by decide, fun G => ?_⟩
        have c0 : S.coup (3 : Fin 4) 0 = 1 := rfl
        have c1 : S.coup (3 : Fin 4) 1 = -1 := rfl
        have c2 : S.coup (3 : Fin 4) 2 = 0 := rfl
        have c3 : S.coup (3 : Fin 4) 3 = 0 := rfl
        show _ = ∑ b, S.coup (3 : Fin 4) b * G b
        rw [Fin.sum_univ_four, c0, c1, c2, c3]
        simp [ext0]; try ring)
    (fun a => by
      fin_cases a
      exacts [Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl])
    (by rw [hJ]; omega) u hu1 f rf hfr hsame hlists (by rw [hM2]; exact hD.M2')
    (fun a => ⟨h0fr a, rfl⟩)
  -- the targets
  set T : S.Target := targetB par d with hTdef
  have hTt : T.t = tB par d := targetB_t par d
  have hθvec : (thB D) = ![par.θx, par.θx, par.θy, par.θy] := by
    funext a; fin_cases a <;> rfl
  set tj : Fin 4 → ℕ → ℝ → ℝ := tjB (thB D) (d ^ 2) with htj
  have hδ0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hdq : 1 / 16 ≤ d ^ 2 := le_trans b4 hd
  have htB : ∀ (a : Fin 4) (s : ℝ), 0 < s → 1 / 256 < s + shT (d ^ 2) a →
      tj a 0 s = T.t a s := by
    intro a s hs hs'
    rw [hTt, htj, tjB_eq _ hδ0 a 0 hs']
    exact rawJ_zero par d a hs (thB D) hθvec
  have hsh : ∀ (a : Fin 4) (s : ℝ), 1 / 256 < s → 1 / 256 < s + shT (d ^ 2) a := by
    intro a s hs
    have h0 : 0 ≤ shT (d ^ 2) a := by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by fin_cases a <;> simp) with h | h | h | h <;>
        subst h
      · exact le_of_eq rfl
      · exact hδ0
      · exact le_of_eq rfl
      · exact le_of_eq rfl
    linarith
  have htj' : ∀ (a : Fin 4) (n : (S.fam a).Node),
      T.t a (Family.nval n) = tj a 0 (Family.nval n) ∧
      T.t' a (Family.nval n) = tj a 1 (Family.nval n) := by
    intro a n
    have hn : 1 / 2 ≤ Family.nval n := half_le_nval (hfam a) n
    have hev : T.t a =ᶠ[𝓝 (Family.nval n)] tj a 0 := by
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) / 4 < Family.nval n by linarith)] with s hs
      have hs' : 1 / 4 < s := hs
      exact (htB a s (by linarith) (hsh a s (by linarith))).symm
    refine ⟨hev.eq_of_nhds, ?_⟩
    have h1 := (T.deriv a n).congr_of_eventuallyEq hev.symm
    have h2 := (isJet_tjB (thB D) hδ0 a) 0 (Family.nval n)
    rw [Nat.cast_zero, zero_add, one_mul] at h2
    exact h1.unique h2
  have hTg : TgtOk pr 4 (tgtB D) tj P.u lo0B := by
    rw [hPu]; exact tgtOk_B hD pr hJ hd hd'
  have htailT : TailOk (m := 4) pr (tgtB D) tj := tail_B hD pr hM2 d
  obtain ⟨hbij, hclose, heta⟩ := system_sound P hR T hTg htj' htailT hblock hres
  have hsup2 : ∀ (a : Fin 4) (yn : ℕ) (y : ℝ), 4096 ≤ yn → (yn : ℝ) / 4096 ≤ y →
      |2 * tj a 2 y| * 2 ^ 128 ≤ ((tgtB D).sup2 a yn : ℝ) := fun a yn y h1 h2 =>
    sup2_bound hD a h1 h2
  have hsg : ∀ x, S.L x = T.rhs → ∀ (a : Fin 4) (s : ℝ), ((loB a : ℕ) : ℝ) / 2048 ≤ s →
      0 ≤ Fj pr S tj x a 0 s ∧
      (Fj pr S tj x a 0 s = 0 → ∃ n : (S.fam a).Node, s = Family.nval n) := by
    intro x hx a
    refine signs P T hTg htj' hsup2 hx (hclose x hx) heta a (hcells a) (hbar a) (htail a) ?_
    fin_cases a
    · show 40 ≤ 2 * 20; norm_num
    · show 0 ≤ 2 * 0; norm_num
    · show 80 ≤ 2 * 40; norm_num
    · show 80 ≤ 2 * 40; norm_num
  -- near the singularity
  have hnear : ∀ x, S.L x = T.rhs → ∀ (a : Fin 4) (lo : ℕ),
      checkNear quad pr D a lo = true → ∃ (L v : ℝ), 0 < L + v ∧
        (∀ s ∈ Icc (0 : ℝ) ((lo : ℝ) / 2048),
          L ≤ (pr.sgn.getD a 1 : ℝ) * Hj S x a 0 s) ∧
        v ≤ (if a = 3 then Iint 0 ((lo : ℝ) / 2048) 0 - Iint 0 ((lo : ℝ) / 2048) (dminR D ^ 2)
          else Iint 0 ((lo : ℝ) / 2048) 0) := by
    intro x hx a lo hc
    unfold checkNear at hc
    dsimp only at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hcell, hpos⟩ := hc
    obtain ⟨h0, -, h4096, -⟩ := cellOk_spec hcell
    have hlo20 : lo < 2 ^ 20 := lt_of_le_of_lt h4096 (by norm_num)
    have h0T : TgtOk pr 4 tgtZero (fun _ _ _ => (0 : ℝ)) P.u (fun _ => 0) := tgtOk_zero pr P.u
    have hjf : JfOk 0 (jfOf pr (mkEnv quad pr) tgtZero a)
        (Fj pr S (fun _ _ _ => (0 : ℝ)) x a) := by
      refine ⟨isJet_Fj pr S h0T.isJet x a, fun cn rn hcl _ i hi => ?_, fun cn rn hcl _ y hyc => ?_⟩
      · obtain ⟨hr, hle, -, hsum⟩ := cellOk_spec hcl
        have hcn : cn < 2 ^ 20 := lt_of_le_of_lt (show cn ≤ 1048575 by omega) (by norm_num)
        exact mem_fJet P h0T (hclose x hx) heta a cn rn KT hr hle (Nat.zero_le _) hcn i hi
      · obtain ⟨hr, hle, -, hsum⟩ := cellOk_spec hcl
        have hcn : cn < 2 ^ 20 := lt_of_le_of_lt (show cn ≤ 1048575 by omega) (by norm_num)
        exact fRem_bound P h0T (hclose x hx) heta a cn rn KT hr hle (Nat.zero_le _) hcn y hyc
    have hval := value_lb hjf hcell (Nat.zero_le _)
    set sa : ℝ := (lo : ℝ) / 2048 with hsa
    have hsa0 : 0 < sa := by
      have : (0 : ℝ) < lo := by exact_mod_cast h0
      positivity
    have hsar : (RB.ofFrac lo 2048).Mem sa := by
      simpa [hsa] using RB.mem_ofFrac (lo : ℤ) (q := 2048) (by norm_num)
    have hsa1 : 1 / 4096 ≤ sa := by
      have : (1 : ℝ) ≤ lo := by exact_mod_cast h0
      rw [hsa]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    have hyok : YOk (RB.ofFrac lo 2048) sa := ⟨hsar, hsa1, by show (1 : ℕ) ≤ 16; norm_num⟩
    have hsahi : sa ≤ 2 ^ 20 := by
      have h1 : (lo : ℝ) ≤ 4096 := by exact_mod_cast h4096
      rw [hsa, div_le_iff₀ (by norm_num : (0 : ℝ) < 2048)]
      exact h1.trans (by norm_num)
    have hg0 := hyok.g0
    have hez : (rbexp (-(piR * RB.ofFrac lo 2048))).Mem (Real.exp (-(π * sa))) :=
      mem_rbexp (RB.mem_neg (RB.mem_mul mem_piR hsar))
    set vb : RB := if (a : ℕ) = 3 then
        g0B (RB.ofFrac lo 2048) - gNegC (piR * D.dlo)
          (gSeq (piR * RB.ofFrac lo 2048) (g0B (RB.ofFrac lo 2048)) (nS + 1)) 0
      else g0B (RB.ofFrac lo 2048) with hvb
    set v : ℝ := if a = 3 then Iint 0 sa 0 - Iint 0 sa (dminR D ^ 2) else Iint 0 sa 0 with hv
    have hI0 : ∀ κ : ℝ, gm 0 sa κ * Real.exp (-(π * sa)) = Iint 0 sa κ := by
      intro κ
      rw [Iint_eq_gm 0 sa κ, mul_comm]
    have hvm : (vb * rbexp (-(piR * RB.ofFrac lo 2048))).Mem v := by
      rw [hvb, hv]
      by_cases ha : a = 3
      · rw [if_pos (show (a : ℕ) = 3 by rw [ha]; rfl), if_pos ha, ← hI0, ← hI0, ← sub_mul]
        refine RB.mem_mul (RB.mem_sub hg0 ?_) hez
        have hgs : ∀ n ≤ nS + 0, (aget (gSeq (piR * RB.ofFrac lo 2048) (g0B (RB.ofFrac lo 2048))
            (nS + 1)) n).Mem (Gh n (π * sa)) := fun n hn =>
          mem_gSeq (mul_pos Real.pi_pos hsa0) (RB.mem_mul mem_piR hsar) (mem_g0B hsa1 hsar) _ n
            (by omega)
        have h := mem_gNegC (p := 0) (c := piR * D.dlo) (κ := dminR D ^ 2) hsa0 (sq_nonneg _)
          (RB.mem_mul mem_piR hD.dlo_mem) hgs
        rwa [Nat.cast_zero, neg_zero] at h
      · rw [if_neg (show ¬ (a : ℕ) = 3 from fun e => ha (Fin.ext e)), if_neg ha, ← hI0]
        exact RB.mem_mul hg0 hez
    set x0 := jfOf pr (mkEnv quad pr) tgtZero a lo lo with hx0
    refine ⟨(lbVal x0.1 x0.2 KT : ℝ) / 2 ^ 128,
      (((vb * rbexp (-(piR * RB.ofFrac lo 2048))).lo : ℤ) : ℝ) / 2 ^ 128, ?_, ?_, ?_⟩
    · rw [← add_div]
      refine div_pos ?_ (by positivity)
      have h : (0 : ℤ) < lbVal x0.1 x0.2 KT + (vb * rbexp (-(piR * RB.ofFrac lo 2048))).lo :=
        hpos
      exact_mod_cast h
    · intro s hs
      have hmem : s ∈ Icc ((lo : ℝ) / 4096 - lo / 4096) ((lo : ℝ) / 4096 + lo / 4096) := by
        rw [sub_self]
        refine ⟨hs.1, hs.2.trans (le_of_eq ?_)⟩
        rw [hsa]; ring
      have h := hval s hmem
      rw [div_le_iff₀ (by positivity)]
      refine h.trans (le_of_eq ?_)
      unfold Fj
      rw [sub_zero]
    · rw [div_le_iff₀ (by positivity)]
      exact RB.lo_le hvm
  -- the four functions
  have hF : ∀ x (a : Fin 4) (s : ℝ), 0 < s → 1 / 256 < s + shT (d ^ 2) a →
      Fj pr S tj x a 0 s = (pr.sgn.getD a 1 : ℝ) * (S.H x a s - tB par d a s) := by
    intro x a s hs hs'
    unfold Fj
    rw [Hj_zero, htB a s hs hs', hTt]
  have sg0 : (pr.sgn.getD ((0 : Fin 4) : ℕ) 1 : ℤ) = -1 := rfl
  have sg1 : (pr.sgn.getD ((1 : Fin 4) : ℕ) 1 : ℤ) = -1 := rfl
  have sg2 : (pr.sgn.getD ((2 : Fin 4) : ℕ) 1 : ℤ) = 1 := rfl
  have sg3 : (pr.sgn.getD ((3 : Fin 4) : ℕ) 1 : ℤ) = 1 := rfl
  have hVS : ∀ y y' : ℝ, 0 < y → y ≤ y' → Iint 0 y' 0 ≤ Iint 0 y 0 := fun y y' h1 h2 =>
    Iint_mono le_rfl h1 h2 le_rfl le_rfl
  have hexp1 : ∀ (θ s : ℝ), 0 ≤ θ → 0 ≤ s → 1 ≤ Real.exp (π * θ * s) := fun θ s h1 h2 =>
    Real.one_le_exp (mul_nonneg (mul_nonneg Real.pi_pos.le h1) h2)
  -- strict positivity near the singularity
  have near0 : ∀ x, S.L x = T.rhs → ∀ s, 0 < s → s ≤ ((20 : ℕ) : ℝ) / 2048 →
      S.H x 0 s < tB par d 0 s := by
    intro x hx s hs hsa
    obtain ⟨L, v, hLv, hL, hv⟩ := hnear x hx 0 20 hnear0
    have h1 := hL s ⟨hs.le, hsa⟩
    rw [sg0, Hj_zero] at h1
    push_cast at h1
    rw [if_neg (by decide : (0 : Fin 4) ≠ 3)] at hv
    have h2 : v ≤ tB par d 0 s := by
      show v ≤ Real.exp (π * par.θx * s) * VS s
      rw [VS_eq hs]
      refine hv.trans ((hVS s _ hs hsa).trans ?_)
      exact le_mul_of_one_le_left (Iint_nonneg _ _ _) (hexp1 _ _ par.θx_pos.le hs.le)
    linarith
  have near2 : ∀ x, S.L x = T.rhs → ∀ s, 0 < s → s ≤ ((40 : ℕ) : ℝ) / 2048 →
      tB par d 2 s < S.H x 2 s := by
    intro x hx' s hs hsa
    obtain ⟨L, v, hLv, hL, hv⟩ := hnear x hx' 2 40 hnear2
    have h1 := hL s ⟨hs.le, hsa⟩
    rw [sg2, Hj_zero] at h1
    push_cast at h1
    rw [one_mul] at h1
    rw [if_neg (by decide : (2 : Fin 4) ≠ 3)] at hv
    have h2 : tB par d 2 s ≤ -v := by
      show -(Real.exp (π * par.θy * s) * (Lh 0 0 s + Lh 0 (d ^ 2) s)) ≤ -v
      rw [neg_le_neg_iff, Lh_eq, Lh_eq]
      refine (hv.trans (hVS s _ hs hsa)).trans ?_
      have h3 := Iint_nonneg 0 s (d ^ 2)
      refine le_trans (le_add_of_nonneg_right h3) ?_
      exact le_mul_of_one_le_left (add_nonneg (Iint_nonneg _ _ _) h3) (hexp1 _ _ hy.1.le hs.le)
    linarith
  have near3 : ∀ x, S.L x = T.rhs → ∃ c : ℝ, 0 < c ∧
      (∀ s, 0 < s → s ≤ ((40 : ℕ) : ℝ) / 2048 → tB par d 3 s + c ≤ S.H x 3 s) ∧
      tB par d 3 0 + c ≤ S.H x 3 0 := by
    intro x hx'
    obtain ⟨L, v, hLv, hL, hv⟩ := hnear x hx' 3 40 hnear3
    rw [if_pos rfl] at hv
    set sa : ℝ := ((40 : ℕ) : ℝ) / 2048 with hsa
    have hsa0 : 0 < sa := by rw [hsa]; norm_num
    have hZ : v ≤ Zh d sa := by
      rw [Zh_eq_sub d hsa0, Lh_eq, Lh_eq]
      exact hv.trans (Iint_sub_mono hsa0 le_rfl (sq_nonneg _) hd)
    have hH : ∀ s ∈ Icc (0 : ℝ) sa, L ≤ S.H x 3 s := by
      intro s hs
      have h1 := hL s hs
      rw [sg3, Hj_zero] at h1
      push_cast at h1
      rwa [one_mul] at h1
    refine ⟨L + v, hLv, fun s hs hle => ?_, ?_⟩
    · have h1 := hH s ⟨hs.le, hle⟩
      have h2 : tB par d 3 s ≤ -v := by
        show -(Real.exp (π * par.θy * s) * Zh d s) ≤ -v
        rw [neg_le_neg_iff, Zh_eq_sub d hs, Lh_eq, Lh_eq]
        have h3 := Iint_sub_mono hs hle (sq_nonneg (dminR D)) hd
        have h4 : v ≤ Iint 0 s 0 - Iint 0 s (d ^ 2) := by
          refine hv.trans ?_
          have h5 := Iint_sub_mono (c := dminR D ^ 2) (c' := dminR D ^ 2) hs hle (sq_nonneg _)
            le_rfl
          have h6 := Iint_mono (m := 0) (m' := 0) (y := s) (y' := s) (c := dminR D ^ 2)
            (c' := d ^ 2) le_rfl hs le_rfl (sq_nonneg _) hd
          linarith
        have h7 : 0 ≤ Iint 0 s 0 - Iint 0 s (d ^ 2) :=
          sub_nonneg.mpr (Iint_mono le_rfl hs le_rfl le_rfl (sq_nonneg d))
        exact h4.trans (le_mul_of_one_le_left h7 (hexp1 _ _ hy.1.le hs.le))
      linarith
    · have h1 := hH 0 ⟨le_rfl, hsa0.le⟩
      have h2 : tB par d 3 0 ≤ -v := by
        show -(Real.exp (π * par.θy * 0) * Zh d 0) ≤ -v
        rw [mul_zero, Real.exp_zero, one_mul, neg_le_neg_iff]
        exact hZ.trans (Zh_le_zero d hsa0.le)
      linarith
  have far : ∀ x, S.L x = T.rhs → ∀ (a : Fin 4) (s : ℝ), 0 < s →
      1 / 256 < s + shT (d ^ 2) a → ((loB a : ℕ) : ℝ) / 2048 ≤ s →
      0 ≤ (pr.sgn.getD a 1 : ℝ) * (S.H x a s - tB par d a s) ∧
      (S.H x a s = tB par d a s → ∃ n : (S.fam a).Node, s = Family.nval n) := by
    intro x hx' a s hs hs' hlo
    have h := hsg x hx' a s hlo
    rw [hF x a s hs hs'] at h
    exact ⟨h.1, fun e => h.2 (by rw [e, sub_self, mul_zero])⟩
  have l20 : (1 : ℝ) / 256 < ((20 : ℕ) : ℝ) / 2048 := by norm_num
  have l40 : (1 : ℝ) / 256 < ((40 : ℕ) : ℝ) / 2048 := by norm_num
  have h1d : ∀ s : ℝ, 0 ≤ s → 1 / 256 < s + shT (d ^ 2) 1 := by
    intro s hs
    have : shT (d ^ 2) 1 = d ^ 2 := rfl
    rw [this]; linarith
  -- block 1 also at `s = 0`
  have F2 : ∀ x, S.L x = T.rhs → ∀ s, 0 ≤ s → 0 ≤ tB par d 1 s - S.H x 1 s ∧
      (S.H x 1 s = tB par d 1 s → ∃ n : (S.fam 1).Node, s = Family.nval n) := by
    intro x hx' s hs
    have h := hsg x hx' 1 s (by
      have : ((loB 1 : ℕ) : ℝ) = 0 := by norm_num [loB]
      rw [this, zero_div]; exact hs)
    have e : tj 1 0 s = tB par d 1 s := by
      rcases hs.lt_or_eq with h0 | h0
      · rw [htB 1 s h0 (h1d s hs), hTt]
      · subst h0
        rw [htj, tjB_eq _ hδ0 1 0 (h1d 0 le_rfl)]
        have s1 : shT (d ^ 2) 1 = d ^ 2 := rfl
        rw [s1, zero_add]
        have hd0 : 0 < d ^ 2 := by linarith
        show 1 * jmul (exJ (thB D 1) (d ^ 2)) (inJ (d ^ 2) 1) 0 (d ^ 2) = Real.exp (π * par.θx * 0)
          * VS (0 + d ^ 2)
        unfold jmul exJ
        rw [zero_add, Finset.sum_range_one, zero_add, VS_eq hd0]
        show 1 * ((π * thB D 1) ^ 0 / ((0 : ℕ).factorial : ℝ) *
          Real.exp (π * thB D 1 * (d ^ 2 - d ^ 2)) * Ic 0 0 0 (d ^ 2)) = _
        unfold Ic
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, sub_self,
          mul_zero, Real.exp_zero, Nat.cast_zero, add_zero]
    have eF : Fj pr S tj x 1 0 s = tB par d 1 s - S.H x 1 s := by
      unfold Fj
      rw [Hj_zero, e, sg1]; push_cast; ring
    rw [eF] at h
    exact ⟨h.1, fun he => h.2 (by rw [he, sub_self])⟩
  refine ⟨{
    toParamsB := par
    d_ne := fun h0 => by rw [h0] at hdq; norm_num at hdq
    bijective := hbij
    F1_nonneg := fun x hx' s hs => ?_
    F1_zero := fun x hx' s hs he => ?_
    F2_nonneg := fun x hx' s hs => ?_
    F2_zero := fun x hx' s hs he => (F2 x hx' s hs).2 he
    Fp_nonneg := fun x hx' s hs => ?_
    Fm_nonneg := fun x hx' s hs => ?_
    Fm_zero_pos := fun x hx' => ?_ }⟩
  · rcases le_total s (((20 : ℕ) : ℝ) / 2048) with h | h
    · exact (near0 x hx' s hs h).le
    · have h' := (far x hx' 0 s hs (hsh 0 s (lt_of_lt_of_le l20 h)) h).1
      rw [sg0] at h'
      push_cast at h'
      linarith
  · rcases le_or_gt s (((20 : ℕ) : ℝ) / 2048) with h | h
    · exact absurd he (near0 x hx' s hs h).ne
    · exact (far x hx' 0 s hs (hsh 0 s (lt_trans l20 h)) h.le).2 he
  · have h := (F2 x hx' s hs).1
    linarith
  · rcases le_total s (((40 : ℕ) : ℝ) / 2048) with h | h
    · exact (near2 x hx' s hs h).le
    · have h' := (far x hx' 2 s hs (hsh 2 s (lt_of_lt_of_le l40 h)) h).1
      rw [sg2] at h'
      push_cast at h'
      linarith
  · rcases le_total s (((40 : ℕ) : ℝ) / 2048) with h | h
    · obtain ⟨c, hc, h1, -⟩ := near3 x hx'
      have := h1 s hs h
      linarith
    · have h' := (far x hx' 3 s hs (hsh 3 s (lt_of_lt_of_le l40 h)) h).1
      rw [sg3] at h'
      push_cast at h'
      linarith
  · obtain ⟨c, hc, -, h2⟩ := near3 x hx'
    linarith

end SQC
