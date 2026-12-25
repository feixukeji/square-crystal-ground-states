import SQ.Check.ProbA
import SQ.Check.Expint

/-!
# Theorem B: blocks, targets and data

The target coefficients are combinations of `I_m(y, c) = ∫₁^∞ u^{m-1/2} e^{-πyu-πc/u} du`, kept in
the scaled form `g_m = e^{πy} I_m`.  Soundness: `SQ/Num/IInt.lean`, `SQ/B/Target.lean`.
-/

namespace SQC

/-- `g(n, z)`, `n < N`: `g(n+1) = (1 - z g(n)) / (n + 1/2)` -/
def gSeq (z g0 : RB) (N : Nat) : Array RB :=
  iterFn (#[g0] : Array RB)
    (fun n (a : Array RB) =>
      a.push (((RB.ofInt 1 - z * aget a n).mulInt 2).divNat (2 * n + 1))) (N - 1)

/-- terms of the exponential series in `c` -/
def nS : Nat := 36

/-- `g_{-p}(y, c) = ∑_n (-πc)ⁿ/n! g(n+p, πy)`; `c` stands for `πc` -/
def gNegC (c : RB) (gs : Array RB) (p : Nat) : RB :=
  let x := iterFn (RB.zero, RB.ofInt 1)
    (fun n (x : RB × RB) =>
      (x.1 + x.2 * aget gs (n + p), ((x.2 * (-c)).divNat (n + 1)))) nS
  x.1.widen (x.2 * aget gs (nS + p)).absHi

/-- `tⁿ/n!`, `n ≤ K` -/
def powDiv (t : RB) (K : Nat) : Array RB :=
  iterFn (#[RB.ofInt 1] : Array RB)
    (fun n (a : Array RB) => a.push ((aget a n * t).divNat (n + 1))) K

/-- `e_k = g_{k+j} (πρ)ᵏ/k!` for `c = 0`, `k < K`; `gj = g_j`, `r = ρ/y`, `t = powDiv (πρ)` -/
def eUp (j : Nat) (gj r : RB) (t : Array RB) (K : Nat) : Array RB :=
  iterFn (#[gj] : Array RB)
    (fun k (a : Array RB) =>
      a.push (((aget a k * RB.ofFrac (2 * (k + j) + 1 : Nat) (2 * (k + 1))) +
        (aget t k).divNat (k + 1)) * r)) (K - 1)

/-- `h_m = g_m(y, c) (πρ)ᵐ/m!`, `m < K`; `c = πc`, `ec = e^{-πc}`, `pr = πρ` -/
def hUp (g0 gm1 c ec r pr : RB) (t : Array RB) (K : Nat) : Array RB :=
  iterFn (#[g0] : Array RB)
    (fun m (a : Array RB) =>
      let v :=
        if m = 0 then (aget a 0).divNat 2 + c * gm1 + ec
        else aget a m * RB.ofFrac (2 * m + 1 : Nat) (2 * (m + 1)) +
          (c * pr * aget a (m - 1)).divNat (m * (m + 1)) + (ec * aget t m).divNat (m + 1)
      a.push (v * r)) (K - 1)

/-! ### Parameters of an interval -/

structure DataB where
  txn : Nat
  txd : Nat
  tyn : Nat
  tyd : Nat
  /-- `dmin = an/ad`, `dmax = bn/bd` -/
  an : Nat
  ad : Nat
  bn : Nat
  bd : Nat
  J : Nat
  M : Nat
  M2 : Nat
  etaE : Nat
  /-- free data: order, block -/
  free : Array (Array FQ)

instance : Inhabited DataB := ⟨⟨1, 3, 1, 4, 2, 5, 9, 20, 0, 1, 1, 1, #[]⟩⟩

namespace DataB
variable (D : DataB)

/-- `δ_c = (dmin² + dmax²)/2` -/
def dc : RB := RB.ofFrac (D.an ^ 2 * D.bd ^ 2 + D.bn ^ 2 * D.ad ^ 2 : Nat) (2 * D.ad ^ 2 * D.bd ^ 2)
/-- `w = (dmax² - dmin²)/2` -/
def wd : RB :=
  RB.ofFrac ((D.bn ^ 2 * D.ad ^ 2 : Nat) - (D.an ^ 2 * D.bd ^ 2 : Nat) : Int) (2 * D.ad ^ 2 * D.bd ^ 2)
/-- `dmin²` -/
def dlo : RB := RB.ofFrac (D.an ^ 2 : Nat) (D.ad ^ 2)

/-- numerator and denominator of `θ` for block `a` -/
def th (a : Nat) : Nat × Nat := if a < 2 then (D.txn, D.txd) else (D.tyn, D.tyd)

end DataB

/-! ### Targets -/

/-- common quantities of a cell -/
structure CellB where
  /-- `(πθρ)^i/i!` -/
  ex : Array RB
  /-- `πρ` and `(πρ)^k/k!` -/
  pr : RB
  t : Array RB

def cellB (D : DataB) (a rn K : Nat) : CellB :=
  let th := D.th a
  let pr := piR * RB.ofFrac rn 4096
  { ex := powDiv ((pr.mulInt th.1).divNat th.2) K
    pr := pr
    t := powDiv pr (K + 1) }

/-- `e^{-π(1-θ)y}` for `y = yn/4096` -/
def expB (D : DataB) (a yn : Nat) : RB :=
  let th := D.th a
  rbexp (-(piR * RB.ofFrac (((th.2 : Int) - th.1) * yn) (th.2 * 4096)))

def g0Of (o : Option RB) : RB :=
  match o with
  | some g => g
  | none => ⟨0, 2 ^ 200⟩

/-- `g_0(y) = G(πy)`; the zero ball with a large radius if the march fails -/
def g0B (y : RB) : RB := g0Of (gAt (piR * y))

/-- `h_m(y, 0)`, `m < K` -/
def h0B (c : CellB) (y r : RB) (K : Nat) : Array RB := eUp 0 (g0B y) r c.t K

/-- `g_j(y)` for `c = 0` from `g_{m+1} = ((m + 1/2) g_m + 1)/(π y)` -/
def gUp (y : RB) (j : Nat) : RB :=
  iterFn (g0B y)
    (fun m g => ((g.mulInt (2 * m + 1)).divNat 2 + RB.ofInt 1) * RB.inv (piR * y)) j

/-- `ρ/y` -/
def ratioB (rn : Nat) (y : RB) : RB := RB.ofFrac rn 4096 * RB.inv y

/-- Cauchy product with the exponential factor -/
def cauchyEx (ex f : Array RB) (K : Nat) : Array RB :=
  memo K (fun k =>
    iterFn RB.zero (fun i s => s + aget ex i * aget f (k - i)) (k + 1))

def sgnPow (n : Nat) (x : RB) : RB := if n % 2 = 0 then x else -x

/-- coefficient `k` of order `j` of `VS ∓ W` for the blocks `p`, `m` -/
def wCo (c : CellB) (hc : Array RB) (gneg : Array RB) (wj : RB) (j k : Nat) : RB :=
  let core :=
    if j ≤ k then
      -- `(πρ)^k/k! = (πρ)^{k-j}/(k-j)! · (πρ)^j (k-j)!/k!`
      (aget hc (k - j) * (aget c.t j)).mulInt (Nat.factorial' j * Nat.factorial' (k - j)) |>.divNat
        (Nat.factorial' k)
    else aget gneg (j - k) * aget c.t k
  sgnPow (k + j) (core * wj)
where
  Nat.factorial' : Nat → Nat
    | 0 => 1
    | n + 1 => (n + 1) * Nat.factorial' n

/-- coefficients (order `j`, `k < K`) of the target of block `a` -/
def jetB (D : DataB) (j a cn rn K : Nat) : Array RB :=
  let c := cellB D a rn K
  let y0 := RB.ofFrac cn 4096
  let wj := aget (powDiv (piR * D.wd) (D.J + 1)) j
  let e0 := expB D a cn
  let f : Array RB :=
    if a = 0 then
      if j = 0 then
        let h := h0B c y0 (ratioB rn y0) K
        memo K (fun k => sgnPow k (aget h k))
      else memo K (fun _ => RB.zero)
    else if a = 1 then
      let y1 := y0 + D.dc
      let e := eUp j (gUp y1 j) (ratioB rn y1) c.t K
      let eb := rbexp (-(piR * D.dc))
      memo K (fun k => sgnPow (k + j) (aget e k * wj * eb))
    else
      let pc := piR * D.dc
      let z := piR * y0
      let gs := gSeq z (g0B y0) (nS + D.J + 3)
      let gneg := memo (D.J + 2) (fun p => gNegC pc gs p)
      let ec := rbexp (-pc)
      let hc := hUp (aget gneg 0) (aget gneg 1) pc ec (ratioB rn y0) c.pr c.t K
      let v := if j = 0 then
          let h := h0B c y0 (ratioB rn y0) K
          memo K (fun k => sgnPow k (aget h k))
        else memo K (fun _ => RB.zero)
      memo K (fun k =>
        let w := wCo c hc gneg wj j k
        if a = 2 then -(aget v k + w) else -(aget v k - w))
  let g := cauchyEx c.ex f K
  memo K (fun k => aget g k * e0)

/-- parameter remainder of the coefficients -/
def errB (D : DataB) (a cn rn K : Nat) : Nat :=
  if a = 0 then 0 else
  let c := cellB D a rn K
  let y0 := RB.ofFrac cn 4096
  let wj := aget (powDiv (piR * D.wd) (D.J + 1)) (D.J + 1)
  let f : Array RB :=
    if a = 1 then
      let y1 := y0 + D.dlo
      eUp (D.J + 1) (gUp y1 (D.J + 1)) (ratioB rn y1) c.t K
    else h0B c y0 (ratioB rn y0) K
  let g := cauchyEx c.ex f K
  let e0 := if a = 1 then expB D a cn * rbexp (-(piR * D.dlo)) else expB D a cn
  sumNat (fun k => (aget g k * wj * e0).absHi) K

/-- `sup |t_K| ρᴷ` over the cell -/
def remB (D : DataB) (a cn rn K : Nat) : Nat :=
  let th := D.th a
  let c := cellB D a rn (K + 1)
  let ylo := RB.ofFrac ((cn - rn : Nat) : Int) 4096 + (if a = 1 then D.dlo else RB.zero)
  let h := h0B c ylo (ratioB rn ylo) (K + 1)
  let s := iterFn RB.zero (fun i s => s + aget c.ex i * aget h (K - i)) (K + 1)
  -- `e^{πθ(y0+ρ) - π y_lo}`
  let e := rbexp (piR * RB.ofFrac ((th.1 : Int) * (cn + rn : Nat)) (th.2 * 4096) - piR * ylo)
  (s * e).absHi * 2

/-- `sup |t''|` on `y ≥ yn/4096` -/
def sup2B (D : DataB) (a yn : Nat) : Nat :=
  let y := RB.ofFrac yn 4096
  let c := cellB D a 4096 3
  let h := h0B c y (ratioB 4096 y) 3
  let s := iterFn RB.zero (fun i s => s + aget c.ex i * aget h (2 - i)) 3
  (s * expB D a yn).absHi * 4

/-- `∑_{n > M2} |t(n)| + |t'(n)|` over half integers -/
def tailB (D : DataB) (a M2 : Nat) : Nat :=
  let th := D.th a
  let y := RB.ofFrac M2 1
  let g0 := g0B y
  let g1 := (g0.divNat 2 + RB.ofInt 1) * RB.inv (piR * y)
  let C := (g0 * (RB.ofInt 1 + (piR.mulInt th.1).divNat th.2) + piR * g1).mulInt 2
  let dec := (9 * (th.2 - th.1) * M2) / (2 * th.2)
  let T := 4 * (2 * th.2 / (9 * (th.2 - th.1)) + 1) + 4
  ((C.absHi * T) >>> dec) + 1

def tgtB (D : DataB) : Tgt :=
  { jet := fun j a cn rn K => jetB D j a cn rn K
    err := fun a cn rn K => errB D a cn rn K
    rem := fun a cn rn K => remB D a cn rn K
    sup2 := fun a yn => sup2B D a yn
    tail := fun a M2 => tailB D a M2 }

def tgtZero : Tgt :=
  { jet := fun _ _ _ _ K => memo K (fun _ => RB.zero)
    err := fun _ _ _ _ => 0
    rem := fun _ _ _ _ => 0
    sup2 := fun _ _ => 0
    tail := fun _ _ => 0 }

/-! ### Blocks and data -/

def resB1n : List Nat := (List.range 72).filter (fun r =>
  (r % 8 == 0 || r % 8 == 1 || r % 8 == 2 || r % 8 == 4 || r % 8 == 5) && r % 9 != 3 && r % 9 != 6)

def resBpn : List Nat := (List.range 72).filter (fun r =>
  (r % 8 == 0 || r % 8 == 2 || r % 8 == 4) && r % 9 != 3 && r % 9 != 6)

def blksB (D : DataB) : Array Blk :=
  #[⟨72, (resB1n.map (2 * ·)).toArray, D.txn, D.txd, D.tyn, D.tyd, 1⟩,
    ⟨18, #[1, 5, 9, 13, 17, 25, 29], D.txn, D.txd, D.tyn, D.tyd, 4⟩,
    -- for `θ_y < 1/5` the discs of this block must be finer: their radius is `1/32`
    ⟨72, (resBpn.map (2 * ·)).toArray, D.tyn, D.tyd, D.txn, D.txd,
      if 5 * D.tyn < D.tyd then 4 else 2⟩,
    ⟨4, #[2], D.tyn, D.tyd, D.txn, D.txd, 32⟩]

def termsB : Array (Array Term) :=
  #[#[⟨false, 0, 2⟩, ⟨true, 2, 1⟩, ⟨true, 3, 1⟩],
    #[⟨false, 1, 2⟩, ⟨true, 2, 1⟩, ⟨true, 3, -1⟩],
    #[⟨false, 2, 2⟩, ⟨true, 0, 2⟩, ⟨true, 1, 2⟩],
    #[⟨false, 3, 2⟩, ⟨true, 0, 2⟩, ⟨true, 1, -2⟩]]

def sgnB : Array Int := #[-1, -1, 1, 1]

/-- number of reference entries of one parameter order -/
def refLen (blks : Array Blk) (M2 : Nat) : Nat := refOff blks M2 blks.size

def DataB.prob (D : DataB) (ref : String) : Prob :=
  let blks := blksB D
  let r := parseInts ref
  let len := refLen blks D.M2
  { blks := blks
    terms := termsB
    sgn := sgnB
    M := D.M
    M2 := D.M2
    etaE := D.etaE
    lists := memo (D.J + 1) (fun j =>
      memo 4 (fun b => mkList blks D.M2 (aget (aget D.free j) b) (r.extract (j * len) ((j + 1) * len)) b)) }

/-- all orders have the same free nodes -/
def sameNodes (D : DataB) : Bool :=
  allUpto (fun j => allUpto (fun b =>
    (aget (aget D.free j) b).ent.map (·.1) == (aget (aget D.free 0) b).ent.map (·.1)) 4) (D.J + 1)

def checkFreesB (D : DataB) : Bool :=
  allUpto (fun j => allUpto (fun b =>
    checkFree (aget (blksB D) b) (aget (aget D.free j) b)) 4) (D.J + 1) &&
  sameNodes D && decide (0 < D.txd) && decide (D.txn < D.txd) && decide (0 < D.txn) &&
  decide (0 < D.tyd) && decide (D.tyn < D.tyd) && decide (0 < D.tyn) &&
  decide (0 < D.an) && decide (0 < D.ad) && decide (0 < D.bd) &&
  decide (D.an * D.bd < D.bn * D.ad) && decide (D.ad ≤ 4 * D.an) && decide (D.bn ≤ D.bd) && decide (100 ≤ D.M2) && decide (D.M2 ≤ 250)

/-- `F_a > 0` on `(0, lo/2048]`: the target is at least its value at the right end, and the other
part is entire -/
def checkNear (q : Quad) (pr : Prob) (D : DataB) (a lo : Nat) : Bool :=
  let E := mkEnv q pr
  let x := fJet pr E tgtZero a lo lo KT
  let r := fRem pr E tgtZero a lo lo KT
  let sa := RB.ofFrac lo 2048
  let z := piR * sa
  let g0 := g0B sa
  let v := if a = 3 then
      let gs := gSeq z g0 (nS + 1)
      g0 - gNegC (piR * D.dlo) gs 0
    else g0
  cellOk lo lo && decide (0 < lbVal x r KT + (v * rbexp (-z)).lo)

end SQC
