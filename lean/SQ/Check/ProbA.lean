import SQ.Check.Model

/-! The problem for theorem A: blocks `e`, `o`, `h`, coupling and target. -/

namespace SQC

/-- exact free data of a block: `C` and `(2n, c, d)`; rationals as `(num, den)` -/
structure FQ where
  C : Int × Nat
  ent : Array (Int × (Int × Nat) × (Int × Nat))

instance : Inhabited FQ := ⟨⟨(0, 1), #[]⟩⟩

def ofQ (p : Int × Nat) : RB := RB.ofFrac p.1 p.2

def riOfI (b : Blk) (m2 : Int) : Nat := riOf b (m2.emod (2 * b.P : Nat)).toNat

/-- position of the reference data of block `b` -/
def refOff (blks : Array Blk) (M b : Nat) : Nat :=
  sumNat (fun i => 2 * (nodeList (aget blks i) M).length) b

/-- free data followed by the reference coefficients at the positive nodes `≤ M` -/
def mkList (blks : Array Blk) (M : Nat) (free : FQ) (ref : Array Int) (b : Nat) : CList :=
  let B := aget blks b
  let nd := (nodeList B M).toArray
  let off := refOff blks M b
  { C := ofQ free.C
    ent := free.ent.map (fun e => ⟨e.1, riOfI B e.1, ofQ e.2.1, ofQ e.2.2⟩) ++
      memo nd.size (fun i =>
        let m2 := nd.getD i 0
        ⟨m2, riOf B m2, RB.exact (ref.getD (off + 2 * i) 0),
          RB.exact (ref.getD (off + 2 * i + 1) 0)⟩) }

def blksA (tn td : Nat) : Array Blk :=
  #[⟨8, #[0, 4, 8], tn, td, tn, td, 8⟩, ⟨4, #[2], tn, td, tn, td, 16⟩,
    ⟨18, #[1, 5, 9, 13, 17, 25, 29], tn, td, tn, td, 4⟩]

def termsA : Array (Array Term) :=
  #[#[⟨false, 0, 2⟩, ⟨true, 2, 2⟩, ⟨true, 0, -1⟩, ⟨true, 1, -1⟩],
    #[⟨false, 1, 2⟩, ⟨true, 2, -2⟩, ⟨true, 0, -1⟩, ⟨true, 1, -1⟩],
    #[⟨false, 2, 2⟩, ⟨true, 0, 1⟩, ⟨true, 1, -1⟩]]

def sgnA : Array Int := #[-1, -1, 1]

/-- the parameters of a certificate for theorem A -/
structure DataA where
  tn : Nat
  td : Nat
  an : Int
  ad : Nat
  M : Nat
  M2 : Nat
  etaE : Nat
  free : Array FQ

def DataA.prob (D : DataA) (ref : String) : Prob :=
  let r := parseInts ref
  let blks := blksA D.tn D.td
  { blks := blks, terms := termsA, sgn := sgnA, M := D.M, M2 := D.M2, etaE := D.etaE
    lists := #[memo 3 (fun b => mkList blks D.M2 (aget D.free b) r b)] }

/-- `2(1+α)`, `2(1-α)`, `0` -/
def ampA (an : Int) (ad : Nat) (a : Nat) : RB :=
  if a = 0 then RB.ofFrac (2 * ((ad : Int) + an)) ad
  else if a = 1 then RB.ofFrac (2 * ((ad : Int) - an)) ad
  else RB.zero

/-- `π (1 - θ)` -/
def rateA (tn td : Nat) : RB := piR * RB.ofFrac ((td : Int) - tn) td

/-- scaled Taylor coefficients of `amp · e^{-π(1-θ)s}` -/
def expoJet (amp rate : RB) (cn rn K : Nat) : Array RB :=
  let g := -(rate * RB.ofFrac rn 4096)
  iterFn (memo K (fun _ => RB.zero), amp * rbexp (-(rate * RB.ofFrac cn 4096)))
    (fun k p => (p.1.set! k p.2, (p.2 * g).divNat (k + 1))) K |>.1

def tgtA (D : DataA) : Tgt :=
  let rate := rateA D.tn D.td
  let amp a := ampA D.an D.ad a
  let dec := (9 * (D.td - D.tn) * D.M2) / (2 * D.td)
  let T := 4 * (2 * D.td / (9 * (D.td - D.tn)) + 1) + 4
  { jet := fun _ a cn rn K => expoJet (amp a) rate cn rn K
    err := fun _ _ _ _ => 0
    rem := fun a cn rn K => (aget (expoJet (amp a) rate (cn - rn) rn (K + 1)) K).absHi
    sup2 := fun a yn => 2 * (aget (expoJet (amp a) rate yn 4096 3) 2).absHi
    tail := fun a _ => (((amp a).absHi * 5 * T) >>> dec) + 1 }

/-- the free nodes are zeros `≤ 0` of `Π` and all denominators are positive -/
def checkFree (B : Blk) (f : FQ) : Bool :=
  decide (0 < f.C.2) && f.ent.all (fun e =>
    decide (e.1 ≤ 0) && decide (-1024 < e.1) &&
    B.res.contains ((e.1.emod (2 * B.P : Nat)).toNat) &&
    decide (0 < e.2.1.2) && decide (0 < e.2.2.2))

def checkFrees (D : DataA) : Bool :=
  allUpto (fun a => checkFree (aget (blksA D.tn D.td) a) (aget D.free a)) 3 &&
  decide (0 < D.td) && decide (D.tn < D.td) && decide (0 < D.tn)

end SQC
