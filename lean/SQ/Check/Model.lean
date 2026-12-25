import SQ.Check.Fix

/-!
# Parameterised checkers for the numerical certificates of SQ

Everything here is computation on balls; the meaning of each quantity is proved in `SQ/Num/`.
A *problem* consists of blocks (period, residues, dampings), the coupling of the blocks, coefficient
lists (one per parameter order and block) and a target.  Centres and radii of cells are integers
in units `2^-12`, cell end points are integers in units `2^-11`.
-/

namespace SQC

/-! ## Quadrature data: `40` nodes and weights on `[-1,1]`, integers at scale `2^240` -/

structure Quad where
  X : Array Int
  W : Array Int

def nQ : Nat := 40
def unitQ : Int := 1766847064778384329583297500742918515827483896875618958121606201292619776
def nSeq : Nat := 79

def powSeqQ (x : Int) : Array Int := iterArr unitQ (fun _ v => (v * x) >>> (240 : Nat)) nSeq

def checkQuad (q : Quad) : Bool :=
  let pw := memo nQ (fun i => powSeqQ (q.X.getD i 0))
  allUpto (fun i => decide ((q.X.getD i 0).natAbs ≤ unitQ.natAbs)) nQ &&
  decide (sumInt (fun i => ((q.W.getD i 0).natAbs : Int)) nQ * 100 ≤ 201 * unitQ) &&
  allUpto (fun k =>
    let S := sumInt (fun i => (q.W.getD i 0 * aget (aget pw i) k) >>> (240 : Nat)) nQ
    decide ((S * (k + 1 : Nat) - (if k % 2 = 0 then 2 * unitQ else 0)).natAbs ≤
      524288 * (k + 1))) 80

/-! ## Blocks -/

structure Blk where
  P : Nat
  /-- twice the residues, increasing -/
  res : Array Nat
  /-- `θ = tn/td` -/
  tn : Nat
  td : Nat
  /-- `θ' = sn/sd` -/
  sn : Nat
  sd : Nat
  /-- subintervals per frequency piece -/
  sub : Nat

instance : Inhabited Blk := ⟨⟨1, #[], 1, 1, 1, 1, 1⟩⟩

def Blk.k (b : Blk) : Nat := b.res.size

/-- the quadrature discs have radius `1/(8 fine)` -/
def Blk.fine (b : Blk) : Nat :=
  if 256 ≤ b.P * b.sub then 4 else if 128 ≤ b.P * b.sub then 2 else 1

def checkBlk (b : Blk) : Bool :=
  decide (0 < b.P) && decide (b.P ≤ 256) && decide (0 < b.k) && decide (2 * b.k < b.P) &&
  allUpto (fun i => decide (b.res.getD i 0 < 2 * b.P)) b.k &&
  allUpto (fun i => decide (i + 1 < b.k → b.res.getD i 0 < b.res.getD (i + 1) 0)) b.k &&
  decide (0 < b.td) && decide (0 < b.sd) && decide (0 < b.sn) &&
  -- `1/8 < θ < 1`
  decide (b.td < 8 * b.tn) && decide (b.tn < b.td) &&
  decide (0 < b.sub) && decide (64 ≤ b.P * b.sub) &&
  -- `θ' < θ / (θ² + τ²)` with `τ = 2k/P`
  decide (b.sn * (b.tn * b.tn * (b.P * b.P) + 4 * b.k * b.k * (b.td * b.td))
    < b.sd * (b.tn * b.td * (b.P * b.P)))

/-! ### Spectral data of a block -/

/-- `(a + bi)ⁿ`, exactly -/
def gpow (a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := gpow a b n
    (p.1 * a - p.2 * b, p.1 * b + p.2 * a)

/-- sharpen a ball around an `n`-th root of unity: one Newton step in exact integer arithmetic,
certified by `|xⁿ - 1|` -/
def refineRoot (n : Nat) (v : CB) : CB :=
  let a := v.re
  let b := v.im
  let one : Int := unit ^ n
  let p := gpow a b n
  let dr := p.1 - one
  let di := p.2
  let xr := a - (a * dr - b * di) / (n * one)
  let xi := b - (a * di + b * dr) / (n * one)
  let p' := gpow xr xi n
  let er := (p'.1 - one).natAbs + p'.2.natAbs
  if decide (0 < n) && decide (n ≤ 512) && decide (er ≤ 8 * n * (unit ^ (n - 1)).natAbs) &&
      decide ((xr - a).natAbs + (xi - b).natAbs ≤ 1099511627776) &&
      decide (v.rad ≤ 1099511627776) then ⟨xr, xi, 16⟩ else v

/-- `e^{iπm/P}` -/
def omegaP (P m : Nat) : CB := refineRoot (2 * P) (cbexp (CB.ofRB (piR * RB.ofFrac m P)).mulI)

/-! ### The sine product in high precision

The `k ≤ 64` factors of `Π` have coefficients which are roots of unity.  A product of balls loses
about `4^k`, so the coefficients are computed exactly from roots of precision `2^-315` and rounded
once at the end.  Soundness: `SQ/Num/Sine.lean`. -/

/-- bits of the high precision arithmetic -/
def hBits : Nat := 320
def unitH : Int := 2 ^ 320

/-- product of Gaussian integers -/
def gmul (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- one Newton step for `xⁿ = uⁿ` -/
def newtonH (n : Nat) (u : Int) (x : Int × Int) : Int × Int :=
  let p := gpow x.1 x.2 n
  let one : Int := u ^ n
  let dr := p.1 - one
  let di := p.2
  (x.1 - (x.1 * dr - x.2 * di) / (n * one), x.2 - (x.1 * di + x.2 * dr) / (n * one))

/-- an `n`-th root of unity at scale `unitH`, starting from a ball at scale `unit` -/
def rootH (n : Nat) (v : CB) : Int × Int :=
  newtonH n unitH (newtonH n unitH (v.re * 2 ^ 192, v.im * 2 ^ 192))

/-- certificate that `x` is within `16` units of the root enclosed by `v` -/
def rootOkH (n : Nat) (v : CB) (x : Int × Int) : Bool :=
  let p := gpow x.1 x.2 n
  decide (0 < n) && decide (n ≤ 512) &&
  decide ((p.1 - unitH ^ n).natAbs + p.2.natAbs ≤ 8 * n * (unitH ^ (n - 1)).natAbs) &&
  decide ((x.1 - v.re * 2 ^ 192).natAbs + (x.2 - v.im * 2 ^ 192).natAbs ≤ 2 ^ 232) &&
  decide (v.rad ≤ 2 ^ 40)

/-- multiply a polynomial (coefficients at any scale) by `u (-w + 2X - w̄ X²)`, `w = x/u` -/
def polyStepH (u : Int) (x : Int × Int) (p : Array (Int × Int)) : Array (Int × Int) :=
  memo (p.size + 2) (fun n =>
    let a := if n < p.size then gmul (-x.1, -x.2) (p.getD n (0, 0)) else (0, 0)
    let b := if 1 ≤ n ∧ n - 1 < p.size then gmul (2 * u, 0) (p.getD (n - 1) (0, 0)) else (0, 0)
    let c := if 2 ≤ n ∧ n - 2 < p.size then gmul (-x.1, x.2) (p.getD (n - 2) (0, 0)) else (0, 0)
    (a.1 + b.1 + c.1, a.2 + b.2 + c.2))

/-- the product of the first `j` factors, at scale `u^j` -/
def polyH (u : Int) (x : Array (Int × Int)) : Nat → Array (Int × Int)
  | 0 => #[(1, 0)]
  | j + 1 => polyStepH u (x.getD j (0, 0)) (polyH u x j)

/-- the coefficients `q_0, …, q_k` of `Π` from the table `om` of `2P`-th roots of unity -/
def sineCoeffs (om : Array CB) (P k : Nat) (res : Array Nat) : Array CB :=
  let v := memo k (fun j => aget om (res.getD j 0 % (2 * P)))
  let x := memo k (fun j => rootH (2 * P) (aget v j))
  let ok := decide (0 < k) && decide (k ≤ 64) &&
    allUpto (fun j => rootOkH (2 * P) (aget v j) (x.getD j (0, 0))) k
  let p := polyH unitH x k
  let d := hBits * k - 128
  memo (k + 1) (fun l =>
    if ok then
      let c := p.getD (k + l) (0, 0)
      ⟨c.1 >>> d, c.2 >>> d, 3⟩
    else ⟨0, 0, 2 ^ (2 * k + 130)⟩)

structure Spec where
  blk : Blk
  npt : Nat
  ntot : Nat
  /-- frequencies: quadrature points, then atoms -/
  t : Array RB
  /-- twice the quadrature weights -/
  wt : Array RB
  lam : Array CB
  z : Array CB
  /-- powers of `e^{iπt/4096}` and `e^{iπz/4096}` -/
  pt : Array (Array CB)
  pz : Array (Array CB)
  /-- powers of `e^{iπt/2}` -/
  hp : Array (Array CB)
  q : Array CB
  A : Array CB
  Bq : Array CB
  /-- `⌈∑_{l>j} |q_l|⌉` -/
  s0 : Array Nat
  /-- `⌈∑_{l≥0} |q_l|⌉` -/
  stot : Nat
  /-- upper bound for `1024 · (negative part of Im z)` on the discs -/
  neg : Array Nat

instance : Inhabited Spec :=
  ⟨⟨default, 0, 0, #[], #[], #[], #[], #[], #[], #[], #[], #[], #[], #[], 0, #[]⟩⟩

/-- midpoint of subinterval `s` is `(2s+1)/(P·sub)`, its half width `1/(P·sub)` -/
def tPt (q : Quad) (b : Blk) (r : Nat) : RB :=
  let s := r / nQ
  RB.ofFrac (((2 * s + 1 : Nat) : Int) * unitQ + q.X.getD (r % nQ) 0)
    (b.P * b.sub * unitQ.natAbs)

def wPt (q : Quad) (b : Blk) (r : Nat) : RB :=
  RB.ofFrac (2 * q.W.getD (r % nQ) 0) (b.P * b.sub * unitQ.natAbs)

/-- `t² + θ²` -/
def den2 (b : Blk) (t : RB) : RB :=
  let th := RB.ofFrac b.tn b.td
  t * t + th * th

def lamOf (b : Blk) (t : RB) : CB :=
  let w := RB.inv (den2 b t)
  CB.mk2 (RB.ofFrac b.tn b.td * w) (t * w)

def zOf (b : Blk) (t : RB) : CB :=
  let w := RB.inv (den2 b t)
  CB.mk2 (-(t * w)) (RB.ofFrac b.tn b.td * w - RB.ofFrac b.sn b.sd)

/-- `e^{iπ f/4096}` -/
def phBase (f : CB) : CB := cbexp ((CB.mulRB piR f).mulI.divNat 4096)

/-- `⌈1024 · max(0, θ' - min(u₁/(A²+u₁²), u₂/(A²+u₂²)))⌉` with `u = θ ∓ 1/8` and
`A = (2s+1)/(P·sub) + 1/8` -/
def negOf (b : Blk) (s : Nat) : Nat :=
  let D := 8 * b.fine * b.td * (b.P * b.sub)
  let a := (8 * b.fine * (2 * s + 1) + b.P * b.sub) * b.td
  let u1 := (8 * b.fine * b.tn - b.td) * (b.P * b.sub)
  let u2 := (8 * b.fine * b.tn + b.td) * (b.P * b.sub)
  let f (u : Nat) := (b.sn * (a * a + u * u) - b.sd * (u * D)) * 1024
  let g (u : Nat) := (f u + b.sd * (a * a + u * u) - 1) / (b.sd * (a * a + u * u))
  max (g u1) (g u2)

def mkSpec (q : Quad) (b : Blk) : Spec :=
  let k := b.k
  let npt := k * b.sub * nQ
  let ntot := npt + k + 1
  let t := memo ntot (fun r => if r < npt then tPt q b r else RB.ofFrac (2 * (r - npt) : Nat) b.P)
  let om := memo (2 * b.P) (omegaP b.P)
  let ql := sineCoeffs om b.P k b.res
  let lam := memo ntot (fun r => lamOf b (aget t r))
  let z := memo ntot (fun r => zOf b (aget t r))
  let ph (j ri : Nat) (l : Nat) : CB := aget om ((l * b.res.getD ri 0) % (2 * b.P))
  let Bq := memo (k * k) (fun x =>
    let j := x / k
    let ri := x % k
    sumCB (fun i => aget ql (j + 1 + i) * ph j ri (j + 1 + i)) (k - j))
  let A := memo (k * k) (fun x =>
    let j := x / k
    let ri := x % k
    sumCB (fun i => CB.mulRB (RB.ofFrac (2 * (j + 1 + i) : Nat) b.P)
      (aget ql (j + 1 + i) * ph j ri (j + 1 + i))) (k - j))
  let absq := memo (k + 1) (fun l => (aget ql l).nrm + (aget ql l).rad)
  { blk := b
    npt := npt
    ntot := ntot
    t := t
    wt := memo npt (wPt q b)
    lam := lam
    z := z
    pt := memo ntot (fun r => sqTab (phBase (CB.ofRB (aget t r))) 20)
    pz := memo ntot (fun r => sqTab (phBase (aget z r)) 20)
    hp := memo npt (fun r => sqTab (cbexp ((CB.ofRB (piR * aget t r)).mulI.divNat 2)) 10)
    q := ql
    A := A
    Bq := Bq
    s0 := memo k (fun j => sumNat (fun i => aget absq (j + 1 + i)) (k - j) >>> (128 : Nat) + 1)
    stot := sumNat (aget absq) (k + 1) >>> (128 : Nat) + 1
    neg := memo (k * b.sub) (negOf b) }

/-! ## Coefficient lists and their spectral masses -/

/-- coefficients `(c, d)` at the zero `m2/2`, whose residue has index `ri` -/
structure Ent where
  m2 : Int
  ri : Nat
  c : RB
  d : RB

instance : Inhabited Ent := ⟨⟨0, 0, RB.zero, RB.zero⟩⟩

structure CList where
  C : RB
  ent : Array Ent

instance : Inhabited CList := ⟨⟨RB.zero, #[]⟩⟩

/-- `e^{-iπ t m}` from the powers of `e^{iπt/2}` -/
def nodePhase (tab : Array CB) (m2 : Int) : CB :=
  match m2 with
  | Int.ofNat n => (powBits tab 10 0 n).conj
  | Int.negSucc n => powBits tab 10 0 (n + 1)

structure Ent' where
  m2 : Int
  ri : Nat
  /-- `-π² c` -/
  cc : RB
  /-- `π d` -/
  dd : RB

instance : Inhabited Ent' := ⟨⟨0, 0, RB.zero, RB.zero⟩⟩

def prepEnt (e : Ent) : Ent' := ⟨e.m2, e.ri, -(piR * piR * e.c), piR * e.d⟩

def densAt (S : Spec) (es : Array Ent') (r : Nat) : CB :=
  let j := r / nQ / S.blk.sub
  let k := S.blk.k
  let t := aget S.t r
  let X := memo k (fun ri => aget S.A (j * k + ri) - CB.mulRB t (aget S.Bq (j * k + ri)))
  let tab := aget S.hp r
  es.foldl (fun acc e =>
    acc + nodePhase tab e.m2 *
      (CB.mulRB e.cc (aget X e.ri) + (CB.mulRB e.dd (aget S.Bq (j * k + e.ri))).mulI)) CB.zero

def massOf (S : Spec) (L : CList) : Array CB :=
  let es := L.ent.map prepEnt
  memo S.ntot (fun r =>
    if r < S.npt then CB.mulRB (aget S.wt r) (densAt S es r)
    else
      let l := r - S.npt
      CB.mulRB (if l = 0 then L.C else L.C.mulInt 2) (aget S.q l))

/-! ## Jets of exponential sums -/

/-- add `Re (v g^i / i!)` to the entries `k, k+1, …` of `acc` -/
def jetAdd (g : CB) : Nat → Nat → CB → Array RB → Array RB
  | 0, _, _, acc => acc
  | n + 1, k, v, acc =>
    jetAdd g n (k + 1) ((v * g).divNat (k + 1)) (acc.modify k (fun a => a + v.reB))

def zeroJet (K : Nat) : Array RB := memo K (fun _ => RB.zero)

/-- `Re ∑_{r ≥ start} μ_r w_r (iπ f_r ρ)^k / k! e^{iπ f_r c}` with `c = cn/4096`, `ρ = rn/4096`,
`(f, w) = (t, 1)` or `(z, λ)` -/
def expJet (S : Spec) (mu : Array CB) (dual : Bool) (start cn rn K : Nat) : Array RB :=
  let prho := piR * RB.ofFrac rn 4096
  Nat.fold (S.ntot - start) (fun i _ acc =>
    let r := start + i
    let v := if dual then aget mu r * aget S.lam r * powBits (aget S.pz r) 20 0 cn
      else aget mu r * powBits (aget S.pt r) 20 0 cn
    let f := if dual then aget S.z r else CB.ofRB (aget S.t r)
    jetAdd (CB.mulRB prho f).mulI K 0 v acc) (zeroJet K)

/-! ## Jets of several exponential sums with the same points

The values `w_k(r) = base_r g_r^k / k!` do not depend on the masses, so they are computed once; the
sums `∑_r Re (mu_r w_k(r))` are then accumulated exactly, with one common error bound. -/

/-- `w_k(r)`, `k < K` -/
def jetPow (S : Spec) (dual : Bool) (cn rn K : Nat) : Array (Array CB) :=
  let prho := piR * RB.ofFrac rn 4096
  memo S.ntot (fun r =>
    let v := if dual then aget S.lam r * powBits (aget S.pz r) 20 0 cn
      else powBits (aget S.pt r) 20 0 cn
    let f := if dual then aget S.z r else CB.ofRB (aget S.t r)
    let g := (CB.mulRB prho f).mulI
    iterArr v (fun k a => (a * g).divNat (k + 1)) (K - 1))

/-- the jets of the sums with the masses `mus j` -/
def expJets (S : Spec) (mus : Array (Array CB)) (dual : Bool) (cn rn K : Nat) :
    Array (Array RB) :=
  let W := jetPow S dual cn rn K
  let N := S.ntot
  let rmax := memo K (fun k => maxNat (fun r => (aget (aget W r) k).rad) N)
  let vmax := memo K (fun k => maxNat (fun r => (aget (aget W r) k).nrm) N)
  memo mus.size (fun j =>
    let mu := aget mus j
    let mn := sumNat (fun r => (aget mu r).nrm + (aget mu r).rad) N
    let mr := sumNat (fun r => (aget mu r).rad) N
    memo K (fun k =>
      let s := sumInt (fun r =>
        (aget mu r).re * (aget (aget W r) k).re - (aget mu r).im * (aget (aget W r) k).im) N
      ⟨shr s, ((mn * aget rmax k + mr * aget vmax k) >>> (128 : Nat)) + 2⟩))

/-! ## Error bounds (all in units `2^-128`) -/

def Blk.wsup (b : Blk) (dual : Bool) : Nat :=
  if dual then (8 * b.td) / (8 * b.tn - b.td) + 1 else 1

/-- bound for the frequency on the discs -/
def Blk.zsup (b : Blk) (dual : Bool) : Nat :=
  if dual then (8 * b.td) / (8 * b.tn - b.td) + b.sn / b.sd + 2 else 2

/-- bounds for the weight and the frequency on the real segment `[0, τ]` -/
def Blk.wr (b : Blk) (dual : Bool) : Nat := if dual then b.td / b.tn + 1 else 1
def Blk.zr (b : Blk) (dual : Bool) : Nat := if dual then b.td / b.tn + b.sn / b.sd + 2 else 1

/-- `G_s` for the quadrature error of a list; a node `m` contributes `e^{π |m| / (8 fine)}` -/
def gOf (S : Spec) (L : CList) : Array Nat :=
  memo (S.blk.k * S.blk.sub) (fun s =>
    let s0 := aget S.s0 (s / S.blk.sub)
    L.ent.foldl (fun acc e =>
      acc + (e.c.absHi * (60 * s0) + e.d.absHi * (8 * s0)) <<<
        ((5 * e.m2.natAbs + 16 * S.blk.fine - 1) / (16 * S.blk.fine))) 0)

def qErr (S : Spec) (G : Array Nat) (dual : Bool) (cn rn : Nat) : Nat :=
  let w := S.blk.wsup dual
  let n := S.blk.k * S.blk.sub
  if dual then
    let Z := S.blk.zsup true
    sumNat (fun s =>
      let e := (5 * cn * aget S.neg s) / 4194304 + (5 * rn * Z) / 4096 + 2
      (((aget G s) <<< e) * w) >>> (215 : Nat) + 1) n
  else
    let e := (5 * (cn + 16 * rn)) / 32768 + 1
    sumNat (fun s => (((aget G s) <<< e) * w) >>> (215 : Nat) + 1) n

/-- mass bounds for the atoms: `(|A₂|, |A₁|, |A₀|)` -/
def Spec.m2 (S : Spec) : Nat := 20 * S.stot
def Spec.m1 (S : Spec) : Nat := 8 * S.stot
def Spec.m0 (S : Spec) : Nat := 2 * S.stot

/-- total mass of a list (units) -/
def massBound (S : Spec) (L : CList) : Nat :=
  L.ent.foldl (fun acc e => acc + e.c.absHi * S.m2 + e.d.absHi * S.m1) (L.C.absHi * S.m0)

/-- `(22/7 · Z ρ)^K / K!` in units, rounded up -/
def powFac (Z rn K : Nat) : Nat :=
  Nat.fold K (fun i _ p => (p * (22 * Z * rn)) / (7 * 4096 * (i + 1)) + 1) unit.natAbs

/-- error of the `i`-th scaled Taylor coefficient from the distance `2^-etaE` to the exact
solution -/
def corrErr (S : Spec) (dual : Bool) (etaE rn i : Nat) : Nat :=
  ((28 * S.stot * S.blk.wr dual * powFac (S.blk.zr dual) rn i) >>> etaE) + 1

/-- `⌊q y⌋` for the binary decay rate `q ≤ π (θ/(θ²+τ²) - θ') / log 2` of the dual kernel and
`y = yn/4096` -/
def decayExp (b : Blk) (dual : Bool) (yn : Nat) : Nat :=
  if dual then
    let D := b.tn * b.tn * (b.P * b.P) + 4 * b.k * b.k * (b.td * b.td)
    let N := b.sd * (b.tn * b.td * (b.P * b.P)) - b.sn * D
    (9 * N * yn) / (2 * b.sd * D * 4096)
  else 0

/-- `sup |F_K| ρ^K` for a term with total mass `mass`, on `y ≥ yn/4096` -/
def termRem (S : Spec) (mass : Nat) (dual : Bool) (etaE yn rn K : Nat) : Nat :=
  let m := mass + ((S.m2 + S.m1) <<< (128 - etaE))
  ((m * S.blk.wr dual * powFac (S.blk.zr dual) rn K) >>> (128 : Nat)) >>>
    (decayExp S.blk dual yn) + 1

/-! ## Problems -/

structure Term where
  dual : Bool
  b : Nat
  /-- twice the coefficient -/
  c2 : Int

instance : Inhabited Term := ⟨⟨false, 0, 0⟩⟩

structure Prob where
  blks : Array Blk
  /-- `H_a = ∑ terms`, the first one being `p_a` itself -/
  terms : Array (Array Term)
  /-- `F_a = sgn_a (H_a - t_a)` -/
  sgn : Array Int
  /-- node cut-off of the finite block -/
  M : Nat
  /-- the reference coefficients live on the nodes `≤ M2`; the residual is computed up to `M2`
  and bounded beyond it -/
  M2 : Nat
  /-- the exact solution is within `2^-etaE` of the reference -/
  etaE : Nat
  /-- coefficient lists: parameter order, block -/
  lists : Array (Array CList)

structure Tgt where
  /-- scaled Taylor coefficients of the target: order, block, `cn`, `rn`, `K` -/
  jet : Nat → Nat → Nat → Nat → Nat → Array RB
  /-- error of these (parameter remainder): block, `cn`, `rn`, `K` -/
  err : Nat → Nat → Nat → Nat → Nat
  /-- `sup |t^{(K)}/K!| ρ^K` over the cell -/
  rem : Nat → Nat → Nat → Nat → Nat
  /-- `sup |t''|` on `s ≥ yn/4096` -/
  sup2 : Nat → Nat → Nat
  /-- `∑_{n > M} |t(n)| + |t'(n)|` -/
  tail : Nat → Nat → Nat

structure Env where
  specs : Array Spec
  mu : Array (Array (Array CB))
  G : Array (Array (Array Nat))
  mb : Array (Array Nat)

def mkSpecs (q : Quad) (blks : Array Blk) : Array Spec := blks.map (mkSpec q)

/-- validity of the divisions used by the spectral data -/
def checkSpec (q : Quad) (b : Blk) : Bool :=
  let S := mkSpec q b
  checkBlk b && allUpto (fun r => (den2 b (aget S.t r)).pos) S.ntot

def mkEnv (q : Quad) (pr : Prob) : Env :=
  let specs := mkSpecs q pr.blks
  let n := pr.blks.size
  let J := pr.lists.size
  let L (j b : Nat) := aget (aget pr.lists j) b
  { specs := specs
    mu := memo J (fun j => memo n (fun b => massOf (aget specs b) (L j b)))
    G := memo J (fun j => memo n (fun b => gOf (aget specs b) (L j b)))
    mb := memo J (fun j => memo n (fun b => massBound (aget specs b) (L j b))) }

def addJet (a c : Array RB) (K : Nat) : Array RB := memo K (fun i => aget a i + aget c i)

/-- jets of `H_a - t_a` for all parameter orders, reference coefficients, including quadrature
errors -/
def ordJets (pr : Prob) (E : Env) (T : Tgt) (a cn rn K : Nat) : Array (Array RB) :=
  let J := pr.lists.size
  let hs := (aget pr.terms a).map (fun tm =>
    (tm, expJets (aget E.specs tm.b) (memo J (fun j => aget (aget E.mu j) tm.b)) tm.dual cn rn K))
  memo J (fun j =>
    let H := hs.foldl (fun acc x =>
      let S := aget E.specs x.1.b
      let h := aget x.2 j
      let e := qErr S (aget (aget E.G j) x.1.b) x.1.dual cn rn
      memo K (fun i => aget acc i + ((RB.mulInt x.1.c2 ((aget h i).widen e)).divNat 2))) (zeroJet K)
    let t := T.jet j a cn rn K
    memo K (fun i => aget H i - aget t i))

/-- error of a jet coefficient of `H_a` from the correction of the solution -/
def corrJet (pr : Prob) (E : Env) (a rn i : Nat) : Nat :=
  (aget pr.terms a).foldl (fun acc tm =>
    acc + tm.c2.natAbs * corrErr (aget E.specs tm.b) tm.dual pr.etaE rn i) 0

/-- jet of `F_a` over all parameter values -/
def fJet (pr : Prob) (E : Env) (T : Tgt) (a cn rn K : Nat) : Array RB :=
  let J := pr.lists.size
  let f := ordJets pr E T a cn rn K
  let e := T.err a cn rn K
  memo K (fun i =>
    let base := aget (aget f 0) i
    let other := sumNat (fun j => (aget (aget f (j + 1)) i).absHi) (J - 1)
    (RB.mulInt (pr.sgn.getD a 1) base).widen (other + (corrJet pr E a rn i + e)))

def fRem (pr : Prob) (E : Env) (T : Tgt) (a cn rn K : Nat) : Nat :=
  (aget pr.terms a).foldl (fun acc tm =>
    let S := aget E.specs tm.b
    let mass := sumNat (fun j => aget (aget E.mb j) tm.b) pr.lists.size
    acc + tm.c2.natAbs * termRem S mass tm.dual pr.etaE (cn - rn) rn K) (T.rem a cn rn K)

/-! ## Cells -/

def KT : Nat := 24

def cellOk (cn rn : Nat) : Bool :=
  decide (0 < rn) && decide (rn ≤ cn) && decide (rn ≤ 4096) && decide (cn + rn ≤ 1048575)

/-- `a₀ - ∑_{k ≥ 1} |a_k| - B` -/
def lbVal (a : Array RB) (B K : Nat) : Int :=
  (aget a 0).lo - (sumNat (fun k => (aget a (k + 1)).absHi) (K - 1) : Int) - B

/-- `a₂ - ∑_{k ≥ 3} |a_k| - B` -/
def lbNode (a : Array RB) (B K : Nat) : Int :=
  (aget a 2).lo - (sumNat (fun k => (aget a (k + 3)).absHi) (K - 3) : Int) - B

abbrev Jf := Nat → Nat → Array RB × Nat

def valCheck (f : Jf) (cn rn : Nat) : Bool :=
  cellOk cn rn &&
  (let x := f cn rn
   decide (0 < lbVal x.1 x.2 KT))

def nodeCheck (f : Jf) (cn rn : Nat) : Bool :=
  cellOk cn rn &&
  (let x := f cn rn
   decide (0 < lbNode x.1 x.2 KT))

/-- `F > 0` on `[lo, hi]` (units `2^-11`), adaptive bisection.  Long cells are split first. -/
def checkReg (f : Jf) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fu + 1, lo, hi =>
    (decide (hi - lo ≤ 1024) && valCheck f (lo + hi) (hi - lo)) ||
    (decide (lo + 1 < hi) && checkReg f fu lo ((lo + hi) / 2) && checkReg f fu ((lo + hi) / 2) hi)

/-- radius (units `2^-12`) of the node cell around `m2/2`; `0` if none works -/
def nodeRad (f : Jf) (m2 : Nat) : Nat :=
  if nodeCheck f (2048 * m2) 1024 then 1024
  else if nodeCheck f (2048 * m2) 512 then 512
  else if nodeCheck f (2048 * m2) 256 then 256
  else if nodeCheck f (2048 * m2) 128 then 128
  else if nodeCheck f (2048 * m2) 32 then 32
  else 0

/-- positivity from `prev` to `stop` (units `2^-11`), with node cells at the listed `m2` -/
def checkCover (f : Jf) : Nat → List Nat → Nat → Bool
  | prev, [], stop => checkReg f 40 prev stop
  | prev, m2 :: rest, stop =>
    let r := nodeRad f m2
    decide (0 < r) && checkReg f 40 prev (1024 * m2 - r / 2) &&
      checkCover f (1024 * m2 + r / 2) rest stop

def jfOf (pr : Prob) (E : Env) (T : Tgt) (a : Nat) : Jf :=
  fun cn rn => (fJet pr E T a cn rn KT, fRem pr E T a cn rn KT)

/-- the values `2n` of the positive nodes `n ≤ M` of a block, increasing -/
def nodeList (b : Blk) (M : Nat) : List Nat :=
  (List.range (2 * M)).filterMap (fun i =>
    if b.res.contains ((i + 1) % (2 * b.P)) then some (i + 1) else none)

/-- cells of block `a`: from `lo` to `stop` (units `2^-11`) through the nodes `n` with
`lo < n < stop` -/
def checkCells (q : Quad) (pr : Prob) (T : Tgt) (a lo stop : Nat) : Bool :=
  let E := mkEnv q pr
  let nodes := (nodeList (aget pr.blks a) pr.M).filter
    (fun m2 => decide (lo + 512 ≤ 1024 * m2) && decide (1024 * m2 + 512 ≤ stop))
  checkCover (jfOf pr E T a) lo nodes stop

/-! ## Sine product barrier `Π(s) ≥ κ (s - m)²` -/

/-- jet of `Π` (atoms only) minus `κ (s-m)²`; `κ = kn/kd`, `m = m4/4` -/
def barJet (S : Spec) (mu : Array CB) (kn kd m4 cn rn : Nat) : Array RB × Nat :=
  let h := expJet S mu false S.npt cn rn KT
  let kap := RB.ofFrac kn kd
  let u := RB.ofFrac ((cn : Int) - 1024 * m4) 4096
  let rho := RB.ofFrac rn 4096
  let g := memo KT (fun i =>
    if i = 0 then aget h 0 - kap * (u * u)
    else if i = 1 then aget h 1 - kap * ((u * rho).mulInt 2)
    else if i = 2 then aget h 2 - kap * (rho * rho)
    else aget h i)
  (g, ((S.m0 * unit.natAbs * powFac 1 rn KT) >>> (128 : Nat)) + 1)

/-- window end points around the zeros of one period, in units `1/4` -/
def Blk.winLo0 (b : Blk) : Nat := b.res.getD 0 0 + b.res.getD (b.k - 1) 0 + 2 * b.P
def Blk.winHi (b : Blk) (j : Nat) : Nat :=
  if j + 1 < b.k then b.res.getD j 0 + b.res.getD (j + 1) 0 + 4 * b.P else b.winLo0 + 4 * b.P
def Blk.winLo (b : Blk) (j : Nat) : Nat := if j = 0 then b.winLo0 else b.winHi (j - 1)

/-- bound for the distance to the zero of a window -/
def Blk.hgap (b : Blk) : Nat :=
  (iterFn 0 (fun j g =>
    let c := 2 * (b.res.getD j 0 + 2 * b.P)
    max g (max (c - b.winLo j) (b.winHi j - c))) b.k + 3) / 4

/-- barrier around the zeros of one period; all end points are integers in units `1/4` -/
def checkBarrier (q : Quad) (b : Blk) (kn kd : Nat) : Bool :=
  let S := mkSpec q b
  let mu := massOf S ⟨RB.ofInt 1, #[]⟩
  let k := b.k
  let r2 (i : Nat) := b.res.getD i 0
  let lo := b.winLo
  let hi := b.winHi
  let G := b.hgap
  allUpto (fun j =>
    let m2 := r2 j + 2 * b.P
    let f : Jf := barJet S mu kn kd (2 * m2)
    decide (lo j + 1 ≤ 2 * m2) && decide (2 * m2 + 1 ≤ hi j) &&
    decide (2 * m2 ≤ lo j + 4 * G) && decide (hi j ≤ 2 * m2 + 4 * G) &&
    nodeCheck f (2048 * m2) 256 &&
    checkReg f 30 (512 * lo j) (1024 * m2 - 128) &&
    checkReg f 30 (1024 * m2 + 128) (512 * hi j)) k

/-! ## Tail -/

/-- adds the term of one entry with `2n ≤ 2 nlow` to `(R(u₀), R'(box), denominators positive)` -/
def rStep (nlow : Nat) (u0 box : RB) (acc : RB × RB × Bool) (e : Ent) : RB × RB × Bool :=
  if e.m2 ≤ 2 * (nlow : Int) then
    let n := RB.ofFrac e.m2 2
    let w0 := RB.ofInt 1 - n * u0
    let w1 := RB.ofInt 1 - n * box
    let p0 := RB.inv w0
    let p1 := RB.inv w1
    let z := u0 * p0
    (acc.1 + e.c * (z * z) + e.d * z,
      acc.2.1 + RB.mulInt 2 (e.c * (box * (p1 * p1 * p1))) + e.d * (p1 * p1),
      acc.2.2 && w0.pos && w1.pos)
  else acc

/-- `σ R(u)` for `u = v / (S · 2^20)`, with derivative bound over `[v - h, v + h]` -/
def rPiece (pr : Prob) (a Sstar nlow : Nat) (rmin : RB) (vlo vhi : Nat) : Bool :=
  let den := Sstar * 1048576
  let u0 := RB.ofFrac ((vlo + vhi : Nat) : Int) (2 * den)
  let h := RB.ofFrac ((vhi - vlo : Nat) : Int) (2 * den)
  let box : RB := ⟨u0.mid, u0.rad + h.absHi⟩
  let J := pr.lists.size
  let vals := memo J (fun j =>
    let L := aget (aget pr.lists j) a
    L.ent.foldl (rStep nlow u0 box) (L.C, RB.zero, true))
  let base := aget vals 0
  let sg := pr.sgn.getD a 1
  let other := sumNat (fun j =>
    let x := aget vals (j + 1)
    x.1.absHi + (x.2.1 * h).absHi) (J - 1)
  allUpto (fun j => (aget vals j).2.2) J &&
  decide ((rmin.hi : Int) ≤ (RB.mulInt sg base.1).lo - (base.2.1 * h).absHi - other)

def rCheck (pr : Prob) (a Sstar nlow : Nat) (rmin : RB) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fu + 1, lo, hi =>
    rPiece pr a Sstar nlow rmin lo hi ||
    (decide (lo + 1 < hi) && rCheck pr a Sstar nlow rmin fu lo ((lo + hi) / 2) &&
      rCheck pr a Sstar nlow rmin fu ((lo + hi) / 2) hi)

def highList (L : CList) (nlow : Nat) : CList :=
  ⟨RB.zero, L.ent.filter (fun e => decide (2 * (nlow : Int) < e.m2))⟩

/-- bound for `|Z''|` on `s ≥ yn/4096` -/
def z2Bound (q : Quad) (pr : Prob) (T : Tgt) (a nlow yn : Nat) : Nat :=
  let specs := mkSpecs q pr.blks
  let J := pr.lists.size
  (aget pr.terms a).foldl (fun acc tm =>
    let S := aget specs tm.b
    let mass := sumNat (fun j =>
      let L := aget (aget pr.lists j) tm.b
      massBound S (if tm.dual then L else highList L nlow)) J
    -- `|F''| = 2 |jet₂|`, and `termRem` with `rn = 4096`, `K = 2` bounds `|jet₂|`
    acc + tm.c2.natAbs * termRem S mass tm.dual pr.etaE yn 4096 2) (T.sup2 a yn)

/-- `F_a ≥ (κ Rmin - Z₂)(s-m)²` for `s ≥ Sstar` -/
def checkTail (q : Quad) (pr : Prob) (T : Tgt) (a Sstar nlow kn kd rn rd : Nat) : Bool :=
  let b := aget pr.blks a
  let rmin := RB.ofFrac rn rd
  -- the zero near `s ≥ Sstar` is `≥ Sstar - hgap`
  let yn := (Sstar - b.hgap) * 4096
  decide (nlow + b.hgap < Sstar) && decide (0 < kd) && decide (0 < rd) && decide (0 < kn) &&
  decide (0 < rn) && decide (0 < pr.lists.size) &&
  rCheck pr a Sstar nlow rmin 40 0 1048576 &&
  decide ((z2Bound q pr T a nlow yn : Int) < (RB.ofFrac kn kd * rmin).lo)

/-! ## Finite block and residual -/

def riOf (b : Blk) (m2 : Nat) : Nat := b.res.toList.findIdx (fun v => v == m2 % (2 * b.P))

/-- `(1/ω, γ, ⌈(1+|γ|)/ω⌉, ω > 0)` for every residue -/
def omegaData (S : Spec) : Array (RB × RB × Nat × Bool) :=
  let mu := massOf S ⟨RB.ofInt 1, #[]⟩
  memo S.blk.k (fun ri =>
    let v := S.blk.res.getD ri 0
    let h := expJet S mu false S.npt (2048 * v) 4096 4
    let om := aget h 2
    let iv := RB.inv om
    let ga := aget h 3 * iv
    (iv, ga, (unit.natAbs + ga.absHi) / om.lo.toNat + 1, om.pos))

/-- the coordinates of the finite block: `(block, 2n, c or d)` -/
def coords (blks : Array Blk) (M : Nat) : List (Nat × Nat × Bool) :=
  (List.range blks.size).flatMap (fun a =>
    (nodeList (aget blks a) M).flatMap (fun m2 => [(a, m2, false), (a, m2, true)]))

structure Col where
  b : Nat
  gv : Array CB
  G : Array Nat

instance : Inhabited Col := ⟨⟨0, #[], #[]⟩⟩

def unitList (b : Blk) (m2 : Nat) (β : Bool) : CList :=
  ⟨RB.zero, #[⟨m2, riOf b m2, if β then RB.zero else RB.ofInt 1,
    if β then RB.ofInt 1 else RB.zero⟩]⟩

def mkCol (blks : Array Blk) (specs : Array Spec) (x : Nat × Nat × Bool) : Col :=
  let S := aget specs x.1
  let L := unitList (aget blks x.1) x.2.1 x.2.2
  { b := x.1, gv := memo S.npt (fun r => CB.mulRB (aget S.wt r) (densAt S (L.ent.map prepEnt) r))
    G := gOf S L }

/-- `(∑ |re| + |im|, max rad)` -/
def rowStat (f : Array CB) : Nat × Nat :=
  (sumNat (fun p => (aget f p).nrm) f.size, maxNat (fun p => (aget f p).rad) f.size)

def dotRe (a b : Array CB) (N : Nat) : Int :=
  sumInt (fun i => (aget a i).re * (aget b i).re - (aget a i).im * (aget b i).im) N

def dotBall (a b : Array CB) (sa sb : Nat × Nat) (N : Nat) : RB :=
  ⟨shr (dotRe a b N), ((sa.1 * sb.2 + sb.1 * sa.2 + N * sa.2 * sb.2) >>> (128 : Nat)) + 2⟩

/-- coefficient `2 C_ab` of the dual term `b` in row `a` -/
def coefOf (ts : Array Term) (b : Nat) : Int :=
  ts.foldl (fun acc tm => if tm.dual && tm.b == b then tm.c2 else acc) 0

/-- the values of the basis functions of block `b` at `n = m2/2`: `γ = false` value,
`γ = true` derivative -/
def kvAt (S : Spec) (cn : Nat) (γ : Bool) : Array CB :=
  memo S.npt (fun r =>
    let v := aget S.lam r * powBits (aget S.pz r) 20 0 cn
    if γ then (v * CB.mulRB piR (aget S.z r)).mulI else v)

/-- the matrix row of the coordinate `(a, m2, γ)`, entries at scale `2^-40` -/
def rowAt (pr : Prob) (specs : Array Spec) (om : Array (Array (RB × RB × Nat × Bool)))
    (cols : Array Col) (idx : Nat) (x : Nat × Nat × Bool) : Array RB :=
  let a := x.1
  let m2 := x.2.1
  let γ := x.2.2
  let cn := 2048 * m2
  let kv0 := memo specs.size (fun b => kvAt (aget specs b) cn false)
  let kv1 := memo specs.size (fun b => if γ then kvAt (aget specs b) cn true else #[])
  let st0 := kv0.map rowStat
  let st1 := kv1.map rowStat
  let o := (aget om a).getD (riOf (aget pr.blks a) m2) (RB.zero, RB.zero, 0, false)
  memo cols.size (fun j =>
    let col := aget cols j
    let S := aget specs col.b
    let e := qErr S col.G true cn 4096
    let sg := rowStat col.gv
    let c2 := coefOf (aget pr.terms a) col.b
    let r0 := RB.mulInt c2 ((dotBall (kv0.getD col.b #[]) col.gv (st0.getD col.b (0, 0)) sg
      S.npt).widen e)
    let v := if γ then
        let r1 := RB.mulInt c2 ((dotBall (kv1.getD col.b #[]) col.gv (st1.getD col.b (0, 0)) sg
          S.npt).widen e)
        ((r1 - o.2.1 * r0) * o.1).divNat 2
      else (r0 * o.1).divNat 2
    let w : RB := ⟨v.mid >>> (88 : Nat), (v.rad >>> (88 : Nat)) + 2⟩
    if j = idx then w + ⟨1099511627776, 0⟩ else w)

/-- the matrix `I + C·S` of the finite block -/
def mkMatrix (q : Quad) (pr : Prob) : Array (Array RB) :=
  let specs := mkSpecs q pr.blks
  let om := specs.map omegaData
  let cs := (coords pr.blks pr.M).toArray
  let cols := cs.map (mkCol pr.blks specs)
  memo cs.size (fun i => rowAt pr specs om cols i (cs.getD i (0, 0, false)))

/-- `R` approximates the inverse (scale `2^-30`), `R` given by rows.  Then `‖M⁻¹‖₁ ≤ 2 lamB`. -/
def checkInv (N lamB : Nat) (R : Array (Array Int)) (M : Array (Array RB)) : Bool :=
  let colAbs := memo N (fun k => sumNat (fun i => ((R.getD i #[]).getD k 0).natAbs) N)
  allUpto (fun k => decide (aget colAbs k ≤ lamB * 1073741824)) N &&
  allUpto (fun j =>
    let mid := memo N (fun k => ((M.getD k #[]).getD j RB.zero).mid)
    let rad := sumNat (fun k => aget colAbs k * ((M.getD k #[]).getD j RB.zero).rad) N
    let dev := sumNat (fun i =>
      let row := R.getD i #[]
      let s := Nat.fold N (fun k _ acc => acc + row.getD k 0 * aget mid k) 0
      ((if i = j then 1180591620717411303424 else 0) - s).natAbs) N
    decide (dev + rad ≤ 590295810358705651712)) N

def parseInts (s : String) : Array Int :=
  ((s.splitOn " ").filterMap (fun t => t.trimAscii.toString.toInt?)).toArray

def parseRows (s : String) (N : Nat) : Array (Array Int) :=
  let a := parseInts s
  memo N (fun i => a.extract (N * i) (N * i + N))

def checkBlock (q : Quad) (pr : Prob) (lamB : Nat) (inv : String) : Bool :=
  let N := (coords pr.blks pr.M).length
  let om := (mkSpecs q pr.blks).map omegaData
  decide (pr.M ≤ 250) && om.all (fun o => o.all (fun x => x.2.2.2)) &&
  checkInv N lamB (parseRows inv N) (mkMatrix q pr)

/-- `4⌈1/q⌉ + 4 ≥ ∑_{h ≥ 0} 2^{-qh/2}` for the rate `q` of `decayExp` -/
def Blk.tsum (b : Blk) : Nat :=
  let D := b.tn * b.tn * (b.P * b.P) + 4 * b.k * b.k * (b.td * b.td)
  let N := b.sd * (b.tn * b.td * (b.P * b.P)) - b.sn * D
  4 * ((2 * b.sd * D) / (9 * N) + 1) + 4

/-- `⌈(1+|γ|)/ω⌉` over the residues -/
def wMax (o : Array (RB × RB × Nat × Bool)) : Nat := o.foldl (fun m x => max m x.2.2.1) 0

/-- jet of the dual terms minus the target, parameter order `j` -/
def ordDual (pr : Prob) (E : Env) (T : Tgt) (j a cn rn K : Nat) : Array RB :=
  let H := (aget pr.terms a).foldl (fun acc tm =>
    if tm.dual then
      let S := aget E.specs tm.b
      let h := expJet S (aget (aget E.mu j) tm.b) tm.dual 0 cn rn K
      let e := qErr S (aget (aget E.G j) tm.b) tm.dual cn rn
      memo K (fun i => aget acc i + ((RB.mulInt tm.c2 ((aget h i).widen e)).divNat 2))
    else acc) (zeroJet K)
  let t := T.jet j a cn rn K
  memo K (fun i => aget H i - aget t i)

/-- residual at the nodes: `(∑_{nodes ≤ M}, ∑_{M < nodes ≤ M2})` of `|jet of (H(x̃) - t)|`
(units); at a positive node the direct part of the jet is exactly the reference coefficient -/
def resFinE (pr : Prob) (E : Env) (T : Tgt) (a : Nat) : Nat × Nat :=
  let o := omegaData (aget E.specs a)
  let b := aget pr.blks a
  let J := pr.lists.size
  let n1 := (nodeList b pr.M).length
  let nd := (nodeList b pr.M2).toArray
  Nat.fold nd.size (fun i _ acc =>
    let m2 := nd.getD i 0
    let cn := 2048 * m2
    let x := o.getD (riOf b m2) (RB.zero, RB.zero, 0, false)
    let terr := T.err a cn 128 2
    let v := sumNat (fun j =>
      -- radius `1/32` keeps the quadrature error small; the derivative is scaled back
      let h := ordDual pr E T j a cn 128 2
      let L := aget (aget pr.lists j) a
      let e := aget L.ent (L.ent.size - nd.size + i)
      let r0 := e.c + aget h 0 * x.1
      let r1 := e.d + (RB.mulInt 32 (aget h 1) - x.2.1 * aget h 0) * x.1
      r0.absHi + r1.absHi) J + 64 * terr * x.2.2.1
    if i < n1 then (acc.1 + v, acc.2) else (acc.1, acc.2 + v)) (0, 0)

def resFin (q : Quad) (pr : Prob) (T : Tgt) (a : Nat) : Nat × Nat := resFinE pr (mkEnv q pr) T a

/-- `(κ, δ, ρ_T)` contributions of block `a`: `κ` and `δ` are integers, `ρ_T` is in units -/
def tailDataE (pr : Prob) (E : Env) (T : Tgt) (a : Nat) : Nat × Nat × Nat :=
  let W := wMax (omegaData (aget E.specs a))
  let J := pr.lists.size
  let s := (aget pr.terms a).foldl (fun acc tm =>
    if tm.dual then
      let S := aget E.specs tm.b
      let f := tm.c2.natAbs * S.blk.wr true * (1 + 4 * S.blk.zr true) * S.blk.tsum
      let qM := decayExp S.blk true (4096 * pr.M)
      let qM2 := decayExp S.blk true (4096 * pr.M2)
      let kap := f * (S.m2 + S.m1)
      let mass := sumNat (fun j => aget (aget E.mb j) tm.b) J
      (acc.1 + kap, acc.2.1 + (kap * unit.natAbs) >>> qM + 1,
        acc.2.2 + (f * mass) >>> qM2 + 1)
    else acc) (0, 0, 0)
  (W * s.1, W * s.2.1, W * (s.2.2 + T.tail a pr.M2))

def tailData (q : Quad) (pr : Prob) (T : Tgt) (a : Nat) : Nat × Nat × Nat :=
  tailDataE pr (mkEnv q pr) T a

/-- the residual data of all blocks give `‖x - x̃‖ ≤ 2^-etaE` and bijectivity.
`fin a` and `tl a` are the values of `resFin` and `tailData`. -/
def checkEta (m lamB etaE : Nat) (fin : Nat → Nat × Nat) (tl : Nat → Nat × Nat × Nat) : Bool :=
  let L := 2 * lamB
  let kap := sumNat (fun a => (tl a).1) m
  let del := sumNat (fun a => (tl a).2.1) m
  let rF := sumNat (fun a => (fin a).1) m
  let rT := sumNat (fun a => (fin a).2 + (tl a).2.2) m
  decide (etaE ≤ 128) &&
  decide (2 * ((L * kap + 1) * del) ≤ unit.natAbs) &&
  decide ((unit.natAbs + (m * L + 1) * (unit.natAbs + m * kap * unit.natAbs)) * (m * del)
    < unit.natAbs * unit.natAbs) &&
  decide (2 * (L * rF + (L * kap + 1) * rT) ≤ 2 ^ (128 - etaE))

def checkRes (q : Quad) (pr : Prob) (T : Tgt) (lamB : Nat) : Bool :=
  let E := mkEnv q pr
  let n := pr.blks.size
  decide (pr.M ≤ pr.M2) && decide (pr.M2 ≤ 250) &&
  allUpto (fun a => (omegaData (aget E.specs a)).all (fun x => x.2.2.2)) n &&
  (let fin := memo n (resFinE pr E T)
   let tl := memo n (tailDataE pr E T)
   checkEta n lamB pr.etaE (fun a => fin.getD a (0, 0)) (fun a => tl.getD a (0, 0, 0)))

/-- validity of the quadrature data and of the blocks -/
def checkSetup (q : Quad) (pr : Prob) : Bool := checkQuad q && pr.blks.all (checkSpec q)

end SQC
