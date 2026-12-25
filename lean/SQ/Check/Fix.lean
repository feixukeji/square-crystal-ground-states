/-!
# Fixed point ball arithmetic with unit `2^-128`

Adapted from `lennard-jones-crystallization/anc/lean/LJCheck/Fix.lean` (same project author).
No Mathlib imports: the checker modules are compiled to native code.
`RB` is a real ball, `CB` a complex ball.  Soundness is proved in `SQ/Num/FixSound.lean`.
-/

namespace SQC

def unit : Int := 340282366920938463463374607431768211456

@[inline] def shr (x : Int) : Int := x >>> (128 : Nat)

structure RB where
  mid : Int
  rad : Nat
  deriving Inhabited

structure CB where
  re : Int
  im : Int
  rad : Nat
  deriving Inhabited

namespace RB
def zero : RB := ⟨0, 0⟩
def ofInt (n : Int) : RB := ⟨n * unit, 0⟩
def ofFrac (p : Int) (q : Nat) : RB := ⟨p * unit / (q : Int), 1⟩
/-- `m · 2^-128` exactly -/
def exact (m : Int) : RB := ⟨m, 0⟩
def add (a b : RB) : RB := ⟨a.mid + b.mid, a.rad + b.rad⟩
def neg (a : RB) : RB := ⟨-a.mid, a.rad⟩
def sub (a b : RB) : RB := ⟨a.mid - b.mid, a.rad + b.rad⟩
def mul (a b : RB) : RB :=
  ⟨shr (a.mid * b.mid),
    (a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad) >>> (128 : Nat) + 2⟩
def mulInt (k : Int) (a : RB) : RB := ⟨k * a.mid, k.natAbs * a.rad⟩
def divNat (a : RB) (k : Nat) : RB := ⟨a.mid / (k : Int), a.rad / k + 2⟩
def widen (a : RB) (e : Nat) : RB := ⟨a.mid, a.rad + e⟩
def pos (a : RB) : Bool := decide ((a.rad : Int) < a.mid)
/-- valid when `a.pos` -/
def inv (a : RB) : RB :=
  let u := unit * unit / (a.mid + a.rad)
  let v := unit * unit / (a.mid - a.rad) + 1
  ⟨u, (v - u).toNat⟩
def hi (a : RB) : Int := a.mid + a.rad
def lo (a : RB) : Int := a.mid - a.rad
def absHi (a : RB) : Nat := a.mid.natAbs + a.rad
instance : Add RB := ⟨add⟩
instance : Sub RB := ⟨sub⟩
instance : Mul RB := ⟨mul⟩
instance : Neg RB := ⟨neg⟩
end RB

namespace CB
def zero : CB := ⟨0, 0, 0⟩
def one : CB := ⟨unit, 0, 0⟩
def ofRB (a : RB) : CB := ⟨a.mid, 0, a.rad⟩
/-- `a + i b` -/
def mk2 (a b : RB) : CB := ⟨a.mid, b.mid, a.rad + b.rad⟩
def add (a b : CB) : CB := ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩
def neg (a : CB) : CB := ⟨-a.re, -a.im, a.rad⟩
def sub (a b : CB) : CB := ⟨a.re - b.re, a.im - b.im, a.rad + b.rad⟩
def nrm (a : CB) : Nat := a.re.natAbs + a.im.natAbs
def mul (a b : CB) : CB :=
  ⟨shr (a.re * b.re - a.im * b.im), shr (a.re * b.im + a.im * b.re),
    (a.nrm * b.rad + b.nrm * a.rad + a.rad * b.rad) >>> (128 : Nat) + 3⟩
def mulRB (c : RB) (a : CB) : CB :=
  ⟨shr (c.mid * a.re), shr (c.mid * a.im),
    (c.mid.natAbs * a.rad + a.nrm * c.rad + c.rad * a.rad) >>> (128 : Nat) + 3⟩
def mulI (a : CB) : CB := ⟨-a.im, a.re, a.rad⟩
def conj (a : CB) : CB := ⟨a.re, -a.im, a.rad⟩
def mulInt (k : Int) (a : CB) : CB := ⟨k * a.re, k * a.im, k.natAbs * a.rad⟩
def divNat (a : CB) (k : Nat) : CB := ⟨a.re / (k : Int), a.im / (k : Int), a.rad / k + 3⟩
def reB (a : CB) : RB := ⟨a.re, a.rad⟩
def widen (a : CB) (e : Nat) : CB := ⟨a.re, a.im, a.rad + e⟩
instance : Add CB := ⟨add⟩
instance : Sub CB := ⟨sub⟩
instance : Mul CB := ⟨mul⟩
instance : Neg CB := ⟨neg⟩
end CB

/-! ### Iteration and tables -/

def iterFn {α : Type} (x0 : α) (f : Nat → α → α) : Nat → α
  | 0 => x0
  | k + 1 => f k (iterFn x0 f k)

def iterArr {α : Type} (x0 : α) (f : Nat → α → α) : Nat → Array α
  | 0 => #[x0]
  | n + 1 =>
    let a := iterArr x0 f n
    a.push (f n (a.getD n x0))

/-- `memo n f` stores `f 0, …, f (n-1)`. -/
def memo {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (n := n) fun i => f i.val

@[inline] def aget {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α := a.getD i default

def sumRB (f : Nat → RB) : Nat → RB
  | 0 => RB.zero
  | n + 1 => (sumRB f n).add (f n)

def sumCB (f : Nat → CB) : Nat → CB
  | 0 => CB.zero
  | n + 1 => (sumCB f n).add (f n)

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

def maxNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxNat f n) (f n)

def allUpto (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allUpto f n

/-! ### Elementary constants and the exponential -/

/-- `π`; verified by `checkPi`. -/
def piR : RB := ⟨1069028584064966747859680373161870783301, 8192⟩

/-- `(w^n / n!, ∑_{m ≤ n} w^m / m!)` -/
def expTerms (w : CB) : Nat → CB × CB
  | 0 => (CB.one, CB.one)
  | n + 1 =>
    let p := expTerms w n
    let t := (p.1.mul w).divNat (n + 1)
    (t, p.2.add t)

def cbexpSmall (w : CB) : CB := (expTerms w 34).2.widen 1

def sqIter : Nat → CB → CB
  | 0, a => a
  | n + 1, a => sqIter n (a.mul a)

def cbexp (z : CB) : CB :=
  let k := Nat.log2 (z.nrm + z.rad) - 126
  let w : CB := ⟨z.re >>> k, z.im >>> k, z.rad >>> k + 3⟩
  sqIter k (cbexpSmall w)

def rbexp (x : RB) : RB := (cbexp (CB.ofRB x)).reB

/-- `∏_{bits of n} tab (i + bit)`; `tab j` stands for `b^(2^j)`. -/
def powBits (tab : Array CB) : Nat → Nat → Nat → CB
  | 0, _, _ => CB.one
  | f + 1, i, n =>
    if n = 0 then CB.one
    else
      let r := powBits tab f (i + 1) (n / 2)
      if n % 2 = 1 then (aget tab i).mul r else r

/-- Table `b, b², b⁴, …, b^(2^len)`. -/
def sqTab (b : CB) (len : Nat) : Array CB := iterArr b (fun _ a => a.mul a) len

/-- `π` is within `2^-115` of the midpoint of `piR`: `e^{i·mid} ≈ -1`. -/
def checkPi : Bool :=
  let v := cbexp ⟨0, piR.mid, 0⟩
  let w := v.add CB.one
  decide (w.nrm + w.rad ≤ 4096) && decide (3 * unit ≤ piR.mid) && decide (piR.mid ≤ 4 * unit)

end SQC
