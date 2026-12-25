import SQ.Check.Fix

/-!
# `G(z) = e^z E_{1/2}(z) = ∫₀^∞ (1+u)^{-1/2} e^{-zu} du` (first ingredient for theorem B)

`G' = (1 - 1/(2z)) G - 1/z`, so the scaled Taylor coefficients at `z₀` satisfy a two term
recurrence.  `G` is computed by marching down from a large abscissa where `0 ≤ G ≤ 1/z`; errors
are damped in this direction.  Soundness: `SQ/Num/Expint.lean`.
-/

namespace SQC

/-- the recurrence `z₀ (k+1) g_{k+1} = (z₀ - k - 1/2) g_k + g_{k-1} - δ_{k0}` in the scaled form
`p = (g_k hᵏ, g_{k-1} hᵏ)`, `r = h/z₀`; the homogeneous version drops `δ_{k0}` -/
def gStep (inh : Bool) (z0 h r : RB) (k : Nat) (p : RB × RB) : RB × RB :=
  let a := z0 - RB.ofFrac (2 * k + 1 : Nat) 2
  let c := p.1 * a + p.2
  let b := if inh && k == 0 then c - RB.ofInt 1 else c
  ((b * r).divNat (k + 1), p.1 * h)

/-- `∑_{k<K} g_k hᵏ` with `g₀ = g` -/
def gSeries (inh : Bool) (z0 h g : RB) (K : Nat) : RB :=
  let r := h * RB.inv z0
  (iterFn (RB.zero, g, RB.zero)
    (fun k (x : RB × RB × RB) =>
      let y := gStep inh z0 h r k (x.2.1, x.2.2)
      (x.1 + x.2.1, y.1, y.2)) K).1

def gK : Nat := 48

/-- one step from `z₀` down to `z`: the series from the midpoint of `g₀`, plus the homogeneous
series of its radius and the remainder `|h/z|ᴷ / z` -/
def gDown (z0 z : RB) (g0 : RB) : RB :=
  let h := z - z0
  let s := gSeries true z0 h ⟨g0.mid, 0⟩ gK
  let e := gSeries false z0 h ⟨g0.rad, 0⟩ gK
  let q := (z0 - z) * RB.inv z
  let rem := iterFn (RB.inv z) (fun _ v => v * q) gK
  s.widen (e.absHi + rem.absHi)

/-- march from `z₀` down to `z`, with `z₀ - z₁ ≤ min 6 (z₀/4)` in every step -/
def gMarch : Nat → RB → RB → RB → Option RB
  | 0, _, _, _ => none
  | f + 1, z0, g0, z =>
    let z1 : RB := ⟨max ((3 * z0.mid) / 4) (z0.mid - 6 * unit), 0⟩
    if z.hi < z1.mid then
      if z0.pos && z1.pos && decide (z1.hi ≤ z0.lo) then gMarch f z1 (gDown z0 z1 g0) z
      else none
    else if z0.pos && z.pos && decide (z.hi ≤ z0.lo) then some (gDown z0 z g0)
    else none

/-- `G(z)`, starting at an integer `≥ z + 80` with `G ∈ [0, 1/Z]` -/
def gAt (z : RB) : Option RB :=
  let Z : Nat := (z.hi / unit).toNat + 81
  gMarch 200 (RB.ofInt Z) ⟨unit / (2 * Z : Nat), (unit / (2 * Z : Nat)).toNat + 2⟩ z

end SQC
