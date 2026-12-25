import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Square crystals in two-component systems: statements

This file uses Mathlib notions only.  No numerical value enters any definition.

## Problem B (bilayer Wigner crystal)

`Bilayer` is an arbitrary periodic configuration of two layers of unit point charges.  Its
energy per cell is defined *without* any Ewald formula, as the limit `t → 0+` of the absolutely
convergent lattice sums of `e^{-t r²}/r` (Coulomb with a Gaussian convergence factor) minus the
neutralising background (`Bilayer.regEnergy`, `HasEnergy`).

## Problem A (two-component lowest Landau level)

Wave functions are `u(z) = f(z) e^{-π|z|²/2}` with `f` entire, quasi-periodic under the magnetic
translations of an arbitrary lattice of area `N`.
-/

open Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace SQ

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## B. The bilayer -/

/-- The point of `ℤ²` with coordinates `k`. -/
noncomputable def intVec (k : Fin 2 → ℤ) : Plane := !₂[(k 0 : ℝ), (k 1 : ℝ)]

/-- The centre `(1/2, 1/2)` of the unit square. -/
noncomputable def halfVec : Plane := !₂[(1 / 2 : ℝ), 1 / 2]

/-- The vector `k₀ B₀ + k₁ B₁` of the lattice with basis `B`. -/
noncomputable def latVec (B : Module.Basis (Fin 2) ℝ Plane) (k : Fin 2 → ℤ) : Plane :=
  (k 0 : ℝ) • B 0 + (k 1 : ℝ) • B 1

/-- Area of the fundamental cell of the lattice with basis `B`. -/
noncomputable def cellArea (B : Module.Basis (Fin 2) ℝ Plane) : ℝ :=
  |B 0 0 * B 1 1 - B 0 1 * B 1 0|

/-- Two layers of point charges, periodic under the same lattice.  `X` and `Y` list the points
of the two layers modulo the lattice; points of one layer are pairwise incongruent.  The filling
condition normalises the mean density per layer to `1`. -/
structure Bilayer where
  basis : Module.Basis (Fin 2) ℝ Plane
  n₁ : ℕ
  n₂ : ℕ
  X : Fin n₁ → Plane
  Y : Fin n₂ → Plane
  X_incongruent : ∀ i j k, X i - X j = latVec basis k → i = j
  Y_incongruent : ∀ i j k, Y i - Y j = latVec basis k → i = j
  filling : (n₁ : ℝ) + n₂ = 2 * cellArea basis

/-- `e^{-t s} / √s`: the Coulomb potential at squared distance `s`, with a Gaussian convergence
factor. -/
noncomputable def coulomb (t s : ℝ) : ℝ := Real.exp (-t * s) / Real.sqrt s

/-- Interaction of the points of one layer with all their periodic images (ordered pairs); the
term of a point with itself is omitted. -/
noncomputable def selfSum (t : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n : ℕ}
    (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, ∑' k : Fin 2 → ℤ,
    if i = j ∧ k = 0 then 0 else coulomb t (‖x i - x j + latVec B k‖ ^ 2)

/-- Interaction between the layers, at layer distance `d`. -/
noncomputable def crossSum (t d : ℝ) (B : Module.Basis (Fin 2) ℝ Plane) {n m : ℕ}
    (x : Fin n → Plane) (y : Fin m → Plane) : ℝ :=
  ∑ i, ∑ j, ∑' k : Fin 2 → ℤ, coulomb t (‖x i - y j + latVec B k‖ ^ 2 + d ^ 2)

/-- Integral of the intralayer plus the interlayer potential over the plane. -/
noncomputable def background (t d : ℝ) : ℝ :=
  ∫ v : Plane, (coulomb t (‖v‖ ^ 2) + coulomb t (‖v‖ ^ 2 + d ^ 2))

/-- Energy per cell for the potential `e^{-t r²}/r`, including the uniform neutralising
background (density `-1` in each layer). -/
noncomputable def Bilayer.regEnergy (C : Bilayer) (d t : ℝ) : ℝ :=
  (1 / 2) * selfSum t C.basis C.X + (1 / 2) * selfSum t C.basis C.Y
    + crossSum t d C.basis C.X C.Y - cellArea C.basis * background t d

/-- The Coulomb energy per cell of `C` with neutralising background is `U`. -/
def HasEnergy (C : Bilayer) (d U : ℝ) : Prop :=
  Tendsto (fun t => C.regEnergy d t) (𝓝[>] 0) (𝓝 U)

/-- `C` is the staggered square lattice: up to a rigid motion, the lower layer is `ℤ²` and the
upper layer is `ℤ² + (1/2, 1/2)`. -/
def Bilayer.IsStaggeredSquare (C : Bilayer) : Prop :=
  ∃ (φ : Plane ≃ₗᵢ[ℝ] Plane) (x₀ : Plane),
    {p | ∃ i k, p = C.X i + latVec C.basis k} = {p | ∃ m, p = x₀ + φ (intVec m)} ∧
    {p | ∃ i k, p = C.Y i + latVec C.basis k} = {p | ∃ m, p = x₀ + φ (intVec m + halfVec)}

/-- The reference configuration: `Λ = ℤ²`, one point at `0` and one at `(1/2, 1/2)`. -/
noncomputable def squareBilayer : Bilayer where
  basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  n₁ := 1
  n₂ := 1
  X := fun _ => 0
  Y := fun _ => halfVec
  X_incongruent := fun i j _ _ => Subsingleton.elim i j
  Y_incongruent := fun i j _ _ => Subsingleton.elim i j
  filling := by
    simp [cellArea]
    norm_num

/-- Energy per unit area of the staggered square lattice. -/
noncomputable def eSq (d : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun t => squareBilayer.regEnergy d t)

/-- **Theorem B.**  With equally many points in the two layers, every configuration has energy at
least that of the staggered square lattice, with equality exactly for the staggered square
lattice. -/
def TheoremB (d : ℝ) : Prop :=
  HasEnergy squareBilayer d (eSq d) ∧
  ∀ C : Bilayer, C.n₁ = C.n₂ → ∃ U, HasEnergy C d U ∧ (C.n₁ : ℝ) * eSq d ≤ U ∧
    (U = (C.n₁ : ℝ) * eSq d ↔ C.IsStaggeredSquare)

/-- **Theorem B for arbitrary numbers of points** in the two layers, with the constant `μ`. -/
def TheoremBUnequal (d μ : ℝ) : Prop :=
  0 < μ ∧ HasEnergy squareBilayer d (eSq d) ∧
  ∀ C : Bilayer, ∃ U, HasEnergy C d U ∧
    cellArea C.basis * (eSq d + μ * (((C.n₁ : ℝ) - C.n₂) / ((C.n₁ : ℝ) + C.n₂)) ^ 2) ≤ U ∧
    (U = cellArea C.basis *
        (eSq d + μ * (((C.n₁ : ℝ) - C.n₂) / ((C.n₁ : ℝ) + C.n₂)) ^ 2)
      ↔ C.n₁ = C.n₂ ∧ C.IsStaggeredSquare)

/-! ## A. Two-component lowest Landau level -/

/-- The lattice vector `k₀ ω₀ + k₁ ω₁` in `ℂ`. -/
noncomputable def clat (ω : Module.Basis (Fin 2) ℝ ℂ) (k : Fin 2 → ℤ) : ℂ :=
  (k 0 : ℂ) * ω 0 + (k 1 : ℂ) * ω 1

/-- Area of the fundamental cell. -/
noncomputable def carea (ω : Module.Basis (Fin 2) ℝ ℂ) : ℝ := |(conj (ω 0) * ω 1).im|

/-- Lowest Landau level: `u(z) e^{π|z|²/2}` is entire. -/
def IsLLL (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ (fun z => u z * (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ))

/-- Magnetic translation `(T_a u)(z) = e^{iπ a×z} u(z - a)`, `a×z = Im(ā z)`. -/
noncomputable def magTrans (a : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((conj a * z).im : ℂ)) * u (z - a)

/-- `u` is an eigenfunction, with eigenvalue of modulus one, of all magnetic translations by
lattice vectors (arbitrary boundary phases). -/
def QuasiPeriodic (ω : Module.Basis (Fin 2) ℝ ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ k, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z, magTrans (clat ω k) u z = χ * u z

/-- Average over the fundamental cell. -/
noncomputable def cellAvg (ω : Module.Basis (Fin 2) ℝ ℂ) (F : ℂ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F ((s : ℂ) * ω 0 + (t : ℂ) * ω 1)

/-- Mass of a component. -/
noncomputable def mass (ω : Module.Basis (Fin 2) ℝ ℂ) (u : ℂ → ℂ) : ℝ :=
  cellAvg ω (fun z => ‖u z‖ ^ 2)

/-- The interaction energy per unit area. -/
noncomputable def energyA (α : ℝ) (ω : Module.Basis (Fin 2) ℝ ℂ) (u₁ u₂ : ℂ → ℂ) : ℝ :=
  cellAvg ω (fun z => ‖u₁ z‖ ^ 4 + ‖u₂ z‖ ^ 4 + 2 * α * ‖u₁ z‖ ^ 2 * ‖u₂ z‖ ^ 2)

/-- `E_sq(α)`, defined by a lattice sum. -/
noncomputable def eSqA (α : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
    * (2 + 2 * α * (-1 : ℝ) ^ (k 0 + k 1))

/-- Density of the square vortex lattice with one flux quantum per unit cell, as an explicit
Fourier series. -/
noncomputable def sqDensity (x : ℂ) : ℝ :=
  (∑' k : Fin 2 → ℤ, (-1 : ℂ) ^ (k 0 * k 1)
    * (Real.exp (-π * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) / 2) : ℂ)
    * Complex.exp (2 * π * Complex.I * ((k 0 : ℝ) * x.re + (k 1 : ℝ) * x.im : ℝ))).re

/-- The two components form a pair of square vortex lattices shifted by half a period: there is
a unit square lattice `ρℤ[i]` containing the period lattice with `|u₁|²` the square density and
`|u₂|²` the square density shifted by the centre of the square. -/
def IsSquarePair (ω : Module.Basis (Fin 2) ℝ ℂ) (u₁ u₂ : ℂ → ℂ) : Prop :=
  ∃ ρ x₀ : ℂ, ‖ρ‖ = 1 ∧
    (∀ k, ∃ m : Fin 2 → ℤ, clat ω k = ρ * ((m 0 : ℂ) + (m 1 : ℂ) * Complex.I)) ∧
    (∀ z, ‖u₁ z‖ ^ 2 = sqDensity (conj ρ * (z - x₀))) ∧
    (∀ z, ‖u₂ z‖ ^ 2 = sqDensity (conj ρ * (z - x₀) - (1 + Complex.I) / 2))

/-- **Theorem A.** -/
def TheoremA (α : ℝ) : Prop :=
  ∀ (ω : Module.Basis (Fin 2) ℝ ℂ) (N : ℕ), carea ω = N → ∀ u₁ u₂ : ℂ → ℂ,
    IsLLL u₁ → IsLLL u₂ → QuasiPeriodic ω u₁ → QuasiPeriodic ω u₂ →
    mass ω u₁ = 1 → mass ω u₂ = 1 →
    eSqA α ≤ energyA α ω u₁ u₂ ∧ (energyA α ω u₁ u₂ = eSqA α ↔ IsSquarePair ω u₁ u₂)

/-- **Theorem A for arbitrary masses**, with the constant `κ`. -/
def TheoremAUnequal (α κ : ℝ) : Prop :=
  0 < κ ∧
  ∀ (ω : Module.Basis (Fin 2) ℝ ℂ) (N : ℕ), carea ω = N → ∀ u₁ u₂ : ℂ → ℂ,
    IsLLL u₁ → IsLLL u₂ → QuasiPeriodic ω u₁ → QuasiPeriodic ω u₂ →
    let n₁ := mass ω u₁
    let n₂ := mass ω u₂
    eSqA α * (n₁ + n₂) ^ 2 / 4 + κ * (n₁ - n₂) ^ 2 ≤ energyA α ω u₁ u₂ ∧
    (energyA α ω u₁ u₂ = eSqA α * (n₁ + n₂) ^ 2 / 4 + κ * (n₁ - n₂) ^ 2 ↔
      n₁ = n₂ ∧ (n₁ = 0 ∨
        IsSquarePair ω (fun z => u₁ z / (Real.sqrt n₁ : ℂ)) (fun z => u₂ z / (Real.sqrt n₁ : ℂ))))

end SQ
