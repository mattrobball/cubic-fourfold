module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The complex numbers `c i j d m k z` are the matrix coefficients of the ordinary descendant
fundamental solution of `Y` at the bulk series `u`, in the homogeneous basis `b`, with the bulk
variables written to the RIGHT of the basis vectors: the solution applied to `b j` is
`∑ i, b i * (∑ c i j d m k z Q^d w^k z^z q^m)`. Moving `q^m` to the left of `b i`, where
`OrdinaryFourierSolutionValue` collects the variables, gives the sign
`(-1) ^ (oddDegree p m * δ i)`. With the variables on the right the matrix of a composition is
the ordinary matrix product, also for odd entries. -/
@[blueprint "iritani_descendant_coefficient_family"]
def IsDescendantCoefficientFamily
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ) : Prop :=
  let bulk (l : Λ × ℤ) (m : K →₀ ℕ) :=
    if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  ∃ δ : J → ℕ, (∀ a, ∃ x, b a = DirectSum.of _ (δ a) x) ∧
  ∀ j, OrdinaryFourierSolutionValue Y degree exponent character bulk
    (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
    (fun l m z => if h : l.1 ∈ D then
      ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * c i j ⟨l.1, h⟩ m l.2 z) • b i else 0)

end HodgeAtoms
