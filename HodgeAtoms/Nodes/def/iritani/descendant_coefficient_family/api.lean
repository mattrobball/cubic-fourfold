module
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family
import all HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The defining formula of `IsDescendantCoefficientFamily`. -/
theorem isDescendantCoefficientFamily_iff
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ) :
    IsDescendantCoefficientFamily Y b degree p D energy exponent character u c ↔
    let bulk (l : Λ × ℤ) (m : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
    ∃ δ : J → ℕ, (∀ a, ∃ x, b a = DirectSum.of _ (δ a) x) ∧
    ∀ j, OrdinaryFourierSolutionValue Y degree exponent character bulk
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
      (fun l m z => if h : l.1 ∈ D then
        ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * c i j ⟨l.1, h⟩ m l.2 z) • b i else 0) :=
  Iff.rfl

end HodgeAtoms
