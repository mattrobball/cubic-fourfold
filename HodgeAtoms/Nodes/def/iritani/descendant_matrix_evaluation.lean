module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family
public import Mathlib.Algebra.Polynomial.Laurent

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- For a smooth projective complex target `Y`, with `ℂ` fixed throughout as in
Iritani section 5.8 and in `OrdinaryFourierSolutionValue`, let `b` be a basis of
`H^*(Y;ℂ)` that is homogeneous: there is a degree function `δ : J → ℕ` with every
`b a` in the degree-`δ a` summand. The signed bulk and energy completion of a
coefficient ring `A` is `TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
(AlgHom.id A A)) ↥D energy`: Novikov energy completion over `D` of the
parity-`p` signed bulk power series. Bulk series `u a` use
`A = LaurentSeries ℂ`; matrix entries `M i j` use
`A = LaurentSeries (LaurentPolynomial ℂ)`. Coefficients are read by the iterated
`.coeff` chain at `⟨l.1, h⟩`, bulk monomial `m`, Laurent exponent `l.2` and loop
exponent `z`. These coefficients are required to be the descendant coefficient family of `Y`
at `u`: `M` is the matrix of the fundamental solution with the bulk variables written to the
right of the basis vectors (`IsDescendantCoefficientFamily`), so that composition of even maps is
the matrix product. -/
@[blueprint "iritani_descendant_matrix_evaluation"]
def IsDescendantMatrixEvaluation
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy)) : Prop :=
  IsDescendantCoefficientFamily Y b degree p D energy exponent character u
    fun i j d m k z => ((((M i j).coeff d).coeff m).coeff k).coeff z

end HodgeAtoms
