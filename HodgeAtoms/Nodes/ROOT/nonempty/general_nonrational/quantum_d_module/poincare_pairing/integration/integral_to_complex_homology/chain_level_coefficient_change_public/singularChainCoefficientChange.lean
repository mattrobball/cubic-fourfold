module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars

/-!
# Chain-level change of coefficients from `ℤ` to `ℂ`

For a topological space `X`, the singular chain complex `C_*(X;ℤ)` maps to the
restriction of scalars along `Int.castRingHom ℂ` of `C_*(X;ℂ)`. In each degree the map is
induced on the coproduct summands indexed by the same singular simplex `σ` by the cast
`ℤ → ℂ`. It is a chain map and it is natural in `X`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

noncomputable section

namespace HodgeAtoms


/-- The chain map `C_*(X;ℤ) ⟶ restrictScalars C_*(X;ℂ)`, given in each degree on the
summand of a singular simplex `σ` by the cast `ℤ → ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change.chain_map"]
def singularChainCoefficientChange (X : TopCat.{0}) :
    SingularChainComplex ℤ X ⟶
      ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (SingularChainComplex ℂ X) :=
  X.restrictScalarsChainMap (Int.castRingHom ℂ)
    (ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ))


end HodgeAtoms
