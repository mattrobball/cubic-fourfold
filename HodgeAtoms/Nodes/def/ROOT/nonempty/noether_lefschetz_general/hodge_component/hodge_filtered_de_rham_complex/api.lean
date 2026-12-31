module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

/-- The truncated holomorphic de Rham complex `F^p Ω^•` is strictly concentrated in degrees
at least `p`. -/
@[blueprint "HodgeAtoms.hodgeFilteredDeRhamComplex_isStrictlyGE"]
theorem hodgeFilteredDeRhamComplex_isStrictlyGE
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] (p : ℤ) :
    (hodgeFilteredDeRhamComplex X p).IsStrictlyGE p := by
  rw [hodgeFilteredDeRhamComplex]
  infer_instance

end HodgeAtoms
