module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For the polynomial ring over a commutative ring `R`, the structure map of `Proj` to `Spec R`
built from the degree-zero identification `R[x]_0 ≃ R` is the coefficient structure map. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map"]
theorem lineDegreeStructureMap (σ : Type) (R : Type) [CommRing R] :
    Proj.toSpecZero (homogeneousSubmodule σ R) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv σ R).toCommRingCatIso.op).symm.hom =
      Proj.toSpecCoeff (homogeneousSubmodule σ R) := by
  rw [Proj.toSpecCoeff_def]
  congr 1

end HodgeAtoms
