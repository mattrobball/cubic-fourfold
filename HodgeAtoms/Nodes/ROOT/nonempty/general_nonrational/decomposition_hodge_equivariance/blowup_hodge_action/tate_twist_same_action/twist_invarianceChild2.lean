module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.CategoryTheory.ConcreteCategory.Notation
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- For a smooth projective integral scheme `X` over `Spec ℂ`, this is the canonical
complex-linear comparison from `ℂ` tensored with the total rational singular cohomology of the
analytic space `X(ℂ)` to the total holomorphic de Rham hypercohomology of `X`. In each degree it
is scalar extension of `fieldToDeRhamCohomologyLinear ℚ`, precomposed with the inverse of
`rationalCohomologyLinearEquivSingularCohomology`, and the degrees are assembled by
`TensorProduct.directSumRight` and `DirectSum.lmap`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child2"]
def totalBettiToDeRham (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    (ℂ ⊗[ℚ]
        (⨁ k : ℕ,
          (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) →ₗ[ℂ]
      (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)) :=
  letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
    fun U => openParacompactSpace X U
  (DirectSum.lmap fun k =>
    ((fieldToDeRhamCohomologyLinear ℚ X k).comp
      (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange ℂ).comp
    (TensorProduct.directSumRight ℚ ℂ ℂ
      (fun k =>
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))).toLinearMap

end HodgeAtoms.TwistInvariance

end
