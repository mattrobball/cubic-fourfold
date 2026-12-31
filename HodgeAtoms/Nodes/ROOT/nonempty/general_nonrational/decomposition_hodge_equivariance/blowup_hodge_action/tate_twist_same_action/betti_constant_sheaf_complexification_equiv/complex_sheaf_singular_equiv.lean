module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv_public.complexConstantSheafSingularCohomologyAddEquiv
public import Mathlib.Algebra.Category.ModuleCat.Projective

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace HodgeAtoms.TwistInvariance

/-- The complex constant-sheaf comparison is induced by the augmentation into the sheafified
complex singular-cochain complex, followed by the cochain-model and ULift identifications. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv"]
noncomputable def complexConstantSheafSingularCohomologyEquiv
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    H^n(X; ℂ) ≃ₗ[ℂ]
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift ℂ)) ℂ
        (ModuleCat.of ℂ (ULift ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X))) :=
  (complexConstantSheafSingularCohomologyAddEquiv X n).toLinearEquiv
    (complexConstantSheafSingularCohomologyAddEquiv_map_smul X n)

end HodgeAtoms.TwistInvariance

end
