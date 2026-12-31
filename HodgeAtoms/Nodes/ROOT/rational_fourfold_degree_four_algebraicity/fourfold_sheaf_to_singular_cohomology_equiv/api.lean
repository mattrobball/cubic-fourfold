module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv
import all HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The comparison is the sheaf-to-singular comparison followed by the inverse of the chosen
Betti cochain comparison. -/
theorem fourfoldSheafToSingularCohomologyEquiv_eq
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [Smooth X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] (n : ℕ) :
    fourfoldSheafToSingularCohomologyEquiv X n =
      (rationalCohomologyLinearEquivSingularCohomology X n).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ)
            (TopCat.of (ComplexPoint X)))).toLinearEquiv.symm := by
  rfl

/-- The inverse comparison is the chosen Betti comparison followed by the inverse of the
sheaf-to-singular comparison. -/
theorem fourfoldSheafToSingularCohomologyEquiv_symm_apply
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [Smooth X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] (n : ℕ)
    (y : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :
    (fourfoldSheafToSingularCohomologyEquiv X n).symm y =
      (rationalCohomologyLinearEquivSingularCohomology X n).symm
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ)
            (TopCat.of (ComplexPoint X)))).toLinearEquiv y) := by
  rw [fourfoldSheafToSingularCohomologyEquiv_eq, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm]

/-- The chosen Betti comparison turns the fourfold comparison back into the sheaf-to-singular
comparison. -/
theorem bettiComparison_fourfoldSheafToSingularCohomologyEquiv
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [Smooth X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] (n : ℕ)
    (a : H^n(X; ℚ)) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ)
            (TopCat.of (ComplexPoint X)))).toLinearEquiv
        (fourfoldSheafToSingularCohomologyEquiv X n a) =
      rationalCohomologyLinearEquivSingularCohomology X n a := by
  rw [fourfoldSheafToSingularCohomologyEquiv_eq, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

end HodgeAtoms
