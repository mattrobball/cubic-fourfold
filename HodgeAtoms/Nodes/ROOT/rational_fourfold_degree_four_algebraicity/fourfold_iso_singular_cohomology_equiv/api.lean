module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
import all HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The cohomology equivalence of a scheme isomorphism acts by pullback on complex points. -/
@[blueprint "fourfold_iso_singular_cohomology_equiv_apply"]
theorem fourfoldIsoSingularCohomologyEquiv_apply
    (V W : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (e : V ≅ W)
    (β : (TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :
    fourfoldIsoSingularCohomologyEquiv V W n e β =
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
        (complexAnalytification.map e.hom).op β := by
  rfl

end HodgeAtoms
