module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
import all HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The cohomology equivalence of an isomorphism `e : V ≅ W` is singular pullback along the
continuous map `V(ℂ) → W(ℂ)` of complex points. -/
theorem fourfoldIsoSingularCohomologyEquiv_eq_pullback
    (V W : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (e : V ≅ W)
    (β : (TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :
    fourfoldIsoSingularCohomologyEquiv V W n e β =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap e.hom)) n).hom β := by
  rfl

/-- The inverse of the cohomology equivalence of `e : V ≅ W` is singular pullback along the
continuous map `W(ℂ) → V(ℂ)` of complex points. -/
theorem fourfoldIsoSingularCohomologyEquiv_symm_eq_pullback
    (V W : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (e : V ≅ W)
    (β : (TopCat.of (ComplexPoint V)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :
    (fourfoldIsoSingularCohomologyEquiv V W n e).symm β =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap e.inv)) n).hom β := by
  rfl

end HodgeAtoms
