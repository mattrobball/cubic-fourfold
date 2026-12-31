module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_chart_rational_fundamental_class_natural_of_iso
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.rational_cap_naturality_of_fundamental_class_map

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The complex-oriented rational cap product commutes with the analytification of an
isomorphism of smooth projective complex varieties: pushing the cap of a pulled-back class
recovers the cap of the class. -/
@[blueprint "cap_fundamental_natural_of_iso"]
theorem capFundamental_natural_of_iso
    (V W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left]
    [IsProjective V.hom] [IsProjective W.hom]
    (m : ℕ) [SmoothOfRelativeDimension m V.hom] [SmoothOfRelativeDimension m W.hom]
    (k : ℕ) (hk : k ≤ m) (e : V ≅ W)
    (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * m - 2 * k)).obj (Opposite.op (TopCat.of (ComplexPoint W)))) :
    AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (complexAnalytification.map e.hom)
        (complexPointRationalCap V m k hk
          (fourfoldIsoSingularCohomologyEquiv V W (2 * m - 2 * k) e β)) =
      complexPointRationalCap W m k hk β := by
  have hFund := complexChartRationalFundamentalClass_natural_of_iso V W m e
  exact rationalCap_naturality_of_fundamental_class_map V W m k hk e hFund β

end HodgeAtoms
