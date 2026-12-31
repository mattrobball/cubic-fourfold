module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.betti_comparison_naturality
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_classes_pullback

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Read through the sheaf-to-singular comparison, singular pullback along a morphism of integral
smooth projective complex varieties sends Hodge classes of codimension `p` to Hodge classes of
codimension `p`. -/
theorem fourfoldSheafToSingular_pullback_mem_hodgeClasses
    (V W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [LocallyOfFiniteType V.hom] [Smooth V.hom]
    [IsProjective V.hom] [T2Space (ComplexPoint V)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    [AlgebraicGeometry.IsIntegral W.left] [LocallyOfFiniteType W.hom] [Smooth W.hom]
    [IsProjective W.hom] [T2Space (ComplexPoint W)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (f : W ⟶ V) (p : ℕ) (a : H^(2 * p)(V; ℚ)) (ha : a ∈ hodgeClasses ℚ V p) :
    (fourfoldSheafToSingularCohomologyEquiv W (2 * p)).symm
        ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * p)).hom
          (fourfoldSheafToSingularCohomologyEquiv V (2 * p) a)) ∈ hodgeClasses ℚ W p := by
  have hmem := cohomologyMap_mem_hodgeClasses V W f p a
    (by with_reducible_and_instances exact ha)
  have h0 := chosenBettiComparison_naturality (TopCat.ofHom (Point.continuousMap f)) (2 * p)
    (fourfoldSheafToSingularCohomologyEquiv V (2 * p) a)
  rw [bettiComparison_fourfoldSheafToSingularCohomologyEquiv V (2 * p) a] at h0
  rw [fourfoldSheafToSingularCohomologyEquiv_symm_apply, h0]
  with_reducible_and_instances exact hmem

end HodgeAtoms
