module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.projectivity_over_C
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods.center_points_neighborhood_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods.blowup_center_preimage_neighborhood_retraction
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- For the blow-up, the center points and the inverse image of the center points are
closed nonempty subsets of the compact Hausdorff complex point spaces, and each has
a strong deformation retraction of a neighborhood, fixing the subspace. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods"]
theorem relative_pair_cohomology_good_neighborhoods
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :
    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints
    IsClosed zPoints ∧ IsClosed dPoints ∧ zPoints.Nonempty ∧ dPoints.Nonempty ∧
      Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint X) zPoints) ∧
      Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint B) dPoints) ∧
      CompactSpace (AlgebraicGeometry.ComplexPoint X) ∧
      T2Space (AlgebraicGeometry.ComplexPoint X) ∧
      CompactSpace (AlgebraicGeometry.ComplexPoint B) ∧
      T2Space (AlgebraicGeometry.ComplexPoint B) := by
  intro Z i zPoints dPoints
  letI : AlgebraicGeometry.IsProjective X.hom := hXprojective
  have hBprojective : AlgebraicGeometry.IsProjective B.hom := by
    have h := projectivity_over_C X.hom I φ.left hblowup
    simpa only [← φ.w] using h
  letI : AlgebraicGeometry.IsProjective B.hom := hBprojective
  have hzClosed : IsClosed zPoints := by
    change IsClosed (Set.range (AlgebraicGeometry.Point.map i))
    letI : AlgebraicGeometry.IsClosedImmersion i.left := by
      change AlgebraicGeometry.IsClosedImmersion I.subschemeι
      infer_instance
    exact AlgebraicGeometry.ComplexPoint.isClosed_range_map_of_closedImmersion i
  have hdClosed : IsClosed dPoints := by
    change IsClosed ((AlgebraicGeometry.Point.map φ) ⁻¹' zPoints)
    exact hzClosed.preimage (AlgebraicGeometry.Point.continuousMap φ).continuous
  have hZnonemptyScheme : Nonempty I.subscheme := by
    rcases hZconnected.1 with ⟨z, hz⟩
    exact ⟨z⟩
  letI : ConnectedSpace I.subscheme :=
    { toPreconnectedSpace := ⟨hZconnected.2⟩
      toNonempty := hZnonemptyScheme }
  letI : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom) := hZsmooth
  have hZIrreducible : IrreducibleSpace I.subscheme :=
    irreducibleSpace_of_smooth_connectedSpace (I.subschemeι ≫ X.hom)
  have hZReduced : AlgebraicGeometry.IsReduced I.subscheme :=
    isReduced_of_smooth (I.subschemeι ≫ X.hom)
  letI : IrreducibleSpace I.subscheme := hZIrreducible
  letI : AlgebraicGeometry.IsReduced I.subscheme := hZReduced
  have hZIntegral : AlgebraicGeometry.IsIntegral I.subscheme :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced I.subscheme
  letI : AlgebraicGeometry.IsIntegral I.subscheme := hZIntegral
  have hZLocallyNoetherian : AlgebraicGeometry.IsLocallyNoetherian
      (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := inferInstance
  have hZLocallyOfFinitePresentation : AlgebraicGeometry.LocallyOfFinitePresentation
      (I.subschemeι ≫ X.hom) := inferInstance
  have hZLocallyOfFiniteType : AlgebraicGeometry.LocallyOfFiniteType Z.hom :=
    (@AlgebraicGeometry.LocallyOfFinitePresentation.iff_locallyOfFiniteType
      I.subscheme (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
      (I.subschemeι ≫ X.hom) hZLocallyNoetherian).mp hZLocallyOfFinitePresentation
  have hZPoint : Nonempty (AlgebraicGeometry.ComplexPoint Z) :=
    @AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Z hZIntegral
      hZLocallyOfFiniteType
  have hzNonempty : zPoints.Nonempty := by
    rcases hZPoint with ⟨z⟩
    exact ⟨AlgebraicGeometry.Point.map i z, ⟨z, rfl⟩⟩
  have hzRetraction :
      Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint X) zPoints) :=
    center_points_neighborhood_retraction (X := X) I hXsmooth hXconnected hXprojective
      hZsmooth hZconnected r hr hcodim
  have hdData := blowup_center_preimage_neighborhood_retraction φ I hXsmooth hXconnected
    hXprojective hZsmooth hZconnected r hr hcodim hblowup
  have hdNonempty : dPoints.Nonempty := hdData.1
  have hdRetraction : Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint B) dPoints) :=
    hdData.2
  have hXCompact : CompactSpace (AlgebraicGeometry.ComplexPoint X) := inferInstance
  have hXT2 : T2Space (AlgebraicGeometry.ComplexPoint X) := inferInstance
  have hBCompact : CompactSpace (AlgebraicGeometry.ComplexPoint B) := inferInstance
  have hBT2 : T2Space (AlgebraicGeometry.ComplexPoint B) := inferInstance
  exact ⟨hzClosed, ⟨hdClosed, ⟨hzNonempty, ⟨hdNonempty, ⟨hzRetraction, ⟨hdRetraction,
    ⟨hXCompact, ⟨hXT2, ⟨hBCompact, hBT2⟩⟩⟩⟩⟩⟩⟩⟩⟩

end HodgeAtoms
