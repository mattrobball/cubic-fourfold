module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.center_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods.blowup_center_preimage_complex_submanifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods.closed_complex_submanifold_neighborhood_retraction
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Manifold.Submanifold.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- The inverse image of the center in a blow-up has a strong deformation
retraction of a neighborhood, fixing the subspace. -/
@[blueprint "blowup_center_preimage_neighborhood_retraction"]
theorem blowup_center_preimage_neighborhood_retraction
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X) (I : X.left.IdealSheafData)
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
    dPoints.Nonempty ∧
      Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint B) dPoints) := by
  let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.subschemeι ≫ X.hom)
  let i : Z ⟶ X := Over.homMk I.subschemeι rfl
  let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
    Set.range (AlgebraicGeometry.Point.map i)
  let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
    (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints
  have hNonempty : dPoints.Nonempty := by
    letI : AlgebraicGeometry.IsProjective X.hom := hXprojective
    letI : AlgebraicGeometry.LocallyOfFiniteType X.hom := by
      obtain ⟨P⟩ := hXprojective.nonempty_presentation
      letI : AlgebraicGeometry.IsClosedImmersion P.immersion := P.isClosedImmersion
      rw [← P.immersion_toBase]
      infer_instance
    letI : ConnectedSpace I.subscheme := (connectedSpace_iff_univ).2 hZconnected
    have hZirr : IrreducibleSpace I.subscheme :=
      irreducibleSpace_of_smooth_connectedSpace (I.subschemeι ≫ X.hom)
    have hZred : AlgebraicGeometry.IsReduced I.subscheme := by
      exact isReduced_of_smooth (I.subschemeι ≫ X.hom)
    have hZint : AlgebraicGeometry.IsIntegral I.subscheme :=
      (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).2
        ⟨hZirr, hZred⟩
    letI : AlgebraicGeometry.IsIntegral I.subscheme := hZint
    letI : AlgebraicGeometry.IsIntegral Z.left := by
      change AlgebraicGeometry.IsIntegral I.subscheme
      exact hZint
    letI : AlgebraicGeometry.LocallyOfFiniteType I.subschemeι := by infer_instance
    letI : AlgebraicGeometry.LocallyOfFiniteType Z.hom :=
      AlgebraicGeometry.locallyOfFiniteType_comp I.subschemeι X.hom
    obtain ⟨z⟩ := AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Z
    have hz : zPoints.Nonempty := ⟨AlgebraicGeometry.Point.map i z, ⟨z, rfl⟩⟩
    have hSurj :=
      HodgeAtoms.relative_pair_cohomology_complement_homeomorphism_center_surjective
        φ I hXsmooth hXconnected hZsmooth hZconnected r hr hcodim hblowup
    obtain ⟨y, hy⟩ := hz
    obtain ⟨b, hb, _⟩ := hSurj y hy
    exact ⟨b, hb⟩
  have hRetraction :
      Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint B) dPoints) := by
    obtain ⟨n, hBchart, hBmanifold, hBT2, hBcompact, hBsecondCountable, hS⟩ :=
      HodgeAtoms.blowup_center_preimage_complex_submanifold
        φ I hXsmooth hXconnected hXprojective hZsmooth hZconnected r hr hcodim hblowup
    letI : ChartedSpace (Fin n → ℂ) (AlgebraicGeometry.ComplexPoint B) := hBchart
    letI : IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞)
        (AlgebraicGeometry.ComplexPoint B) := hBmanifold
    letI : T2Space (AlgebraicGeometry.ComplexPoint B) := hBT2
    letI : CompactSpace (AlgebraicGeometry.ComplexPoint B) := hBcompact
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint B) := hBsecondCountable
    exact HodgeAtoms.closed_complex_submanifold_neighborhood_retraction hS
  exact ⟨hNonempty, hRetraction⟩

end HodgeAtoms
