module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- The analytic complex points of the smooth center have a strong deformation
retraction of a neighborhood, fixing the subspace. -/
@[blueprint "center_points_neighborhood_retraction"]
theorem center_points_neighborhood_retraction
    {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r) :
    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint X) zPoints) := by
  dsimp only
  let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    Over.mk (I.subschemeι ≫ X.hom)
  let i : Z ⟶ X := Over.homMk I.subschemeι rfl
  let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
    Set.range (AlgebraicGeometry.Point.map i)
  have h : Nonempty (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint X) zPoints) := by
    letI : ConnectedSpace X.left := connectedSpace_iff_univ.mpr hXconnected
    letI : AlgebraicGeometry.Smooth X.hom := hXsmooth
    obtain ⟨dX, hdX⟩ := AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
    letI : AlgebraicGeometry.SmoothOfRelativeDimension dX X.hom := hdX
    letI : IrreducibleSpace X.left :=
      irreducibleSpace_of_smooth_connectedSpace X.hom
    letI : AlgebraicGeometry.IsReduced X.left := isReduced_of_smooth X.hom
    letI : AlgebraicGeometry.IsIntegral X.left :=
      (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X.left).2
        ⟨inferInstance, inferInstance⟩
    letI : AlgebraicGeometry.IsProjective X.hom := hXprojective
    letI : ConnectedSpace Z.left := by
      change ConnectedSpace I.subscheme
      exact connectedSpace_iff_univ.mpr hZconnected
    letI : AlgebraicGeometry.Smooth Z.hom := hZsmooth
    obtain ⟨dZ, hdZ⟩ := AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace Z.hom
    letI : AlgebraicGeometry.SmoothOfRelativeDimension dZ Z.hom := hdZ
    letI : IrreducibleSpace Z.left :=
      irreducibleSpace_of_smooth_connectedSpace Z.hom
    letI : AlgebraicGeometry.IsReduced Z.left := isReduced_of_smooth Z.hom
    letI : AlgebraicGeometry.IsIntegral Z.left :=
      (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced Z.left).2
        ⟨inferInstance, inferInstance⟩
    letI : IsManifold (modelWithCornersSelf ℂ (Fin dZ → ℂ)) ⊤ (AlgebraicGeometry.ComplexPoint Z) :=
      AlgebraicGeometry.ComplexPoint.isManifold_omega Z dZ
    letI : IsManifold (modelWithCornersSelf ℂ (Fin dX → ℂ)) ⊤ (AlgebraicGeometry.ComplexPoint X) :=
      AlgebraicGeometry.ComplexPoint.isManifold_omega X dX
    letI : IsManifold (modelWithCornersSelf ℝ (Fin dZ → ℂ)) ⊤
        (AlgebraicGeometry.ComplexPoint Z) := TauCeti.ComplexManifold.isManifold_real
    letI : IsManifold (modelWithCornersSelf ℝ (Fin dX → ℂ)) ⊤
        (AlgebraicGeometry.ComplexPoint X) := TauCeti.ComplexManifold.isManifold_real
    letI : IsManifold (modelWithCornersSelf ℝ (Fin dZ → ℂ))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (AlgebraicGeometry.ComplexPoint Z) := by
      exact TauCeti.ComplexManifold.isManifold_real.of_le le_top
    letI : IsManifold (modelWithCornersSelf ℝ (Fin dX → ℂ))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (AlgebraicGeometry.ComplexPoint X) := by
      exact TauCeti.ComplexManifold.isManifold_real.of_le le_top
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint X) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology X
    letI : AlgebraicGeometry.IsClosedImmersion i.left := by
      change AlgebraicGeometry.IsClosedImmersion I.subschemeι
      infer_instance
    have hemb :=
      HodgeAtoms.closedImmersion_complexPoint_isSmoothEmbedding i dX dZ
    have hEmbedInf : Manifold.IsSmoothEmbedding (modelWithCornersSelf ℂ (Fin dZ → ℂ))
        (modelWithCornersSelf ℂ (Fin dX → ℂ))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (AlgebraicGeometry.Point.map i) :=
      hemb.of_le (by simp)
    have hembReal := hEmbedInf.restrictScalars ℝ (by simp)
    let f : TauCeti.SmoothEmbedding (modelWithCornersSelf ℝ (Fin dZ → ℂ))
        (modelWithCornersSelf ℝ (Fin dX → ℂ)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (AlgebraicGeometry.ComplexPoint Z) (AlgebraicGeometry.ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (AlgebraicGeometry.Point.map i) hembReal
    have hFun : (f : AlgebraicGeometry.ComplexPoint Z → AlgebraicGeometry.ComplexPoint X) =
        AlgebraicGeometry.Point.map i := by
      simp [f]
    have hRange : Set.range
        (f : AlgebraicGeometry.ComplexPoint Z → AlgebraicGeometry.ComplexPoint X) = zPoints := by
      rw [hFun]
    have hdeformation : Nonempty
        (NeighborhoodDeformationRetractionData (AlgebraicGeometry.ComplexPoint X) (Set.range f)) := by
      obtain ⟨U, hUopen, hUW, hfU, rU, hrU, hHU⟩ :=
        f.exists_deformation_subset isOpen_univ (Set.subset_univ _)
      refine ⟨⟨U, hUopen, hfU, ContinuousMap.inclusion hfU, ?_, rU, hrU, ?_⟩⟩
      · intro x
        rfl
      · exact Classical.choice hHU
    simpa [hRange] using hdeformation
  simpa [Z, i, zPoints] using h

end HodgeAtoms
