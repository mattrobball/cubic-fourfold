module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_embedding_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.neighborhood_retraction_of_homeomorph
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- The map on complex points induced by a composite of morphisms over `Spec ℂ` is
the composite of the induced maps. Stated for over-morphisms so that applications
through a let-bound immersion stay syntactic. -/
theorem point_map_comp_over {X Y Z : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    (g : Y ⟶ Z) (y : ComplexPoint X) :
    Point.map (f ≫ g) y = Point.map g (Point.map f y) :=
  Point.map_comp_apply f g y

/-- The complex points of a reduced closed subscheme of a reduced projective complex
scheme have a neighbourhood deformation retraction data in the complex points of the
ambient scheme: both embed semialgebraically by the Hermitian projector embedding,
the subscheme image is closed semialgebraic, and the retraction transports along
the model homeomorphism. -/
theorem exists_neighborhoodDeformationRetractionData_range_complexPoint_closedImmersion
    {C F : Over (Spec (CommRingCat.of ℂ))} [AlgebraicGeometry.IsReduced C.left]
    [IsProjective C.hom] [AlgebraicGeometry.IsReduced F.left]
    (i : F ⟶ C) [IsClosedImmersion i.left] :
    Nonempty (NeighborhoodDeformationRetractionData (ComplexPoint C)
      (Set.range (Point.map i))) := by
  classical
  obtain ⟨P⟩ := (inferInstance : IsProjective C.hom).nonempty_presentation
  let n := P.ambientDimension
  let j : C ⟶ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))) :=
    P.overImmersion
  letI : IsClosedImmersion j.left := P.isClosedImmersion
  letI : IsProjective F.hom := by
    rw [← Over.w i]
    exact projective_closedImmersion_comp i.left C.hom inferInstance inferInstance
  letI : IsClosedImmersion (i ≫ j).left :=
    inferInstanceAs (IsClosedImmersion (i.left ≫ j.left))
  let ι := Fin (n + 1) × Fin (n + 1) × Bool
  let M := Fintype.card ι
  let e : Fin M ≃ ι := (Fintype.equivFin ι).symm
  let embC : ComplexPoint C → EuclideanSpace ℝ (Fin M) := fun x =>
    WithLp.toLp 2 (fun k => hermitianProjectiveEmbedding n (Point.map j x) (e k))
  let embF : ComplexPoint F → EuclideanSpace ℝ (Fin M) := fun y =>
    WithLp.toLp 2 (fun k => hermitianProjectiveEmbedding n (Point.map (i ≫ j) y) (e k))
  have hembC : Topology.IsEmbedding embC :=
    (PiLp.homeomorph 2 _).symm.isEmbedding.comp
      ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).symm.isEmbedding.comp
        ((hermitianProjectiveEmbedding_isEmbedding n).comp
          (ComplexPoint.isEmbedding_map_of_closedImmersion j)))
  have hembF : Topology.IsEmbedding embF :=
    (PiLp.homeomorph 2 _).symm.isEmbedding.comp
      ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).symm.isEmbedding.comp
        ((hermitianProjectiveEmbedding_isEmbedding n).comp
          (ComplexPoint.isEmbedding_map_of_closedImmersion (i ≫ j))))
  have hsemC : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range embC) :=
    projective_subscheme_semialgebraic_image n C j
  have hsemF : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range embF) :=
    projective_subscheme_semialgebraic_image n F (i ≫ j)
  have hcomp : ∀ y : ComplexPoint F, embF y = embC (Point.map i y) := by
    intro y
    show WithLp.toLp 2 (fun k => hermitianProjectiveEmbedding n (Point.map (i ≫ j) y) (e k)) =
      WithLp.toLp 2 (fun k => hermitianProjectiveEmbedding n (Point.map j (Point.map i y)) (e k))
    rw [point_map_comp_over i j y]
  have hrange : Set.range embF = embC '' Set.range (Point.map i) := by
    have h1 : Set.range embF = Set.range (embC ∘ Point.map i) :=
      congrArg Set.range (funext hcomp)
    rw [h1, Set.range_comp]
  have hBclosed : IsClosed (embC '' Set.range (Point.map i)) := by
    rw [← hrange]
    exact (isCompact_range hembF.continuous).isClosed
  refine exists_neighborhoodDeformationRetractionData_of_homeomorph_semialgebraic
    hembC.toHomeomorph (isCompact_range hembC.continuous) hsemC ?_ ?_ hBclosed ?_
  · exact Set.image_subset_range _ _
  · rw [← hrange]
    exact hsemF
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Point.map i y, Set.mem_range_self y, by
        rw [Topology.IsEmbedding.toHomeomorph_apply_coe]⟩
    · rintro ⟨z, ⟨y, rfl⟩, hz⟩
      rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at hz
      have hz2 : hembC.toHomeomorph (Point.map i y) = hembC.toHomeomorph x := by
        apply Subtype.ext
        rw [Topology.IsEmbedding.toHomeomorph_apply_coe,
          Topology.IsEmbedding.toHomeomorph_apply_coe]
        exact hz
      have hx : Point.map i y = x := hembC.toHomeomorph.injective hz2
      exact ⟨y, hx⟩

end HodgeAtoms
