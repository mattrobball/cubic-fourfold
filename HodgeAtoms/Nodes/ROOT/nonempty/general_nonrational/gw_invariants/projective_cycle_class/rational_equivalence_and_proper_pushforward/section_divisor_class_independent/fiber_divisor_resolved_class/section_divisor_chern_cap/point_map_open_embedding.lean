module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Topology

namespace HodgeAtoms

/-- The map on complex points induced by an open immersion of complex schemes over `Spec ℂ`
is an open embedding, with range the analytic open subspace (the complex points whose underlying
scheme point lies in the image open). -/
theorem pointMap_isOpenEmbedding_and_range
    {V Z : Over (Spec (CommRingCat.of ℂ))} (a : Z ⟶ V)
    [IsOpenImmersion a.left] :
    Topology.IsOpenEmbedding (Point.map a) ∧
      Set.range (Point.map a) = Point.overOpen a.left.opensRange := by
  obtain ⟨eIso, heq⟩ : ∃ e : Z ≅ ComplexPoint.openScheme V a.left.opensRange,
      e.hom ≫ ComplexPoint.openInclusion V a.left.opensRange = a := by
    refine ⟨⟨Over.homMk a.left.isoOpensRange.hom (by
        show a.left.isoOpensRange.hom ≫ (a.left.opensRange.ι ≫ V.hom) = Z.hom
        rw [← CategoryTheory.Category.assoc,
          AlgebraicGeometry.Scheme.Hom.isoOpensRange_hom_ι]
        exact a.w),
      Over.homMk a.left.isoOpensRange.inv (by
        show a.left.isoOpensRange.inv ≫ Z.hom = a.left.opensRange.ι ≫ V.hom
        rw [← a.w, ← CategoryTheory.Category.assoc,
          AlgebraicGeometry.Scheme.Hom.isoOpensRange_inv_comp]), ?_, ?_⟩, ?_⟩
    · apply CategoryTheory.Over.OverMorphism.ext
      exact CategoryTheory.Iso.hom_inv_id a.left.isoOpensRange
    · apply CategoryTheory.Over.OverMorphism.ext
      exact CategoryTheory.Iso.inv_hom_id a.left.isoOpensRange
    apply CategoryTheory.Over.OverMorphism.ext
    exact AlgebraicGeometry.Scheme.Hom.isoOpensRange_hom_ι a.left
  have hcomp : ∀ w : ComplexPoint Z, Point.map a w =
      Point.map (ComplexPoint.openInclusion V a.left.opensRange) (Point.map eIso.hom w) := by
    intro w
    rw [← Point.map_comp_apply, heq]
  refine ⟨?_, ?_⟩
  · rw [funext hcomp]
    exact (ComplexPoint.isOpenEmbedding_map_open V a.left.opensRange).comp
      (Point.isoMapHomeomorph eIso).isOpenEmbedding
  · ext y
    constructor
    · rintro ⟨w, rfl⟩
      show (Point.map a w).underlying ∈ a.left.opensRange
      rw [Point.underlying_map]
      exact ⟨w.underlying, rfl⟩
    · intro hy
      obtain ⟨w', hw'⟩ := (ComplexPoint.openEquiv V a.left.opensRange).surjective ⟨y, hy⟩
      refine ⟨Point.map eIso.inv w', ?_⟩
      rw [hcomp, ← Point.map_comp_apply eIso.inv eIso.hom w', CategoryTheory.Iso.inv_hom_id,
        Point.map_id]
      have h2 := congrArg Subtype.val hw'
      simpa using h2

end HodgeAtoms
