module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space_singular_h4_span
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space_cohomological_cycle_nonzero
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- A smooth projective complex fourfold isomorphic over `ℂ` to `ℙ⁴` has all its rational
degree-four Hodge classes algebraic. -/
@[blueprint "fourfold_hodge_algebraic_projective_space"]
theorem fourfoldHodgeAlgebraic_projectiveSpace
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (e : X.left ≅ _root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
    (he : e.hom ≫ ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) = X.hom) :
    FourfoldHodgeAlgebraic X := by
  letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  obtain ⟨c, hcv⟩ := projectiveSpaceCohomologicalCycleNonzero X e he
  obtain ⟨w, hw⟩ := projectiveSpaceSingularH4Span X e he
  obtain ⟨b, hb⟩ := hw (projectiveCohomologicalClass X 4 2 c)
  have hb0 : b ≠ 0 := by
    intro h0
    apply hcv
    rw [← hb, h0, zero_smul]
  intro y _
  obtain ⟨a, ha⟩ := hw y
  refine ⟨(a * b⁻¹) • c, ?_⟩
  rw [map_smul]
  exact calc (a * b⁻¹) • projectiveCohomologicalClass X 4 2 c
      = (a * b⁻¹) • (b • w) := by rw [hb]
    _ = a • w := by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    _ = y := ha

end HodgeAtoms
