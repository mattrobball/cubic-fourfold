module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.projective_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The product and each matching target obtained by pasting a product
square are again smooth projective varieties with the sum dimension. -/
theorem bigJFixed_product_target (L U : SmoothProjectiveComplexVariety)
    {D m : ℕ} [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension m U.over.hom]
    {W : Over S} (l : W ⟶ L.over) (s : W ⟶ U.over)
    (h : IsPullback l.left s.left L.over.hom U.over.hom) :
    AlgebraicGeometry.IsIntegral W.left ∧ IsProjective W.hom ∧
    SmoothOfRelativeDimension (D + m) W.hom ∧
    SmoothOfRelativeDimension m l.left ∧ SmoothOfRelativeDimension D s.left ∧
    IsProper l.left ∧ IsProper s.left := by
  have hl : SmoothOfRelativeDimension m l.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := m)).of_isPullback h.flip inferInstance
  have hs : SmoothOfRelativeDimension D s.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := D)).of_isPullback h inferInstance
  refine ⟨isIntegral_of_iso h.isoPullback.symm, ?_, ?_, hl, hs, ?_, ?_⟩
  · have hp := (isProjective_pullback_fst L.over.hom U.over.hom).2 inferInstance
    have hp' := isProjective_comp_iso h.isoPullback (isProjective_comp hp (inferInstance : IsProjective L.over.hom))
    rwa [← Category.assoc, h.isoPullback_hom_fst, Over.w] at hp'
  · have hh := smoothOfRelativeDimension_comp D m s.left U.over.hom
    rwa [Over.w] at hh
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsProper) h.flip inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsProper) h inferInstance

end HodgeAtoms
