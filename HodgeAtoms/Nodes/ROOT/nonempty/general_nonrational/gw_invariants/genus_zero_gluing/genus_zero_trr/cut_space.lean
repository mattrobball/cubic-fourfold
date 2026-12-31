module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_first_chern_data
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.WeilCohomology

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The matched power, presented as a product of the left power and the
non-node tail of the right power, is smooth integral projective. -/
@[blueprint "HodgeAtoms.trrCutProduct_space"]
theorem trrCutProduct_space {L Z P : Over (Spec (.of ℂ))} (d f : ℕ)
    [AlgebraicGeometry.IsIntegral L.left] [SmoothOfRelativeDimension d L.hom] [IsProjective L.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [SmoothOfRelativeDimension f Z.hom] [IsProjective Z.hom]
    (l : P ⟶ L) (t : P ⟶ Z) (h : IsPullback l.left t.left L.hom Z.hom) :
    AlgebraicGeometry.IsIntegral P.left ∧ SmoothOfRelativeDimension (d + f) P.hom ∧
      IsProjective P.hom := by
  have hw : h.isoPullback.hom ≫ pullback.fst L.hom Z.hom ≫ L.hom = P.hom := by
    rw [← Category.assoc, h.isoPullback_hom_fst, Over.w]
  refine ⟨AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv, ?_, ?_⟩
  · have : SmoothOfRelativeDimension (f + d) (pullback.fst L.hom Z.hom ≫ L.hom) :=
      smoothOfRelativeDimension_comp f d _ _
    rw [← hw, show d + f = 0 + (f + d) by omega]
    exact smoothOfRelativeDimension_comp 0 (f + d) _ _
  · let X : (SmoothProjectiveScheme ℂ).FullSubcategory :=
      ⟨L, SmoothOfRelativeDimension.smooth d _, stacksIsProjective_of_isProjective L.hom⟩
    let Y : (SmoothProjectiveScheme ℂ).FullSubcategory :=
      ⟨Z, SmoothOfRelativeDimension.smooth f _, stacksIsProjective_of_isProjective Z.hom⟩
    have hp : IsProjective (pullback.fst L.hom Z.hom ≫ L.hom) :=
      BettiWeil.bettiIsProjective (SmoothProjectiveScheme.prod X Y)
    obtain ⟨Q⟩ := hp.nonempty_presentation
    let _ := Q.isClosedImmersion
    refine ⟨⟨{ ambientDimension := Q.ambientDimension
               immersion := h.isoPullback.hom ≫ Q.immersion
               immersion_toBase := ?_ }⟩⟩
    rw [Category.assoc, Q.immersion_toBase, hw]

end HodgeAtoms
