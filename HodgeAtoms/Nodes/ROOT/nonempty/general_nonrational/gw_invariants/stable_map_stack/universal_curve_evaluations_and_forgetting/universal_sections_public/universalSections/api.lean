module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Composing the `i`-th universal marked section with the projection of the tautological curve
gives the identity strong transformation on the fixed-degree stable-map stack. -/
theorem universalSections_comp_proj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    universalSections Y n β i ≫ (tautologicalCurve Y n β).2 = 𝟙 M := by
  unfold universalSections
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the transported extra section of `universalSections Y n β i` along the stable-map
morphism yields the `i`-th marking composed with the family map. -/
theorem universalSections_eval_section (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (T : Over (Spec (.of ℂ)))
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op T⟩) :
    letI := degreeStableMapProperty_isClosed Y n β
    let t := ((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ
    yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
        t.fst.obj.of.obj.map =
      ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map := by
  let _ := degreeStableMapProperty_isClosed Y n β
  change yoneda.preimage (yoneda.map (ξ.obj.of.obj.curve.marking i) ≫ 𝟙 _) ≫
      ξ.obj.of.obj.map = _
  rw [Category.comp_id, yoneda.preimage_map]

set_option backward.isDefEq.respectTransparency false in
/-- The transported extra section of `universalSections Y n β i` is the `i`-th marking of the
input stable-map family. -/
theorem universalSections_extraSection_eq_marking (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (T : Over (Spec (.of ℂ)))
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op T⟩) :
    letI := degreeStableMapProperty_isClosed Y n β
    let t := ((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ
    yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) =
      t.fst.obj.of.obj.curve.marking i := by
  let _ := degreeStableMapProperty_isClosed Y n β
  change yoneda.preimage (yoneda.map (ξ.obj.of.obj.curve.marking i) ≫ 𝟙 _) =
    ξ.obj.of.obj.curve.marking i
  rw [Category.comp_id, yoneda.preimage_map]

end HodgeAtoms.Stack
