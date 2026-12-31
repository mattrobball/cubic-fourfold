module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem universalSections_snd_marking
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ j T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T),
    let shr := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)
    let mark := MarkedCurveSections.markingFunctor n j T.as.unop.left
    let Z := ((degreeForgetfulMorphism Y n β).app T).toFunctor.obj ξ
    (((universalSections Y n β j).app T).toFunctor.obj ξ).snd =
      (ULiftHom.up : _ ⥤ ULiftHom.{1} (MarkedCurveSections.Curve n T.as.unop.left)).obj
        (mark.obj (shr.obj Z)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro j T ξ shr mark Z
  rfl

end HodgeAtoms.Stack
