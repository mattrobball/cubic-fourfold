module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

/-! # Arrows of families given by a transformation into the small stack of marked families -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {n : ℕ}

/-- The arrow of large families is the small arrow, read back through the shrinking of the
morphism sets. -/
theorem map_liftToFamilies_fiber {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n))
    {x y : (F.comp catULift.{1}).CoGrothendieck} (f : x ⟶ y) :
    ((Pseudofunctor.CoGrothendieck.map
      (liftStrongTrans.{1} j ≫ markedCurveStackLiftToFamilies n S)).map f).fiber =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op x.base.left⟩)).map
        ((j.app ⟨op x.base⟩).toFunctor.map f.fiber.down ≫
          (j.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber) := by
  let I := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op x.base.left⟩)
  have hn : ((liftStrongTrans.{1} j ≫ markedCurveStackLiftToFamilies n S).naturality
      f.base.op.toLoc).hom.toNatTrans.app y.fiber =
      I.map ((j.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber) := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    refine (Category.comp_id _).trans ?_
    exact congrArg (fun t => I.map t) (liftStrongTrans_naturality_hom_down j f.base.op.toLoc y.fiber)
  change I.map ((j.app ⟨op x.base⟩).toFunctor.map f.fiber.down) ≫ _ = _
  rw [hn]
  exact (I.map_comp _ _).symm

end HodgeAtoms.Stack
