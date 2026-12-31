module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Total-space maps of arrows in the marked curve stack compose. -/
theorem markedLift_arrow_comp {n : ℕ} {x y z : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y) (s : y ⟶ z) :
    (familyHom (t ≫ s).fiber).left.hom ≫
        pullback.fst (familyOf z.fiber).space.hom.hom (AlgSpace.ofScheme.map (t ≫ s).base).hom =
      ((familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) ≫
      ((familyHom s.fiber).left.hom ≫
        pullback.fst (familyOf z.fiber).space.hom.hom (AlgSpace.ofScheme.map s.base).hom) := by
  let F := markedCurveStack.{u} n
  let c := F.mapComp s.base.op.toLoc t.base.op.toLoc
  have h : (t ≫ s).fiber ≫ c.hom.toNatTrans.app z.fiber =
      t.fiber ≫ (F.map t.base.op.toLoc).toFunctor.map s.fiber := by
    have hc : c.inv.toNatTrans.app z.fiber ≫ c.hom.toNatTrans.app z.fiber = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app z.fiber) c.inv_hom_id
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc, Category.assoc]
    erw [hc, Category.comp_id]
  have he := familyHom_mapCompHom_fst n s.base t.base (t.base ≫ s.base) rfl rfl z.fiber
  erw [Pseudofunctor.mapComp'_eq_mapComp] at he
  have hm := familyHom_restrict_fst n t.base s.fiber
  erw [← he, ← Category.assoc, ← familyHom_comp_left_hom_aux, h, familyHom_comp_left_hom_aux]
  erw [Category.assoc, ← Category.assoc (familyHom ((F.map t.base.op.toLoc).toFunctor.map s.fiber)).left.hom,
    hm, Category.assoc, Category.assoc]
  rfl

end HodgeAtoms.Stack
