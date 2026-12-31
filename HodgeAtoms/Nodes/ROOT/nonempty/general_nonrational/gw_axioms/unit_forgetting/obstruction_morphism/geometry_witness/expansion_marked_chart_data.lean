module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The marked chart data of an old marked curve family after a chart identification:
the projection from the pointed total space gives a pullback square over the base,
and it is compatible with all markings. -/
theorem expansion_marked_chart_data {S T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (g : T ⟶ S)
    (Q : PointedPrestableFamily T n)
    (b : A.pullback g ≅ MarkedCurveFamily.ofPointed Q) :
    let p : yoneda.obj Q.total ⟶ A.space.left.obj :=
      b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g)
    IsPullback p (yoneda.map Q.toBase) A.space.hom.hom (yoneda.map g) ∧
      ∀ j, yoneda.map (Q.marking j) ≫ p = yoneda.map g ≫ (A.marking j).hom := by
  dsimp only
  let p : yoneda.obj Q.total ⟶ A.space.left.obj :=
    b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g)
  have hbase : b.inv.1.left.hom ≫
      pullback.snd A.space.hom.hom (yoneda.map g) = yoneda.map Q.toBase :=
    congrArg InducedCategory.Hom.hom (Over.w b.inv.1)
  have hcomm : CommSq p (yoneda.map Q.toBase) A.space.hom.hom (yoneda.map g) := by
    refine ⟨?_⟩
    dsimp only [p]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hbase]
  let z : yoneda.obj Q.total ≅ pullback A.space.hom.hom (yoneda.map g) :=
    { hom := b.inv.1.left.hom
      inv := b.hom.1.left.hom
      hom_inv_id := by
        have h := congrArg (fun f : MarkedCurveFamily.ofPointed Q ⟶
            MarkedCurveFamily.ofPointed Q => f.1.left.hom) b.inv_hom_id
        exact h
      inv_hom_id := by
        have h := congrArg (fun f : (A.pullback g) ⟶ (A.pullback g) =>
            f.1.left.hom) b.hom_inv_id
        exact h }
  refine ⟨IsPullback.of_iso_pullback hcomm z (by rfl) hbase, fun j => ?_⟩
  have hmark : yoneda.map (Q.marking j) ≫ b.inv.1.left.hom =
      ((A.pullback g).marking j).hom := by
    have h := congrArg InducedCategory.Hom.hom (b.inv.2 j)
    exact h
  have hpullmark : ((A.pullback g).marking j).hom ≫
      pullback.fst A.space.hom.hom (yoneda.map g) =
      yoneda.map g ≫ (A.marking j).hom := by
    simp only [MarkedCurveFamily.pullback, ObjectProperty.homMk_hom,
      ObjectProperty.FullSubcategory.comp_hom, AlgSpace.ofScheme_map_hom]
    erw [pullback.lift_fst]
  rw [← Category.assoc, hmark, hpullmark]

end HodgeAtoms.Stack
