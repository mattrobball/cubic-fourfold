module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The reverse implication of `expansion_marked_chart_lift`: if the section of `d` pulled
back along `yoneda.map g`, composed with `b.hom.1.left.hom`, equals `yoneda.map δ`, then
`yoneda.map δ` followed by `b.inv.1.left.hom` and the first pullback projection is
`yoneda.map g ≫ d.section_`. -/
@[blueprint "HodgeAtoms.Stack.forgettingExpansionSectionProjection"]
theorem forgettingExpansionSectionProjection {S T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (g : T ⟶ S)
    (Q : PointedPrestableFamily T n)
    (b : A.pullback g ≅ MarkedCurveFamily.ofPointed Q)
    (d : SplitEpi A.space.hom.hom) (δ : T ⟶ Q.total)
    (h : (d.pullback (yoneda.map g)).section_ ≫ b.hom.1.left.hom = yoneda.map δ) :
    yoneda.map δ ≫ b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g)
      = yoneda.map g ≫ d.section_ := by
  have hcomp : b.hom.1.left.hom ≫ b.inv.1.left.hom =
      𝟙 ((MarkedCurveFamily.pullback g A).space.left.obj) :=
    congrArg
      (fun f : MarkedCurveFamily.pullback g A ⟶ MarkedCurveFamily.pullback g A => f.1.left.hom)
      b.hom_inv_id
  calc
    yoneda.map δ ≫ b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g)
        = ((d.pullback (yoneda.map g)).section_ ≫ b.hom.1.left.hom) ≫
            b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g) := by rw [h]
    _ = (d.pullback (yoneda.map g)).section_ ≫
          b.hom.1.left.hom ≫ b.inv.1.left.hom ≫
            pullback.fst A.space.hom.hom (yoneda.map g) := by
        rw [Category.assoc]
    _ = (d.pullback (yoneda.map g)).section_ ≫
          pullback.fst A.space.hom.hom (yoneda.map g) := by
        rw [← Category.assoc b.hom.1.left.hom b.inv.1.left.hom
          (pullback.fst A.space.hom.hom (yoneda.map g)), hcomp, Category.id_comp]
    _ = yoneda.map g ≫ d.section_ := SplitEpi.pullback_section_fst d (yoneda.map g)

end HodgeAtoms.Stack
