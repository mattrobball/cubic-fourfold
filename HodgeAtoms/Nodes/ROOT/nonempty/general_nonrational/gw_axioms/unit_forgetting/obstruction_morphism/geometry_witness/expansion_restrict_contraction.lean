module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a chart contraction along a further pullback keeps track of the
contraction on the pullback of the prestable map. -/
@[blueprint "HodgeAtoms.Stack.expansion_restrict_contraction"]
theorem expansion_restrict_contraction {S U T Z : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (f : U ⟶ S)
    (q : Z ⟶ U) (F : PrestableMap q n)
    (a : A.pullback f ≅ MarkedCurveFamily.ofPointed F.curve)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (p : yoneda.obj Z ⟶ W) (c : A.space.left.obj ⟶ W)
    (ha : a.hom.1.left.hom ≫ yoneda.map F.map ≫ p =
      pullback.fst A.space.hom.hom (yoneda.map f) ≫ c)
    (g : T ⟶ U) (t : T ⟶ S)
    (b : A.pullback t ≅ MarkedCurveFamily.ofPointed (F.curve.pullback g))
    (hb : b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
        a.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map f) =
      pullback.fst A.space.hom.hom (yoneda.map t)) :
    b.hom.1.left.hom ≫ yoneda.map (F.pullback g).map ≫
      yoneda.map (pullback.fst q g) ≫ p =
        pullback.fst A.space.hom.hom (yoneda.map t) ≫ c := by
  have he : yoneda.map (F.pullback g).map ≫ yoneda.map (pullback.fst q g) ≫ p =
      yoneda.map (pullback.fst F.curve.toBase g) ≫ yoneda.map F.map ≫ p := by
    exact (yoneda.map_comp_assoc (F.pullback g).map (pullback.fst q g) p).symm.trans
      ((congrArg (fun h => yoneda.map h ≫ p) (F.pullback_map_fst g)).trans
        (yoneda.map_comp_assoc (pullback.fst F.curve.toBase g) F.map p))
  have hinv : a.inv.1.left.hom ≫ a.hom.1.left.hom = 𝟙 (yoneda.obj F.curve.total) := by
    have h := congrArg (fun m : MarkedCurveFamily.ofPointed F.curve ⟶
        MarkedCurveFamily.ofPointed F.curve => m.1.left.hom) a.inv_hom_id
    exact h
  have step1 :
      b.hom.1.left.hom ≫ yoneda.map (F.pullback g).map ≫
          yoneda.map (pullback.fst q g) ≫ p =
        b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          yoneda.map F.map ≫ p := by
    rw [he]
  have step2 :
      b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          yoneda.map F.map ≫ p =
        b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫ (a.hom.1.left.hom ≫ yoneda.map F.map ≫ p) := by
    rw [← Category.assoc (a.inv.1.left.hom) (a.hom.1.left.hom)
      (yoneda.map F.map ≫ p), hinv]
    exact (congrArg (fun h => b.hom.1.left.hom ≫
      yoneda.map (pullback.fst F.curve.toBase g) ≫ h)
      (Category.id_comp (yoneda.map F.map ≫ p))).symm
  have step3 :
      b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫ (a.hom.1.left.hom ≫ yoneda.map F.map ≫ p) =
        b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫
            (pullback.fst A.space.hom.hom (yoneda.map f) ≫ c) := by
    rw [ha]
  have step4 :
      b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫
            (pullback.fst A.space.hom.hom (yoneda.map f) ≫ c) =
        (b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫
            pullback.fst A.space.hom.hom (yoneda.map f)) ≫ c := by
    simp only [Category.assoc]
  have step5 :
      (b.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) ≫
          a.inv.1.left.hom ≫
            pullback.fst A.space.hom.hom (yoneda.map f)) ≫ c =
        pullback.fst A.space.hom.hom (yoneda.map t) ≫ c := by
    rw [hb]
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

end HodgeAtoms.Stack
