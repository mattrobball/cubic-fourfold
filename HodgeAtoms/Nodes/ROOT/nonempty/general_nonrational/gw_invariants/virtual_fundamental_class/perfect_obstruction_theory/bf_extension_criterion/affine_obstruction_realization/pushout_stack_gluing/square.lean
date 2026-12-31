module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.fiber_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.pasting

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck Bicategory

namespace HodgeAtoms.Stack

universe u v w z

public section

set_option backward.isDefEq.respectTransparency false in
/-- At a test object the overlap square for modifications is equivalent to the
commuting square of their induced arrows in the total category. -/
theorem mapTotalFiber_square {C : Type u} [Category.{v} C]
    {A D D' E F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}
    {φ : A ⟶ D} {ι : A ⟶ D'} {β : D ⟶ E} {α : D' ⟶ E}
    (h : φ ≫ β = ι ≫ α)
    (x : A.CoGrothendieck) (z : D.CoGrothendieck) (y : D'.CoGrothendieck)
    (t : E.CoGrothendieck)
    (f : (map φ).obj x ⟶ z) (i : (map ι).obj x ⟶ y)
    (b : (map β).obj z ⟶ t) (a : (map α).obj y ⟶ t)
    (w : f.base ≫ b.base = i.base ≫ a.base)
    (sub : ∀ j k : E.obj ⟨op x.base⟩, Subsingleton (j ⟶ k))
    (gpd : IsGroupoid (F.obj ⟨op x.base⟩))
    {q : E ⟶ F} {r : D ⟶ F} {s : D' ⟶ F}
    (e : β ≫ q ≅ r) (d : α ≫ q ≅ s) (γ : φ ≫ r ≅ ι ≫ s) :
    let ev := fun {p p' : A ⟶ F} (m : p ⟶ p') =>
      (m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber
    ev ((whiskerLeftIso φ e).inv ≫ (associator φ β q).inv ≫
      (whiskerRightIso (eqToIso h) q).hom ≫ (associator ι α q).hom) =
      ev (γ.hom ≫ (whiskerLeftIso ι d).inv) ↔
    (((map r).map f).fiber ≫
      (F.map f.base.op.toLoc).toFunctor.map
        ((e.inv.as.app ⟨op z.base⟩).toNatTrans.app z.fiber ≫ ((map q).map b).fiber) ≫
      (F.mapComp b.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
        ((q.app ⟨op t.base⟩).toFunctor.obj t.fiber)) ≫
      eqToHom (congrArg (fun k : x.base ⟶ t.base =>
        (F.map k.op.toLoc).toFunctor.obj ((q.app ⟨op t.base⟩).toFunctor.obj t.fiber)) w) =
    (ev γ.hom ≫ ((map s).map i).fiber) ≫
      (F.map i.base.op.toLoc).toFunctor.map
        ((d.inv.as.app ⟨op y.base⟩).toNatTrans.app y.fiber ≫ ((map q).map a).fiber) ≫
      (F.mapComp a.base.op.toLoc i.base.op.toLoc).inv.toNatTrans.app
        ((q.app ⟨op t.base⟩).toFunctor.obj t.fiber) := by
  intro ev
  have hval := congrArg (fun k : A ⟶ E => (k.app ⟨op x.base⟩).toFunctor.obj x.fiber) h
  have tr := mapTotalFiber_transport q _ _ t.fiber sub
    ((map β).map f ≫ b) ((map α).map i ≫ a) hval w
  let L := (e.inv.as.app ⟨op x.base⟩).toNatTrans.app
    ((φ.app ⟨op x.base⟩).toFunctor.obj x.fiber)
  let R := (d.inv.as.app ⟨op x.base⟩).toNatTrans.app
    ((ι.app ⟨op x.base⟩).toFunctor.obj x.fiber)
  have hc : ev ((whiskerLeftIso φ e).inv ≫ (associator φ β q).inv ≫
      (whiskerRightIso (eqToIso h) q).hom ≫ (associator ι α q).hom) =
      L ≫ eqToHom (congrArg (q.app ⟨op x.base⟩).toFunctor.obj hval) := by
    change L ≫ 𝟙 _ ≫ ((whiskerRightIso (eqToIso h) q).hom.as.app
      ⟨op x.base⟩).toNatTrans.app x.fiber ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id, eval_whiskerRight_transport]
  rw [hc, mapTotalFiber_triangle β q r e.inv f b, Category.assoc,
    Category.assoc (ev γ.hom), mapTotalFiber_triangle α q s d.inv i a, tr]
  let M := ((map q).map ((map α).map i ≫ a)).fiber
  have : IsIso M := @IsGroupoid.all_isIso _ _ gpd _ _ M
  change _ = ev γ.hom ≫ R ↔ L ≫ _ ≫ M = ev γ.hom ≫ R ≫ M
  rw [← Category.assoc, ← Category.assoc (ev γ.hom) R M, cancel_mono]

end
end HodgeAtoms.Stack
