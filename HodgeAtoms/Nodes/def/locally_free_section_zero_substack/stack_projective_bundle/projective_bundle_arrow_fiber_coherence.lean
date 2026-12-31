module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Bicategory

namespace HodgeAtoms.Stack

universe u v u₁ v₁

set_option backward.isDefEq.respectTransparency false in
/-- Fibre coherence for an arrow in a contravariant Grothendieck construction. -/
@[blueprint "projective_bundle_arrow_fiber_coherence"]
theorem projectiveBundleArrowFiberCoherence {C : Type u} [Category.{v, u} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}}
    {x' x : F.CoGrothendieck} (a : x' ⟶ x)
    {B B' : C} (f : B' ⟶ B) (z : B ⟶ x'.base) :
    (F.map (Quiver.Hom.op (f ≫ z)).toLoc).toFunctor.map a.fiber ≫
        (F.mapComp a.base.op.toLoc (Quiver.Hom.op (f ≫ z)).toLoc).inv.toNatTrans.app
          x.fiber ≫
        (F.map₂ (α_ a.base.op.toLoc (Quiver.Hom.op z).toLoc
          (Quiver.Hom.op f).toLoc).inv).toNatTrans.app x.fiber ≫
        (F.mapComp (a.base.op.toLoc ≫ (Quiver.Hom.op z).toLoc)
          (Quiver.Hom.op f).toLoc).hom.toNatTrans.app
          x.fiber =
      (F.mapComp (Quiver.Hom.op z).toLoc (Quiver.Hom.op f).toLoc).hom.toNatTrans.app x'.fiber ≫
        (F.map (Quiver.Hom.op f).toLoc).toFunctor.map
          ((F.map (Quiver.Hom.op z).toLoc).toFunctor.map a.fiber) ≫
        (F.map (Quiver.Hom.op f).toLoc).toFunctor.map
          ((F.mapComp a.base.op.toLoc (Quiver.Hom.op z).toLoc).inv.toNatTrans.app
            x.fiber) := by
  have key : ∀ {a b c d : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
      {X : ↑(F.obj b)} {Y : ↑(F.obj a)} (u : X ⟶ (F.map f).toFunctor.obj Y),
      (F.map (g ≫ h)).toFunctor.map u ≫
        (F.mapComp f (g ≫ h)).inv.toNatTrans.app Y ≫
        (F.map₂ (α_ f g h).inv).toNatTrans.app Y ≫
        (F.mapComp (f ≫ g) h).hom.toNatTrans.app Y =
      (F.mapComp g h).hom.toNatTrans.app X ≫
        (F.map h).toFunctor.map ((F.map g).toFunctor.map u) ≫
        (F.map h).toFunctor.map ((F.mapComp f g).inv.toNatTrans.app Y) := by
    intro a b c d f g h X Y u
    have hassoc := F.mapComp_assoc_right_hom_app f g h Y
    have hnat := (F.mapComp g h).hom.toNatTrans.naturality u
    apply (cancel_mono ((F.map h).toFunctor.map
      ((F.mapComp f g).hom.toNatTrans.app Y))).mp
    simp only [Category.assoc, ← hassoc, ← Functor.map_comp]
    simp [hnat]
  exact key a.base.op.toLoc (Quiver.Hom.op z).toLoc (Quiver.Hom.op f).toLoc a.fiber

end HodgeAtoms.Stack
