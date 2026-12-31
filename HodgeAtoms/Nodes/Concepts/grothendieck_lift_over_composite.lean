module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport_laws
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A diagram in an indexed total category whose projection factors
through a base functor lifts to the total category of the restriction.
The lifted fibre arrows are the given fibre arrows with marked endpoints. -/
@[blueprint "grothendieck_lift_over_composite"]
def grothendieckLiftOverComposite {C : Type u₁} [Category.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] {D : Type u₃} [Category.{v₃} D]
    (A : LocallyDiscrete C ⥤ᵖ Cat.{v₄,u₄}) (j : B ⥤ C) (p : D ⥤ B)
    (L : D ⥤ A.Grothendieck) (h : L ⋙ Pseudofunctor.Grothendieck.forget A = p ⋙ j) :
    let P := j.toPseudofunctor.comp A
    { V : D ⥤ P.Grothendieck // V ⋙ Pseudofunctor.Grothendieck.forget P = p } := by
  intro P
  let b := p ⋙ j
  let mark (x : D) := congrArg (fun c : C => A.obj ⟨c⟩) (Functor.congr_obj h x)
  let T (x : D) := (eqToHom (mark x)).toFunctor.obj (L.obj x).fiber
  let w {x y : D} (f : x ⟶ y) := markedGrothendieckTransport L b h f
  have laws := private_decl% (markedGrothendieckTransportLaws L b h)
  refine ⟨{ obj := fun x => ⟨p.obj x, T x⟩
            map := fun f => ⟨p.map f, w f⟩
            map_id := ?_, map_comp := ?_ }, rfl⟩
  · intro x
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (p.map_id x) ?_
    change eqToHom _ ≫ w (𝟙 x) =
      (A.map₂ (j.toPseudofunctor.mapId ⟨p.obj x⟩).hom ≫
        (A.mapId ⟨j.obj (p.obj x)⟩).hom).toNatTrans.app (T x)
    have unit : (j.toPseudofunctor.mapId ⟨p.obj x⟩).hom =
        eqToHom (congrArg (fun a => a.toLoc) (j.map_id (p.obj x))) := Subsingleton.elim _ _
    rw [show w (𝟙 x) = _ from laws.1 x]
    simp only [unit, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app,
      ← Category.assoc, eqToHom_trans]
    rfl
  · intro x y z f g
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (p.map_comp f g) ?_
    change eqToHom _ ≫ w (f ≫ g) =
      (A.map₂ (j.toPseudofunctor.mapComp (p.map f).toLoc (p.map g).toLoc).hom ≫
        (A.mapComp (b.map f).toLoc (b.map g).toLoc).hom).toNatTrans.app (T x) ≫
        (A.map (b.map g).toLoc).toFunctor.map (w f) ≫ w g
    have comp : (j.toPseudofunctor.mapComp (p.map f).toLoc (p.map g).toLoc).hom =
        eqToHom (congrArg (fun a => a.toLoc) (j.map_comp (p.map f) (p.map g))) := Subsingleton.elim _ _
    rw [show w (f ≫ g) = _ from laws.2 f g]
    simp only [comp, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app,
      Category.assoc, eqToHom_trans_assoc]
    rfl

end HodgeAtoms
