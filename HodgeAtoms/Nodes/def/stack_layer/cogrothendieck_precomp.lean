module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The functor on contravariant Grothendieck constructions induced by
precomposition along a base functor. -/
@[blueprint "cogrothendieck_precomp"]
def coGrothendieckPrecomp {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) :
    (K.op.toPseudofunctor.comp P).CoGrothendieck ⥤ P.CoGrothendieck where
  obj x := ⟨K.obj x.base, x.fiber⟩
  map f := ⟨K.map f.base, f.fiber⟩
  map_id x := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (K.map_id x.base) ?_
    change ((P.mapId ⟨op (K.obj x.base)⟩).inv ≫
        P.map₂ (K.op.toPseudofunctor.mapId ⟨op x.base⟩).inv).toNatTrans.app x.fiber =
      (P.mapId ⟨op (K.obj x.base)⟩).inv.toNatTrans.app x.fiber ≫ eqToHom _
    have h : (K.op.toPseudofunctor.mapId ⟨op x.base⟩).inv =
        eqToHom (congrArg (fun f => f.op.toLoc) (K.map_id x.base).symm) :=
      Subsingleton.elim _ _
    simp only [h, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app]
  map_comp {x y z} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (K.map_comp f.base g.base) ?_
    change f.fiber ≫ (P.map (K.map f.base).op.toLoc).toFunctor.map g.fiber ≫
        ((P.mapComp (K.map g.base).op.toLoc (K.map f.base).op.toLoc).inv ≫
          P.map₂ (K.op.toPseudofunctor.mapComp g.base.op.toLoc f.base.op.toLoc).inv
          ).toNatTrans.app z.fiber =
      (f.fiber ≫ (P.map (K.map f.base).op.toLoc).toFunctor.map g.fiber ≫
        (P.mapComp (K.map g.base).op.toLoc (K.map f.base).op.toLoc).inv.toNatTrans.app z.fiber) ≫
          eqToHom _
    have h : (K.op.toPseudofunctor.mapComp g.base.op.toLoc f.base.op.toLoc).inv =
        eqToHom (congrArg (fun f => f.op.toLoc) (K.map_comp f.base g.base).symm) :=
      Subsingleton.elim _ _
    simp only [h, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app,
      Category.assoc]

end HodgeAtoms.Stack
