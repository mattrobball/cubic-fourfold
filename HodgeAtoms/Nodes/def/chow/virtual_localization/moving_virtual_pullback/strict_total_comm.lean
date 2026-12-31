module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe w w'

/-- Check commutativity over commuting base arrows using the two reindexing functors. -/
theorem strictTotal_comm_of_precomp {C : Type*} [Category* C] (K : Cᵒᵖ ⥤ Cat.{w,w'})
    (X : (strictPseudofunctor K).CoGrothendieck) (f g : X.base ⟶ X.base)
    (hfg : f ≫ g = g ≫ f)
    (T A : K.obj (op X.base) ⥤ K.obj (op X.base))
    (hT : (K.map f.op).toFunctor = T) (hA : (K.map g.op).toFunctor = A)
    (t : X.fiber ⟶ T.obj X.fiber)
    (h : ∀ a : X.fiber ⟶ A.obj X.fiber,
      ∃ e : T.obj (A.obj X.fiber) = A.obj (T.obj X.fiber),
        (t ≫ T.map a) ≫ eqToHom e = a ≫ A.map t)
    (m : X ⟶ X) (hm : m.base = g) :
    let n : X ⟶ X := ⟨f, t ≫ eqToHom (Functor.congr_obj hT.symm X.fiber)⟩
    n ≫ m = m ≫ n := by
  subst T A
  rcases m with ⟨b, a⟩
  change b = g at hm
  subst b
  obtain ⟨e, he⟩ := h a
  dsimp only
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hfg
  change (t ≫ 𝟙 _) ≫ (K.map f.op).toFunctor.map a ≫
      ((strictPseudofunctor K).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app X.fiber =
    (a ≫ (K.map g.op).toFunctor.map (t ≫ 𝟙 _) ≫
      ((strictPseudofunctor K).mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app X.fiber) ≫ _
  erw [Category.comp_id t, strictPseudofunctor_mapComp_inv_app K g.op f.op X.fiber,
    strictPseudofunctor_mapComp_inv_app K f.op g.op X.fiber]
  erw [← Category.assoc a, Category.assoc (a ≫ _), eqToHom_trans,
    ← he, Category.assoc (t ≫ _), eqToHom_trans, Category.assoc t]
  rfl

end HodgeAtoms.Stack
