module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_transport

/-!
# The quotient stack on two equivalent sites, from isomorphisms of the sheaves

The equivalence of the total categories of the quotient stacks on two equivalent sites, with the
identification of the sheaves given by isomorphisms of presheaves up to a change of universe.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If an equivalence identifies two topologies, so does its inverse. -/
theorem inv_isDenseSubsite {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (J : GrothendieckTopology C) (J' : GrothendieckTopology C') (H : C ⥤ C') [H.IsEquivalence]
    [h : H.IsDenseSubsite J J'] : H.inv.IsDenseSubsite J' J :=
  haveI : H.asEquivalence.symm.inverse.IsDenseSubsite J J' := h
  inferInstanceAs (H.asEquivalence.symm.functor.IsDenseSubsite J' J)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {A' B' : Sheaf J' AddCommGrpCat.{max w w'}} {d' : A' ⟶ B'}

/-- Let `H` be an equivalence which identifies two topologies, and let the sheaves `A`, `B` be, up to
a change of universe, the sheaves `A'`, `B'` along `H`, compatibly with the maps `d` and `d'`. Then
the total categories of the quotient stacks `[B/A]` and `[B'/A']` are equivalent over `H`, by a
functor which carries points and changes their values by the identification of `B` with `B'`. -/
theorem exists_quotient_total_equivalence_of_iso (H : C ⥤ C') [H.IsEquivalence]
    [H.IsDenseSubsite J J']
    (c₀ : A.obj ⋙ AddCommGrpCat.uliftFunctor.{w'} ≅ H.op ⋙ A'.obj)
    (c₁ : B.obj ⋙ AddCommGrpCat.uliftFunctor.{w'} ≅ H.op ⋙ B'.obj)
    (hd : Functor.whiskerRight d.hom AddCommGrpCat.uliftFunctor.{w'} ≫ c₁.hom =
      c₀.hom ≫ Functor.whiskerLeft H.op d'.hom) :
    ∃ (Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
        (abelianQuotientStack J' A' B' d').CoGrothendieck)
      (β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ H),
      Φ.IsEquivalence ∧
        PreservesQuotientPoints Φ β (fun x b => c₁.hom.app (op x) (ULift.up b)) := by
  have := inv_isDenseSubsite J J' H
  let e₀ (S : C) : A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S)) :=
    AddEquiv.ulift.symm.trans (c₀.app (op S)).addCommGroupIsoToAddEquiv
  let e₁ (S : C) : B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S)) :=
    AddEquiv.ulift.symm.trans (c₁.app (op S)).addCommGroupIsoToAddEquiv
  have h₀ (S : C) (a : A.obj.obj (op S)) : e₀ S a = c₀.hom.app (op S) (ULift.up a) := rfl
  have h₁ (S : C) (b : B.obj.obj (op S)) : e₁ S b = c₁.hom.app (op S) (ULift.up b) := rfl
  exact exists_quotient_total_equivalence_points H e₀
    (fun f a => (h₀ _ _).trans (ConcreteCategory.congr_hom (c₀.hom.naturality f.op) (ULift.up a)))
    e₁ (fun f b => (h₁ _ _).trans
      (ConcreteCategory.congr_hom (c₁.hom.naturality f.op) (ULift.up b)))
    (fun S a => ConcreteCategory.congr_hom (NatTrans.congr_app hd (op S)) (ULift.up a))

end HodgeAtoms.Stack
