module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Stack.transport_public.transportMap
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.nested_comparison_outer_cell

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

open TauCeti.Stack.twoFiberProduct in
/-- On a fixed fibre, pasting the iterated lift gives the change-of-base functor whenever the
inner cone has the change-of-base component formula. -/
@[blueprint "nested_comparison_transport_iso"]
theorem nestedComparisonTransportIso
    {C : Type u} [Category.{v} C]
    {W X V Y H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    (i : W ⟶ X) (j : V ⟶ Y) (f : W ⟶ V) (p : X ⟶ Y) (t : H ⟶ V)
    (c : (fst.{z, w} f t ≫ i) ≫ p ≅ snd.{z, w} f t ≫ (t ≫ j))
    (s : LocallyDiscrete Cᵒᵖ)
    (e : (f.app s).toFunctor ⋙ (j.app s).toFunctor ≅
      (i.app s).toFunctor ⋙ (p.app s).toFunctor)
    (hc : ∀ x : (TauCeti.Stack.twoFiberProduct.{z, w} f t).obj s,
      (c.hom.as.app s).toNatTrans.app x =
        e.inv.app x.fst ≫ (j.app s).toFunctor.map x.iso.hom) :
    let q := t ≫ j
    let a := fst.{z, w} f t
    let b := snd.{z, w} f t
    let G₀ := lift.{z, w, v, u} p q (a ≫ i) b c
    let E₀ := lift.{z, w, v, u} i (fst.{z, w} p q) a G₀
      (liftCompFst.{z, w, v, u} p q (a ≫ i) b c).symm
    let paste := (CategoricalPullback.pullbackRightPullbackFstEquiv
      (p.app s).toFunctor ((t.app s).toFunctor ⋙ (j.app s).toFunctor)
      (i.app s).toFunctor).functor
    Nonempty ((E₀.app s).toFunctor ⋙ paste ≅
      transportMap e (Iso.refl ((t.app s).toFunctor ⋙ (j.app s).toFunctor))) := by
  intro q a b G₀ E₀ paste
  refine ⟨NatIso.ofComponents
    (fun x ↦ CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) ?_) ?_⟩
  · have hPasted :
        (((E₀.app s).toFunctor ⋙ paste).obj x).iso.hom =
          e.inv.app x.fst ≫ (j.app s).toFunctor.map x.iso.hom := by
      change (p.app s).toFunctor.map
          (liftIso.{z, w, v, u} i (fst.{z, w} p q) a G₀
            (liftCompFst.{z, w, v, u} p q (a ≫ i) b c).symm s x).hom ≫
          (liftIso.{z, w, v, u} p q (a ≫ i) b c s x).hom = _
      rw [nestedComparisonOuterCell i p q a b c s x]
      rw [liftIso_hom]
      exact ((congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)).trans (hc x)
    have hTransport :
        ((transportMap e (Iso.refl ((t.app s).toFunctor ⋙ (j.app s).toFunctor))).obj x).iso.hom =
          e.inv.app x.fst ≫ (j.app s).toFunctor.map x.iso.hom :=
      (transportMap_obj_iso_hom e (Iso.refl _) x).trans (by
        change e.inv.app x.fst ≫ (j.app s).toFunctor.map x.iso.hom ≫ 𝟙 _ = _
        exact congrArg (e.inv.app x.fst ≫ ·) (Category.comp_id _))
    exact ((congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)).trans
      (hTransport.trans (hPasted.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (Functor.map_id _ _).symm))))
  · intro x y m
    exact CategoricalPullback.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end HodgeAtoms.Stack
