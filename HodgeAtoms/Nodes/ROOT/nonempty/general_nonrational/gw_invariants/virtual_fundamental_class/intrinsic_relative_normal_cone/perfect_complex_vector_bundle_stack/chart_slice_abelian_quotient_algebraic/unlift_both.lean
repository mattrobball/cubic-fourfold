module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u

attribute [local instance] CategoryTheory.uliftCategory

/-- A strong transformation between the object-and-hom universe lifts of two pseudofunctors,
with equivalence components, comes from one between the pseudofunctors themselves, again with
equivalence components. -/
@[blueprint "csa_unlift_both"]
theorem exists_strongTrans_of_universeLift_both {C : Type u} [Category.{v} C]
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1}}
    (η : (P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
      (Q.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2})
    (hη : ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence) :
    ∃ η₀ : P ⟶ Q, ∀ U : C, (η₀.app ⟨op U⟩).toFunctor.IsEquivalence := by
  let ηmid : (P.comp catObjectULift.{2, 0, 1}) ⟶ (Q.comp catObjectULift.{2, 0, 1}) :=
    unliftStrongTrans η
  have keyMid : ∀ {C D : Type 2} [Category.{0} C] [Category.{0} D]
      (H : ULiftHom.{1} C ⥤ ULiftHom.{1} D) (hH : H.IsEquivalence),
      (unliftCatFunctor H).IsEquivalence := by
    intro C D _ _ H hH
    haveI := hH
    exact ((ULiftHom.equiv.trans H.asEquivalence).trans
      ULiftHom.equiv.symm).isEquivalence_functor
  have hηmid : ∀ t : C, (ηmid.app ⟨op t⟩).toFunctor.IsEquivalence := by
    intro t
    exact keyMid (C := ULift.{2} ((P.obj ⟨op t⟩))) (D := ULift.{2} ((Q.obj ⟨op t⟩)))
      (η.app ⟨op t⟩).toFunctor (hη t)
  haveI : ∀ {C : Type 1} [Category.{0} C], (ULift.downFunctor (C := C)).Faithful :=
    fun {C} _ => ULift.equivalence.symm.isEquivalence_functor.faithful
  have hcatmap : ∀ {C D : Cat.{0, 1}} (F : C ⟶ D),
      (catObjectULift.{2, 0, 1}.map F).toFunctor =
        ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor := fun F => rfl
  have hcatmap₂ : ∀ {C D : Cat.{0, 1}} {F G : C ⟶ D} (α : F ⟶ G),
      (catObjectULift.{2, 0, 1}.map₂ α).toNatTrans =
        Functor.whiskerLeft ULift.downFunctor (Functor.whiskerRight α.toNatTrans ULift.upFunctor) :=
    fun α => rfl
  have hcompmapIdP : ∀ a : LocallyDiscrete Cᵒᵖ,
      ((P.comp catObjectULift.{2, 0, 1}).mapId a).hom.toNatTrans =
        ((catObjectULift.{2, 0, 1}.map₂Iso (P.mapId a)).hom.toNatTrans ≫
          (catObjectULift.{2, 0, 1}.mapId (P.obj a)).hom.toNatTrans) := fun a => rfl
  have hcompmapIdQ : ∀ a : LocallyDiscrete Cᵒᵖ,
      ((Q.comp catObjectULift.{2, 0, 1}).mapId a).hom.toNatTrans =
        ((catObjectULift.{2, 0, 1}.map₂Iso (Q.mapId a)).hom.toNatTrans ≫
          (catObjectULift.{2, 0, 1}.mapId (Q.obj a)).hom.toNatTrans) := fun a => rfl
  have hcompmapCompP : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
      ((P.comp catObjectULift.{2, 0, 1}).mapComp f g).hom.toNatTrans =
        ((catObjectULift.{2, 0, 1}.map₂Iso (P.mapComp f g)).hom.toNatTrans ≫
          (catObjectULift.{2, 0, 1}.mapComp (P.map f) (P.map g)).hom.toNatTrans) :=
    fun f g => rfl
  have hcompmapCompQ : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
      ((Q.comp catObjectULift.{2, 0, 1}).mapComp f g).hom.toNatTrans =
        ((catObjectULift.{2, 0, 1}.map₂Iso (Q.mapComp f g)).hom.toNatTrans ≫
          (catObjectULift.{2, 0, 1}.mapComp (Q.map f) (Q.map g)).hom.toNatTrans) :=
    fun f g => rfl
  have hcatmapId : ∀ {C : Cat.{0, 1}} (z : ULift.{2} C),
      (catObjectULift.{2, 0, 1}.mapId C).hom.toNatTrans.app z = 𝟙 z := fun z => rfl
  have hcatmapComp : ∀ {C D E : Cat.{0, 1}} (F : C ⟶ D) (G : D ⟶ E) (z : ULift.{2} C),
      (catObjectULift.{2, 0, 1}.mapComp F G).hom.toNatTrans.app z = eqToHom rfl := fun F G z => rfl
  set_option backward.isDefEq.respectTransparency false in
  let η0 : P ⟶ Q :=
    { app := fun a =>
        (ULift.upFunctor ⋙ (ηmid.app a).toFunctor ⋙ ULift.downFunctor).toCatHom
      naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => ULift.downFunctor.mapIso ((Cat.Hom.toNatIso (ηmid.naturality f)).app (ULift.up x)))
        (fun {x y} g =>
          NatTrans.naturality (Cat.Hom.toNatIso (ηmid.naturality f)).hom g))
      naturality_naturality := fun {a b} {f g : a ⟶ b} θ => by
        ext x
        exact ULift.downFunctor.map_injective
          (congrArg (fun τ => τ.toNatTrans.app (ULift.up x))
            (ηmid.naturality_naturality θ))
      naturality_id := fun a => by
        ext x
        have h := ULift.downFunctor.map_injective
          (congrArg (fun τ => τ.toNatTrans.app (ULift.up x)) (ηmid.naturality_id a))
        simp [hcatmap, hcatmap₂, hcompmapIdP, hcompmapIdQ, hcompmapCompP, hcompmapCompQ,
          hcatmapId, hcatmapComp, Functor.whiskerLeft, Functor.whiskerRight] at h ⊢
        erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
        exact h
      naturality_comp := fun {a b c} f g => by
        ext x
        have h := ULift.downFunctor.map_injective
          (congrArg (fun τ => τ.toNatTrans.app (ULift.up x)) (ηmid.naturality_comp f g))
        simp [hcatmap, hcatmap₂, hcompmapIdP, hcompmapIdQ, hcompmapCompP, hcompmapCompQ,
          hcatmapId, hcatmapComp, Functor.whiskerLeft, Functor.whiskerRight] at h ⊢
        exact h }
  have keyObj : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D]
      (H : ULift.{2} C ⥤ ULift.{2} D) (hH : H.IsEquivalence),
      (ULift.upFunctor ⋙ H ⋙ ULift.downFunctor).IsEquivalence := by
    intro C D _ _ H hH
    haveI := hH
    exact ((ULift.equivalence.trans H.asEquivalence).trans
      ULift.equivalence.symm).isEquivalence_functor
  refine ⟨η0, fun t => ?_⟩
  exact keyObj (ηmid.app ⟨op t⟩).toFunctor (hηmid t)

end HodgeAtoms.Stack
