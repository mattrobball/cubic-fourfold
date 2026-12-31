module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe u_1 v_1 w_1

namespace HodgeAtoms.Stack

/-- The first projection of a 2-fibre-product lift is the first lifted morphism, as a
strong transformation. -/
theorem lift_fst_eq {C : Type u_1} [Category.{v_1} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w_1, max u_1 w_1}}
    (α : F ⟶ H) (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) :
    TauCeti.Stack.twoFiberProduct.lift α β a b e ≫
      TauCeti.Stack.twoFiberProduct.fst α β = a := by
  cases a with
  | mk app nat _ _ _ =>
    refine Pseudofunctor.StrongTrans.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ?_
    constructor
    · rfl
    · apply heq_of_eq
      funext X Y f
      ext k
      show ((TauCeti.Stack.twoFiberProduct.lift α β
            ⟨app, nat, _, _, _⟩ b e ≫ TauCeti.Stack.twoFiberProduct.fst α β).naturality
          f).hom.toNatTrans.app k = (nat f).hom.toNatTrans.app k
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change ((TauCeti.Stack.twoFiberProduct.liftNaturality α β ⟨app, nat, _, _, _⟩ b e f).hom.app k).fst ≫
          𝟙 _ = (nat f).hom.toNatTrans.app k
      exact Category.comp_id _

/-- The second projection of a 2-fibre-product lift is the second lifted morphism, as a
strong transformation. -/
theorem lift_snd_eq {C : Type u_1} [Category.{v_1} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w_1, max u_1 w_1}}
    (α : F ⟶ H) (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) :
    TauCeti.Stack.twoFiberProduct.lift α β a b e ≫
      TauCeti.Stack.twoFiberProduct.snd α β = b := by
  cases b with
  | mk app nat _ _ _ =>
    refine Pseudofunctor.StrongTrans.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ?_
    constructor
    · rfl
    · apply heq_of_eq
      funext X Y f
      ext k
      show ((TauCeti.Stack.twoFiberProduct.lift α β a
            ⟨app, nat, _, _, _⟩ e ≫ TauCeti.Stack.twoFiberProduct.snd α β).naturality
          f).hom.toNatTrans.app k = (nat f).hom.toNatTrans.app k
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change ((TauCeti.Stack.twoFiberProduct.liftNaturality α β a ⟨app, nat, _, _, _⟩ e f).hom.app k).snd ≫
          𝟙 _ = (nat f).hom.toNatTrans.app k
      exact Category.comp_id _

/-- The structure isomorphism of a 2-fibre-product lift, conjugated by the associators, is
the given invertible 2-cell conjugated by the projection equalities. -/
theorem lift_aug' {C : Type u_1} [Category.{v_1} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w_1, max u_1 w_1}}
    (α : F ⟶ H) (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β)
    (ha : TauCeti.Stack.twoFiberProduct.lift α β a b e ≫
      TauCeti.Stack.twoFiberProduct.fst α β = a)
    (hb : TauCeti.Stack.twoFiberProduct.lift α β a b e ≫
      TauCeti.Stack.twoFiberProduct.snd α β = b) :
    (Bicategory.associator (TauCeti.Stack.twoFiberProduct.lift α β a b e)
      (TauCeti.Stack.twoFiberProduct.fst α β) α).hom ≫
      (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.lift α β a b e)
        (TauCeti.Stack.twoFiberProduct.iso α β)).hom ≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.lift α β a b e)
        (TauCeti.Stack.twoFiberProduct.snd α β) β).inv =
    (eqToIso (congrArg (· ≫ α) ha)).hom ≫ e.hom ≫
      (eqToIso (congrArg (· ≫ β) hb)).inv := by
  have hw1 : (TauCeti.Stack.twoFiberProduct.liftCompFst α β a b e).hom ▷ α =
      (eqToIso (congrArg (· ≫ α) ha)).hom := by
    have h1 : (TauCeti.Stack.twoFiberProduct.liftCompFst α β a b e).hom = eqToHom ha := by
      ext X k
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Pseudofunctor.StrongTrans.eqToHom_as_app]
      conv_lhs => change 𝟙 _
      erw [Cat.eqToHom_app]
      exact (eqToHom_refl _ _).symm
    rw [h1]
    ext X k
    simp
  have hw2 : (TauCeti.Stack.twoFiberProduct.liftCompSnd α β a b e).inv ▷ β =
      (eqToIso (congrArg (· ≫ β) hb)).inv := by
    have h2 : (TauCeti.Stack.twoFiberProduct.liftCompSnd α β a b e).hom = eqToHom hb := by
      ext X k
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Pseudofunctor.StrongTrans.eqToHom_as_app]
      conv_lhs => change 𝟙 _
      erw [Cat.eqToHom_app]
      exact (eqToHom_refl _ _).symm
    have h3 : (TauCeti.Stack.twoFiberProduct.liftCompSnd α β a b e).inv =
        (eqToIso hb).inv := congrArg Iso.inv (Iso.ext h2)
    rw [h3]
    ext X k
    simp
  rw [Bicategory.whiskerLeftIso_hom, TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom,
    hw1, hw2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

theorem lift_aug {C : Type u_1} [Category.{v_1} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w_1, max u_1 w_1}}
    (α' : F ⟶ H) (β' : G ⟶ H) (a' : K ⟶ F) (b' : K ⟶ G) {c : K ⟶ H}
    (e₁ : a' ≫ α' ≅ c) (e₂ : b' ≫ β' ≅ c)
    (e : a' ≫ α' ≅ b' ≫ β') (he : e = e₁.trans e₂.symm)
    (ha' : TauCeti.Stack.twoFiberProduct.lift α' β' a' b' e ≫
      TauCeti.Stack.twoFiberProduct.fst α' β' = a')
    (hb' : TauCeti.Stack.twoFiberProduct.lift α' β' a' b' e ≫
      TauCeti.Stack.twoFiberProduct.snd α' β' = b') :
    (Bicategory.associator (TauCeti.Stack.twoFiberProduct.lift α' β' a' b' e)
      (TauCeti.Stack.twoFiberProduct.fst α' β') α').hom ≫
      (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.lift α' β' a' b' e)
        (TauCeti.Stack.twoFiberProduct.iso α' β')).hom ≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.lift α' β' a' b' e)
        (TauCeti.Stack.twoFiberProduct.snd α' β') β').inv =
    (eqToIso (congrArg (· ≫ α') ha')).hom ≫ e₁.hom ≫ e₂.inv ≫
      (eqToIso (congrArg (· ≫ β') hb')).inv := by
  subst he
  have key := lift_aug' α' β' a' b' (e₁.trans e₂.symm) ha' hb'
  refine key.trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]

/-- Conjugating a whiskered structure isomorphism by associators cancels the associators
inserted by the lift formula. -/
theorem congr_lift_chart {B : Type u_1} [Bicategory B] {PX PS XA SA SS : B}
    {cA : PX ⟶ PS} {fstX sndX : PX ⟶ XA} {fstS sndS : PS ⟶ SA} {chartA : XA ⟶ SA}
    {tgtA : SA ⟶ SS}
    {isoS : fstS ≫ tgtA ≅ sndS ≫ tgtA}
    {hcA1 : cA ≫ fstS ≅ fstX ≫ chartA} {hcA2 : cA ≫ sndS ≅ sndX ≫ chartA}
    {E : (fstX ≫ chartA) ≫ tgtA ⟶ (sndX ≫ chartA) ≫ tgtA}
    (hC : cA ◁ isoS.hom = (α_ cA fstS tgtA).inv ≫ hcA1.hom ▷ tgtA ≫ E ≫
      hcA2.inv ▷ tgtA ≫ (α_ cA sndS tgtA).hom) :
    (α_ cA fstS tgtA).hom ≫ (Bicategory.whiskerLeftIso cA isoS).hom ≫
      (α_ cA sndS tgtA).inv =
    (Bicategory.whiskerRightIso hcA1 tgtA).hom ≫ E ≫
      (Bicategory.whiskerRightIso hcA2 tgtA).inv := by
  rw [Bicategory.whiskerLeftIso_hom, hC]
  simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]


/-- Transporting a presentation-map composite back along left unitors is compatible with
the square isomorphisms: the left-unitor pasting for a composite square over identity
squares. -/
theorem comp_leftUnitor {B : Type u_1} [Bicategory B] {X S X' S' : B}
    {f : X ⟶ S} {f' : X' ⟶ S'} {g : X' ⟶ X} {h : S' ⟶ S} {e : g ≫ f ≅ f' ≫ h} :
    Bicategory.whiskerRightIso (Bicategory.leftUnitor g) f ≪≫ e =
      ((Bicategory.associator (𝟙 X') g f) ≪≫
        (Bicategory.whiskerLeftIso (𝟙 X') e) ≪≫
        (Bicategory.associator (𝟙 X') f' h).symm ≪≫
        (Bicategory.whiskerRightIso
          ((Bicategory.leftUnitor f').trans (Bicategory.rightUnitor f').symm) h) ≪≫
        (Bicategory.associator f' (𝟙 S') h)) ≪≫
      Bicategory.whiskerLeftIso f' (Bicategory.leftUnitor h) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight]
  bicategory

end HodgeAtoms.Stack
