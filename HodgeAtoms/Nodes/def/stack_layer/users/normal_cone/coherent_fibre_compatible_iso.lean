module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Iso
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe u₁ v₁ u₂ v₂

namespace HodgeAtoms.Stack

/-- Two strong transformations into the 2-fibre product of two strong transformations are
2-isomorphic through an isomorphism identified over both projections: the 2-universal property
`TauCeti.Stack.twoFiberProduct.isoMk` applied to the differences of the identifications gives
an isomorphism whose right whiskerings by the projections are exactly those differences. -/
@[blueprint "coherent_fibre_compatible_iso"]
theorem coherentFibreCompatibleIso {C : Type u₂} [Category.{v₂} C]
    {F G H K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₁, max v₁ u₁}} (α : F ⟶ G) (β : H ⟶ G)
    (φ ψ : K ⟶ TauCeti.Stack.twoFiberProduct.{u₁, v₁} α β) (u : K ⟶ F) (v : K ⟶ H)
    (L1 : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β ≅ u)
    (R1 : ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β ≅ u)
    (M1 : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β ≅ v)
    (N1 : ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β ≅ v)
    (MID : u ≫ α ⟶ v ≫ β)
    (hφ : (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
      φ ◁ (twoFibreProductComm.{v₁, u₁, v₂, u₂} α β).hom ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv =
      (L1.hom ▷ α) ≫ MID ≫ (M1.inv ▷ β))
    (hψ : (α_ ψ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
      ψ ◁ (twoFibreProductComm.{v₁, u₁, v₂, u₂} α β).hom ≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv =
      (R1.hom ▷ α) ≫ MID ≫ (N1.inv ▷ β)) :
    ∃ iso : φ ≅ ψ,
      (Bicategory.whiskerRightIso iso
        (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β)).hom =
        (L1 ≪≫ R1.symm).hom ∧
      (Bicategory.whiskerRightIso iso
        (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β)).hom =
        (M1 ≪≫ N1.symm).hom := by
  have hφ' : (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
      φ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u₁, v₁} α β).hom ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv =
      (L1.hom ▷ α) ≫ MID ≫ (M1.inv ▷ β) := hφ
  have hψ' : (α_ ψ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
      ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u₁, v₁} α β).hom ≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv =
      (R1.hom ▷ α) ≫ MID ≫ (N1.inv ▷ β) := hψ
  have hφ'' : (((α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
        φ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u₁, v₁} α β).hom) ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv) =
      (L1.hom ▷ α) ≫ MID ≫ (M1.inv ▷ β) := by
    rw [Category.assoc]
    exact hφ'
  have w : ((L1 ≪≫ R1.symm).hom ▷ α) ≫
      (α_ ψ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
        ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u₁, v₁} α β).hom ≫
          (α_ ψ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv =
      (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u₁, v₁} α β) α).hom ≫
        φ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u₁, v₁} α β).hom ≫
          (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u₁, v₁} α β) β).inv ≫
            (M1 ≪≫ N1.symm).hom ▷ β := by
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight]
    rw [hψ']
    conv_rhs => rw [← Category.assoc, ← Category.assoc]
    rw [hφ'']
    simp
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk α β (L1 ≪≫ R1.symm) (M1 ≪≫ N1.symm) w, ?_, ?_⟩
  · rw [Bicategory.whiskerRightIso_hom, TauCeti.Stack.twoFiberProduct.isoMk_hom]
    exact TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_fst α β
      (L1 ≪≫ R1.symm).hom (M1 ≪≫ N1.symm).hom w
  · rw [Bicategory.whiskerRightIso_hom, TauCeti.Stack.twoFiberProduct.isoMk_hom]
    exact TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_snd α β
      (L1 ≪≫ R1.symm).hom (M1 ≪≫ N1.symm).hom w

end HodgeAtoms.Stack
