module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u' v' v u

set_option backward.isDefEq.respectTransparency false in
/-- Coherence cell for `twoFiberProduct.isoMk` when the two maps into the
2-fibre product and the component isos to a common pair of 1-cells are
linked by a common cell `E`: the compatibility equation for the composed
component isos follows by whiskering, associators and cancellation. -/
theorem twoFiberProductIsoMkCellAux {C : Type u} [Category.{v} C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (α : F ⟶ H) (β : G ⟶ H)
    {φ ψ : K ⟶ TauCeti.Stack.twoFiberProduct α β}
    {s₁ : K ⟶ F} {s₂ : K ⟶ G}
    (E : s₁ ≫ α ≅ s₂ ≫ β)
    (φ₁ : φ ≫ TauCeti.Stack.twoFiberProduct.fst α β ≅ s₁)
    (φ₂ : φ ≫ TauCeti.Stack.twoFiberProduct.snd α β ≅ s₂)
    (ψ₁ : ψ ≫ TauCeti.Stack.twoFiberProduct.fst α β ≅ s₁)
    (ψ₂ : ψ ≫ TauCeti.Stack.twoFiberProduct.snd α β ≅ s₂)
    (hφ : φ ◁ (TauCeti.Stack.twoFiberProduct.iso α β).hom =
      (α_ φ (TauCeti.Stack.twoFiberProduct.fst α β) α).inv ≫
        φ₁.hom ▷ α ≫ E.hom ≫ φ₂.inv ▷ β ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd α β) β).hom)
    (hψ : ψ ◁ (TauCeti.Stack.twoFiberProduct.iso α β).hom =
      (α_ ψ (TauCeti.Stack.twoFiberProduct.fst α β) α).inv ≫
        ψ₁.hom ▷ α ≫ E.hom ≫ ψ₂.inv ▷ β ≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd α β) β).hom) :
    (φ₁ ≪≫ ψ₁.symm).hom ▷ α ≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.fst α β) α).hom ≫
        ψ ◁ (TauCeti.Stack.twoFiberProduct.iso α β).hom ≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd α β) β).inv =
      (α_ φ (TauCeti.Stack.twoFiberProduct.fst α β) α).hom ≫
        φ ◁ (TauCeti.Stack.twoFiberProduct.iso α β).hom ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd α β) β).inv ≫
        (φ₂ ≪≫ ψ₂.symm).hom ▷ β := by
  rw [hφ, hψ]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Iso.hom_inv_id,
    Bicategory.id_whiskerRight, CategoryTheory.Category.assoc,
    CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [Bicategory.comp_whiskerRight,
    CategoryTheory.Category.assoc (φ₁.hom ▷ α) (ψ₁.inv ▷ α),
    ← CategoryTheory.Category.assoc (ψ₁.inv ▷ α) (ψ₁.hom ▷ α),
    ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
    Bicategory.id_whiskerRight, CategoryTheory.Category.id_comp]

end HodgeAtoms.Stack
