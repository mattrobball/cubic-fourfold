module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public noncomputable section

open CategoryTheory Bicategory

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

/-- Coherence of `twoFibreProductLift f g A B θ` with the commutation modification, after
replacing the legs `A` and `B` by isomorphic `A'` and `B'`: if `θ` is the conjugate of a 2-cell
`θ' : A' ≫ f ≅ B' ≫ g` by isomorphisms `ξ₁ : A' ≅ A` and `ξ₂ : B' ≅ B`, then the projection
isomorphisms of the lift composed with `ξ₁⁻¹` and `ξ₂⁻¹` satisfy the coherence equation with
`θ'`. -/
@[blueprint "twoFibreProductLift_comm_of_iso"]
theorem twoFibreProductLift_comm_of_iso {C : Type u₁} [Category.{v₁} C]
    {F G H K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (f : F ⟶ G) (g : H ⟶ G) (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
    {A' : K ⟶ F} {B' : K ⟶ H} (θ' : A' ≫ f ≅ B' ≫ g) (ξ₁ : A' ≅ A) (ξ₂ : B' ≅ B)
    (h : θ.hom = ξ₁.inv ▷ f ≫ θ'.hom ≫ ξ₂.hom ▷ g) :
    (twoFibreProductLift_fstIso f g A B θ ≪≫ ξ₁.symm).hom ▷ f ≫ θ'.hom =
      (α_ (twoFibreProductLift f g A B θ) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
        (twoFibreProductLift f g A B θ) ◁ (twoFibreProductComm f g).hom ≫
        (α_ (twoFibreProductLift f g A B θ) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
        (twoFibreProductLift_sndIso f g A B θ ≪≫ ξ₂.symm).hom ▷ g := by
  have hc := congrArg (· ≫ ξ₂.inv ▷ g) (twoFibreProductLift_comm f g A B θ)
  simp only [Category.assoc] at hc
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [← hc, h]
  simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
