module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.CategoryTheory.Category.Quiv

public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

section

variable {C : Type u₁} [Category.{v₁} C]
  {F G H K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)
  (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)

/-- The first component of `twoFibreProductLift f g A B θ` on an object `k` over `b` is `A_b(k)`. -/
theorem twoFibreProductLift_app_obj_fst (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    (((twoFibreProductLift f g A B θ).app b).toFunctor.obj k).fst =
      (A.app b).toFunctor.obj k := by
  rfl

/-- The second component of `twoFibreProductLift f g A B θ` on an object `k` over `b` is `B_b(k)`. -/
theorem twoFibreProductLift_app_obj_snd (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    (((twoFibreProductLift f g A B θ).app b).toFunctor.obj k).snd =
      (B.app b).toFunctor.obj k := by
  rfl

/-- The structure isomorphism of `twoFibreProductLift f g A B θ` on an object `k` over `b` is
`θ_{b, k}` (transported along the component equalities). -/
theorem twoFibreProductLift_app_obj_iso_hom (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    (((twoFibreProductLift f g A B θ).app b).toFunctor.obj k).iso.hom =
      eqToHom (congrArg (f.app b).toFunctor.obj (twoFibreProductLift_app_obj_fst f g A B θ b k)) ≫
        (θ.hom.as.app b).toNatTrans.app k ≫
        eqToHom (congrArg (g.app b).toFunctor.obj
          (twoFibreProductLift_app_obj_snd f g A B θ b k)).symm := by
  change (θ.hom.as.app b).toNatTrans.app k =
    𝟙 _ ≫ (θ.hom.as.app b).toNatTrans.app k ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The canonical invertible modification identifying `twoFibreProductLift f g A B θ ≫ π₁` with `A`. -/
def twoFibreProductLift_fstIso :
    twoFibreProductLift f g A B θ ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
    (by
      intro a b u
      ext k
      change 𝟙 _ ≫ (A.naturality u).hom.toNatTrans.app k =
        (𝟙 _ ≫ (A.naturality u).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (F.map u).toFunctor.map (𝟙 _)
      simp)

/-- The canonical invertible modification identifying `twoFibreProductLift f g A B θ ≫ π₂` with `B`. -/
def twoFibreProductLift_sndIso :
    twoFibreProductLift f g A B θ ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
    (by
      intro a b u
      ext k
      change 𝟙 _ ≫ (B.naturality u).hom.toNatTrans.app k =
        (𝟙 _ ≫ (B.naturality u).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (H.map u).toFunctor.map (𝟙 _)
      simp)

/-- The component of `twoFibreProductLift_fstIso` at an object is the identity morphism. -/
theorem twoFibreProductLift_fstIso_hom_app (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    ((twoFibreProductLift_fstIso f g A B θ).hom.as.app b).toNatTrans.app k = 𝟙 _ := by
  change (Cat.Hom.isoMk (NatIso.ofComponents (fun _ : K.obj b => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))).hom.toNatTrans.app k = 𝟙 _
  rfl

/-- The component of `twoFibreProductLift_sndIso` at an object is the identity morphism. -/
theorem twoFibreProductLift_sndIso_hom_app (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    ((twoFibreProductLift_sndIso f g A B θ).hom.as.app b).toNatTrans.app k = 𝟙 _ := by
  change (Cat.Hom.isoMk (NatIso.ofComponents (fun _ : K.obj b => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))).hom.toNatTrans.app k = 𝟙 _
  rfl

/-- Coherence of `twoFibreProductLift f g A B θ` with the commutation modification of the
2-fibre product. -/
theorem twoFibreProductLift_comm :
    (twoFibreProductLift_fstIso f g A B θ).hom ▷ f ≫ θ.hom =
      (α_ (twoFibreProductLift f g A B θ) (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
        (twoFibreProductLift f g A B θ) ◁ (twoFibreProductComm f g).hom ≫
        (α_ (twoFibreProductLift f g A B θ) (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
        (twoFibreProductLift_sndIso f g A B θ).hom ▷ g := by
  ext b k
  change (f.app b).toFunctor.map (𝟙 _) ≫ (θ.hom.as.app b).toNatTrans.app k =
    𝟙 _ ≫ (θ.hom.as.app b).toNatTrans.app k ≫ 𝟙 _ ≫ (g.app b).toFunctor.map (𝟙 _)
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]

end

end HodgeAtoms.Stack
