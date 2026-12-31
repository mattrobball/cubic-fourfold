module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct CategoryTheory.Bicategory

namespace HodgeAtoms.Stack

universe u

/-- An endomorphism preserving the two legs up to isomorphism is a twist
of the gluing isomorphism by an automorphism of the composite second leg. -/
theorem iso_twoFiberProduct_twist {X Y Z : SchPseudofunctor.{u}}
    (f : X ⟶ Y) (g : Z ⟶ Y)
    (τ : TauCeti.Stack.twoFiberProduct.{u + 1, u} f g ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
    (i : τ ≫ fst.{u + 1, u} f g ≅ fst.{u + 1, u} f g)
    (j : τ ≫ snd.{u + 1, u} f g ≅ snd.{u + 1, u} f g) :
    ∃ e : (snd.{u + 1, u} f g ≫ g) ≅ (snd.{u + 1, u} f g ≫ g),
      Nonempty (τ ≅ lift.{u + 1, u} f g (fst.{u + 1, u} f g)
        (snd.{u + 1, u} f g) (iso.{u + 1, u} f g ≪≫ e)) := by
  let h := iso.{u + 1, u} f g
  let θ := whiskerRightIso i.symm f ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso τ h ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso j g
  refine ⟨h.symm ≪≫ θ, ?_⟩
  change Nonempty (τ ≅ lift _ _ _ _ (h ≪≫ h.symm ≪≫ θ))
  rw [Iso.self_symm_id_assoc]
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk f g
    (i ≪≫ (liftCompFst _ _ _ _ θ).symm) (j ≪≫ (liftCompSnd _ _ _ _ θ).symm) ?_⟩
  rw [whiskerLeft_lift_iso_hom]
  simp [θ, h, Category.assoc]

end HodgeAtoms.Stack
