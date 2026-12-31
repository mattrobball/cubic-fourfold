module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import all HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map `id_G ×_S f` followed by the first projection of the action product with `X`
is the first projection of the action product with `Y`. -/
theorem groupSchemeActionProductMap_left_fst {S : Scheme.{u}} (G : Over S)
    {X Y : StackOver S} (f : StackOver.Hom Y X) :
    (groupSchemeActionProductMap G f).left ≫ actFst (G := G) X.toBase =
      actFst (G := G) Y.toBase := by
  rfl

/-- The map `id_G ×_S f` followed by the second projection of the action product with `X`
is the second projection of the action product with `Y` followed by `f`. -/
theorem groupSchemeActionProductMap_left_snd {S : Scheme.{u}} (G : Over S)
    {X Y : StackOver S} (f : StackOver.Hom Y X) :
    (groupSchemeActionProductMap G f).left ≫ groupSchemeActionProjectionPseudofunctor G X =
      groupSchemeActionProjectionPseudofunctor G Y ≫ f.left := by
  have key : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g),
      twoFibreProductLift.{u, u + 1} f g A B θ ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g = B := by
    intro F G H K f g A B θ
    apply HodgeAtoms.cat_strongTrans_ext
    · intro V
      rfl
    · intro a b u x
      apply heq_of_eq
      simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app b).toFunctor.map
          (((twoFibreProductLift.{u, u + 1} f g A B θ).naturality u).hom.toNatTrans.app x) ≫
          𝟙 _ = (B.naturality u).hom.toNatTrans.app x
      rw [Category.comp_id]
      change (((twoFibreProductLift.{u, u + 1} f g A B θ).naturality u).hom.toNatTrans.app x).snd =
        (B.naturality u).hom.toNatTrans.app x
      exact TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_snd.{u + 1, u} f g A B θ u x
  apply key

end HodgeAtoms.Stack
