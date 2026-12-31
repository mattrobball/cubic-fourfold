module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct

/-! # The map induced on group-scheme action products

Given a morphism `f : Y ⟶ X` of stacks over `S`, the action product of a group
scheme `G` over `S` carries `f` to the morphism `G ×_S Y ⟶ G ×_S X`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The morphism `id_G ×_S f : G ×_S Y ⟶ G ×_S X` induced by a morphism
`f : Y ⟶ X` of stacks over `S`. -/
@[blueprint "group_scheme_action_product_map"]
def groupSchemeActionProductMap {S : Scheme.{u}} (G : CategoryTheory.Over S)
    {X Y : StackOver S} (f : StackOver.Hom Y X) :
    StackOver.Hom (groupSchemeActionProduct G Y) (groupSchemeActionProduct G X) := by
  let pG := (schemeOverStack G).toBase
  let pX := X.toBase
  let pY := Y.toBase
  let A := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pG pY
  let C := groupSchemeActionProjectionPseudofunctor G Y
  let B : StackInGroupoids.Hom (groupSchemeActionProduct G Y).X X.X :=
    C ≫ f.left
  have hf : f.left ≫ pX = pY := Over.w f
  let hfIso :
      @Iso (Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory (F := Y.X.toSchPseudofunctor)
          (G := (schemeStack S).toSchPseudofunctor))
        (f.left ≫ pX) pY :=
    eqToIso hf
  let θ : A ≫ pG ≅ B ≫ pX :=
    twoFibreProductComm.{u, u + 1} pG pY ≪≫
      Bicategory.whiskerLeftIso C hfIso.symm ≪≫
      (α_ C f.left pX).symm
  let L : StackInGroupoids.Hom (groupSchemeActionProduct G Y).X (groupSchemeActionProduct G X).X :=
    twoFibreProductLift.{u, u + 1} pG pX A B θ
  let eB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pG pX ≅ B :=
    twoFibreProductLift_sndIso.{u, u + 1} pG pX A B θ
  refine StackOver.Hom.mk' L ?_
  intro T x
  have hproj := hom_eq (yoneda.obj S)
    ((X.toBase.app (.mk (op T))).toFunctor.map
      ((eB.hom.as.app (.mk (op T))).toNatTrans.app x))
  exact hproj.trans (f.str_app T
    (((groupSchemeActionProjectionPseudofunctor G Y).app (.mk (op T))).toFunctor.obj x))

end HodgeAtoms.Stack
