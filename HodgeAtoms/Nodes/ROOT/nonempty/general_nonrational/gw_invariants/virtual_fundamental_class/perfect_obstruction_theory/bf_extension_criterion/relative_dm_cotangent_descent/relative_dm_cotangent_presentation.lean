module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" => HodgeAtoms.Stack.ofPresheafHom

/-- A presentation by smooth scheme atlases whose source chart is an étale cover
of the base change to the target chart. -/
@[blueprint "relative_dm_cotangent_presentation"]
structure RelativeDmCotangentPresentation {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) where
  /-- The atlas of the target. -/
  base : SmoothAtlas S.toSchPseudofunctor
  /-- The atlas of the source. -/
  source : SmoothAtlas X.toSchPseudofunctor
  /-- The induced map of the atlas schemes. -/
  chartMap : source.U ⟶ base.U
  /-- The comparison of the two composites into the target stack. -/
  chartComm : SchemeMap (yoneda.map chartMap) ≫ base.map ≅ source.map ≫ f
  /-- The comparison exhibits the source chart as an étale cover of the base change. -/
  etaleCover : ∃ (r : (schemeStack source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack f base.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f base.map ≅ source.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f base.map ≅
        SchemeMap (yoneda.map chartMap)),
      Bicategory.whiskerRightIso ex f ≪≫ chartComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f base.map) f ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} f base.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f base.map) base.map).symm ≪≫
              Bicategory.whiskerRightIso es base.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r

namespace RelativeDmCotangentPresentation




end RelativeDmCotangentPresentation
end HodgeAtoms.Stack
