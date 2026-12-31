module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

set_option maxHeartbeats 500000

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}
  {X D : Type*} [Category* X] [Category* D]

/-- Scalar Picard presentations of truncations, with chain representatives compatible up to
invertible monoidal modification with the additive quotient pushforwards of those chain maps. -/
@[blueprint "scalar_picard_extension_data"]
structure ScalarPicardExtensionData (T : X ⥤ Arrow (SheafOfModules.{w} O)) (Q : X ⥤ D) where
  diagram : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj))
  transition (K : X) : (diagram K).Transition
  comparison (K : X) :
    ((diagram K).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (transition K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
  map : PicardStackDiagram.LocalizedMaps diagram transition Q.obj
  chain : ∀ {K L}, (K ⟶ L) → (diagram K).Hom (diagram L) (transition K) (transition L)
  chain_quotient {K L} (f : K ⟶ L) :
    let d := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)
    let e := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj L)
    ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e),
      IsAdditiveQuotientPushforward J (d := d) (e := e)
        ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) g ∧
      (((chain f).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).comp
        (comparison L)).IsIsomorphic ((comparison K).comp g)
  scalar (K : X) : IsScalarPicardDiagram (T.obj K) (diagram K) (transition K) (comparison K)
  roofs : PicardStackDiagram.IsLocalizedAssignment diagram transition Q (@map) (@chain)
end HodgeAtoms.Stack
