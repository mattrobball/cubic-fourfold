module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.labelled_translate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_1
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_2
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
public import HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.def.stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

/-!
# From a labelled natural transformation to a realization of a coherent action

The descended group-scheme action on the slice stack of a marked-map presheaf realizes the
labelled coherent action: a natural transformation in the labelled total category over the
identity section, whose underlying label is the group point extracted from an action-product
object, induces the recovery of the coherent action from the strict slice action.

The main point is that the comparison functor from the total category of the slice extension to
the original total category sends the action on a morphism to the strict action on the composite
of its fibre part with the chosen Cartesian lift. Together with the labelled natural
transformation constructed from the pullback identity of a stable map, this gives the translate
required by `dmActionRealizesCoherentAction_iff`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u r

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The comparison from the total category of the slice extension to the original total
category sends the action on a morphism of the action product to the strict action on the
projection of that morphism, once the group point is compared along the Cartesian lift. -/
theorem sliceExtensionActionMorphism_totalComparison_map
    {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (actStrict : StrictSliceGroupAction G F)
    {z z' : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.CoGrothendieck}
    (f : z ⟶ z') :
    let X := StackOver.ofSlice F hG hS
    let proj := groupSchemeActionProjectionPseudofunctor G.X X
    let total := sliceExtensionTotalComparison F
    let point := Pseudofunctor.CoGrothendieck.map proj ⋙ total
    let moved := Pseudofunctor.CoGrothendieck.map (sliceExtensionActionMorphism hG hS actStrict) ⋙ total
    ∃ hga : (yonedaGrp.obj G).map (point.map f).base.op
        (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber) =
        sliceExtensionActionGroupPoint hG hS z.base z.fiber,
      moved.map f = actStrict.totalMap (point.map f) hga := by
  intro X proj total point moved
  have hpull := sliceExtensionActionGroupPoint_pull hG hS f.base z'.fiber
  have hcomp := sliceExtensionActionGroupPoint_comp hG hS z.base f.fiber
  let liftZ : Pseudofunctor.CoGrothendieck.domainCartesianLift
      ((SliceExtension.base_eq z'.fiber.snd).symm ▸ z'.fiber.snd.1.fiber)
      (Over.homMk f.base rfl :
        Over.mk (f.base ≫ SliceExtension.g z'.fiber.snd) ⟶
          Over.mk (SliceExtension.g z'.fiber.snd)) ⟶ z'.fiber.snd.1 :=
    Eq.mp (congrArg (fun b => Pseudofunctor.CoGrothendieck.domainCartesianLift
        ((SliceExtension.base_eq z'.fiber.snd).symm ▸ z'.fiber.snd.1.fiber)
        (Over.homMk f.base rfl :
          Over.mk (f.base ≫ SliceExtension.g z'.fiber.snd) ⟶
            Over.mk (SliceExtension.g z'.fiber.snd)) ⟶
      Subtype.val b)
      (SliceExtension.mk_eta z'.fiber.snd))
      (Pseudofunctor.CoGrothendieck.cartesianLift
        ((SliceExtension.base_eq z'.fiber.snd).symm ▸ z'.fiber.snd.1.fiber)
        (Over.homMk f.base rfl :
          Over.mk (f.base ≫ SliceExtension.g z'.fiber.snd) ⟶
            Over.mk (SliceExtension.g z'.fiber.snd)))
  let y := ((groupSchemeActionProduct G.X X).X.toSchPseudofunctor.map
    f.base.op.toLoc).toFunctor.obj z'.fiber
  obtain ⟨hgl, hcart⟩ :=
    HodgeAtoms.StrictSliceGroupAction.fiber_cart actStrict f.base z'.fiber.snd
      (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
      (sliceExtensionActionGroupPoint hG hS z.base y)
      hpull
  have hp : point.map f =
      f.fiber.snd.1 ≫ liftZ := by
    have e1 : point.map f = (f.fiber.snd ≫ 𝟙 _).1 ≫ liftZ :=
      rfl
    rwa [Category.comp_id] at e1
  have hcomp₀ : (yonedaGrp.obj G).map
      (f.fiber.snd.1 ≫ liftZ).base.op
      (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber) =
        sliceExtensionActionGroupPoint hG hS z.base z.fiber := by
    have h1 : (f.fiber.snd.1 ≫ liftZ).base.op =
        (liftZ).base.op ≫ f.fiber.snd.1.base.op := rfl
    rw [h1]
    rw [← hgl] at hcomp
    exact hcomp
  have hga : (yonedaGrp.obj G).map (point.map f).base.op
      (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber) =
        sliceExtensionActionGroupPoint hG hS z.base z.fiber := by
    rw [hp]
    exact hcomp₀
  let ax := actStrict.fiberObj z'.fiber.snd (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
  let lift_act := Eq.mp (congrArg (fun b => Pseudofunctor.CoGrothendieck.domainCartesianLift
      ((SliceExtension.base_eq ax).symm ▸ ax.1.fiber)
      (Over.homMk f.base rfl :
        Over.mk (f.base ≫ SliceExtension.g ax) ⟶ Over.mk (SliceExtension.g ax)) ⟶
      Subtype.val b)
    (SliceExtension.mk_eta ax))
    (Pseudofunctor.CoGrothendieck.cartesianLift
      ((SliceExtension.base_eq ax).symm ▸ ax.1.fiber)
      (Over.homMk f.base rfl :
        Over.mk (f.base ≫ SliceExtension.g ax) ⟶ Over.mk (SliceExtension.g ax)))
  have hmove : moved.map f =
      actStrict.totalMap f.fiber.snd.1 hcomp ≫
        (eqToHom (congrArg Subtype.val
          (actStrict.fiber_pull_obj f.base z'.fiber.snd
            (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
            (sliceExtensionActionGroupPoint hG hS z.base
              y)
            hpull)).symm ≫ lift_act) := by
    have h2 : moved.map f =
        (actStrict.totalMap f.fiber.snd.1 hcomp ≫
          (((sliceExtensionActionMorphism hG hS actStrict).naturality
            f.base.op.toLoc).hom.toNatTrans.app z'.fiber).1) ≫ lift_act := rfl
    have hnat' : (((sliceExtensionActionMorphism hG hS actStrict).naturality
            f.base.op.toLoc).hom.toNatTrans.app z'.fiber).1 =
        eqToHom (congrArg Subtype.val
          (actStrict.fiber_pull_obj f.base z'.fiber.snd
            (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
            (sliceExtensionActionGroupPoint hG hS z.base
              y)
            hpull)).symm := by
      rw [show ((sliceExtensionActionMorphism hG hS actStrict).naturality
            f.base.op.toLoc).hom.toNatTrans.app z'.fiber =
          eqToHom ((actStrict.fiber_pull_obj_of_eq f.base z'.fiber.snd
            (twoFibreProduct_map_obj_snd (schemeOverStack G.X).toBase (StackOver.ofSlice F hG hS).toBase
              f.base.op z'.fiber)
            (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
            (sliceExtensionActionGroupPoint hG hS z.base
              y)
            (sliceExtensionActionGroupPoint_pull_heq hG hS f.base.op.toLoc z'.fiber)).symm) from rfl,
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.eqToHom_val]
    rw [h2, hnat']
    exact Category.assoc _ _ _
  have hcart' : actStrict.totalMap
      liftZ hgl =
        eqToHom (congrArg Subtype.val
          (actStrict.fiber_pull_obj f.base z'.fiber.snd
            (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber)
            (sliceExtensionActionGroupPoint hG hS z.base
              y)
            hpull)).symm ≫ lift_act :=
    hcart
  have key := congrArg (fun w => actStrict.totalMap f.fiber.snd.1 hcomp ≫ w) hcart'.symm
  have hgc := actStrict.totalMap_comp f.fiber.snd.1
      liftZ hcomp hgl hcomp₀
  refine ⟨hga, ?_⟩
  have key3 := hmove.trans (key.trans hgc.symm)
  exact key3.trans (actStrict.totalMap_congr hp.symm hcomp₀ hga)

/-- Restricting a realization of a coherent action along an equality of pseudofunctors
gives a realization for the restricted stack, with the restricted action and coherent
action. -/
theorem dmActionRealizesCoherentAction_of_pseudofunctor_eq
    {S : Scheme.{u}} {G : Grp (Over S)}
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : F₁ = F₂)
    (hG₂ : ∀ U, IsGroupoid (F₂.obj ⟨U⟩))
    (hS₂ : F₂.IsStack (Scheme.fppfTopology.over S))
    (act₂ : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice F₂ hG₂ hS₂).X (StackOver.ofSlice F₂ hG₂ hS₂).toBase)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂) :
    DmActionRealizesCoherentAction (X := ⟨F₁, hF ▸ hG₂, hF ▸ hS₂⟩) (hF ▸ act₂) (hF ▸ A₂) →
    DmActionRealizesCoherentAction (X := ⟨F₂, hG₂, hS₂⟩) act₂ A₂ := by
  subst hF
  exact id

/-- The fibre action of a strict slice action, transported along an equality of
pseudofunctors, is the original fibre action. -/
theorem strictSliceGroupAction_fiberAction_cast
    {S : Scheme.{u}} {G : Grp (Over S)}
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : F₁ = F₂) (act₂ : StrictSliceGroupAction G F₂) (U : Over S) :
    (hF ▸ act₂ : StrictSliceGroupAction G F₁).fiberAction U = act₂.fiberAction U := by
  subst hF
  rfl

/-- The action morphism of a strict slice action, transported along an equality of
pseudofunctors, is the action morphism of the original strict slice action. -/
theorem strictSliceGroupAction_smul_cast
    {S : Scheme.{u}} {G : Grp (Over S)}
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : F₁ = F₂)
    (hG₂ : ∀ U, IsGroupoid (F₂.obj ⟨U⟩))
    (hS₂ : F₂.IsStack (Scheme.fppfTopology.over S))
    (actStrict₂ : StrictSliceGroupAction G F₂)
    (act₂ : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice F₂ hG₂ hS₂).X (StackOver.ofSlice F₂ hG₂ hS₂).toBase)
    (hsmul : act₂.smul = sliceExtensionActionMorphism hG₂ hS₂ actStrict₂) :
    (hF ▸ act₂ : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice F₁ (hF ▸ hG₂) (hF ▸ hS₂)).X
      (StackOver.ofSlice F₁ (hF ▸ hG₂) (hF ▸ hS₂)).toBase).smul =
      sliceExtensionActionMorphism (hF ▸ hG₂) (hF ▸ hS₂) (hF ▸ actStrict₂) := by
  subst hF
  exact hsmul

/-- The labelled transport morphism for the slice extension action: transporting the action
comparison functor into the labelled total category over a section functor gives the labelled
translation between the projection pullback and the action pullback. -/
def sliceExtensionAction_translateOfLabelledHom {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    [∀ b : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)), IsGroupoid ↑(B.obj b)]
    (hG : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (actStrict : StrictSliceGroupAction G
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B))
    (act : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG hS).X
        (StackOver.ofSlice _ hG hS).toBase)
    (hsmul : act.smul = sliceExtensionActionMorphism hG hS actStrict)
    (β : (Pseudofunctor.CoGrothendieck.map (sliceExtensionActionMorphism hG hS actStrict) ⋙
        sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)) ⋙
        Stack.labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor ⟶
      (Pseudofunctor.CoGrothendieck.map
          (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
        sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)) ⋙
        Stack.labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor) :
    let P := (groupSchemeActionProduct G.X
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)
        hG hS)).X.toSchPseudofunctor
    let proj : P ⟶ (StackOver.ofSlice
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG hS).X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)
          hG hS)
    let total := sliceExtensionTotalComparison
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)
    let point : P.CoGrothendieck ⥤
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.map proj ⋙ total
    let moved : P.CoGrothendieck ⥤
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.map act.smul ⋙ total
    (moved ⋙ (Stack.grothSectionFunctor B (yonedaGrp.obj G).singleObjSection.toFunctor).rightOp) ⟶
      (point ⋙ (Stack.grothSectionFunctor B (yonedaGrp.obj G).singleObjSection.toFunctor).rightOp) := by
  intro P proj total point moved
  have hmv : moved = Pseudofunctor.CoGrothendieck.map act.smul ⋙ total := rfl
  have hpt : point = Pseudofunctor.CoGrothendieck.map proj ⋙ total := rfl
  have e : (Stack.grothSectionFunctor B (yonedaGrp.obj G).singleObjSection.toFunctor).rightOp =
      Stack.labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor ⋙
        Stack.labelledTotalToGrothOpp B :=
    (Stack.labelledTotalInclusion_comp_labelledTotalToGrothOpp B
      (yonedaGrp.obj G).singleObjSection.toFunctor).symm
  have trans : (moved ⋙
        (Stack.grothSectionFunctor B (yonedaGrp.obj G).singleObjSection.toFunctor).rightOp) ⟶
      (point ⋙
        (Stack.grothSectionFunctor B (yonedaGrp.obj G).singleObjSection.toFunctor).rightOp) := by
    rw [e]
    simp only [← Functor.assoc]
    rw [hmv, hpt]
    simp only [hsmul]
    exact Functor.whiskerRight β (Stack.labelledTotalToGrothOpp B)
  exact trans

end HodgeAtoms
