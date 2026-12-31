module

public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import Mathlib.Data.Fintype.BigOperators
meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.rigid
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_composition
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-!
# The fixed stack of a rank-one torus action as a closed equivariant substack
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a rank-one torus action whose fixed stack is computed at the identity stage, the whole fixed
stack with trivial action has a proper equivariant closed immersion over evaluation. The closed immersion of evaluation is supplied separately. -/
theorem exists_fixedStack_closedImmersion_of_closed (X : AffineEquivariantDMStack ℂ 1) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∃ (hL : IsSeparatedDMFiniteType R.stackOver)
      (β : (trivialCoherentAction (yonedaGrp.obj T) R.colimit.stackification.stack.val).action ⟶
        X.action.action)
      (_hp : IsProperMorphismDMStacks hL X.isDM (coherentActionUnderlyingMap T
        R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj T) R.colimit.stackification.stack.val)
        X.stack X.action β)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := R.stackOver.X.toSchPseudofunctor) (G := X.toStackOver.X.toSchPseudofunctor))
        (coherentActionUnderlyingMap T R.colimit.stackification.stack
          (trivialCoherentAction (yonedaGrp.obj T) R.colimit.stackification.stack.val)
          X.stack X.action β).left R.toOriginalOver.left) ∧
      Stack.IsClosedImmersion (coherentActionUnderlyingMap T R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj T) R.colimit.stackification.stack.val)
        X.stack X.action β).left := by
  intro S T hT R hclosed s hs
  have := (torusReparametrizations_isFiltered hT).1
  let M := X.toStackOver
  let L := R.colimit.stackification.stack
  let D := trivialCoherentAction (yonedaGrp.obj T) L.val
  obtain ⟨β, hβ⟩ := identityStageEquivariantEvaluation R hT hs
  have hev : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := R.stackOver.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (coherentActionUnderlyingMap T L D X.stack X.action β).left R.toOriginalOver.left) := by
    rw [coherentActionUnderlyingMap_eq, hβ]
    exact R.toOriginalOver_iso
  let i := coherentActionUnderlyingMap T L D X.stack X.action β
  have hi : Stack.IsClosedImmersion i.left :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_of_iso hev.some.symm
        ((isClosedImmersion_iff_isRepresentableWith _).mp hclosed))
  obtain ⟨Z, u, hu, -⟩ := closedSubstack_of_stackClosedImmersion i hi
  obtain ⟨v, hv, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
  have hL := isSeparatedDMFiniteType_of_isFiberwiseEquiv v hv
    (isSeparatedDMFiniteType_closedSubstack M X.isDM Z)
  have hp : IsProperMorphismDMStacks hL X.isDM i :=
    isProperMorphismDMStacks_of_isClosedImmersion hL X.isDM i hi
  exact ⟨hL, β, hp, hev, hi⟩


/-- An equivariant map from a stack with trivial action whose underlying map factors through another
such map factors equivariantly, up to isomorphism, when the target is separated Deligne-Mumford. -/
theorem exists_trivialAction_factor {S : Scheme.{0}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (F L X : FppfSliceStack S)
    (hDM : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (StackOver.ofSlice X.val X.property.1 X.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (j : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
      (StackOver.ofSlice L.val L.property.1 L.property.2))
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (β : (trivialCoherentAction (yonedaGrp.obj T) L.val).action ⟶ A.action)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor))
      (coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val) X A α).left
      (j.left.vcomp (coherentActionUnderlyingMap T L
        (trivialCoherentAction (yonedaGrp.obj T) L.val) X A β).left)) :
    ∃ t : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶
        (trivialCoherentAction (yonedaGrp.obj T) L.val).action,
      Nonempty (t ≫ β ≅ α) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice L.val L.property.1 L.property.2).X.toSchPseudofunctor))
        (coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val) L
          (trivialCoherentAction (yonedaGrp.obj T) L.val) t).left j.left) := by
  let B := trivialCoherentAction (yonedaGrp.obj T) F.val
  let D := trivialCoherentAction (yonedaGrp.obj T) L.val
  let u := sliceMapOfStackOverHom (F := F) (H := L) j
  obtain ⟨t, hu, ht⟩ := trivialCoherentAction_exists_lift (yonedaGrp.obj T) A u β
  obtain ⟨eiso⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := F) (H := L) j
  have h₁ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor))
      (coherentActionUnderlyingMap T F B X A (t ≫ β)).left
      (j.left.vcomp (coherentActionUnderlyingMap T L D X A β).left)) := by
    rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq, ht]
    let v : L.val ⟶ X.val := D.restrict ▸ A.restrict ▸
      (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft β
    let c := StackOver.ofSliceMapComp F.property.1 L.property.1 X.property.1
      F.property.2 L.property.2 X.property.2 u v (u ≫ v)
      (Pseudofunctor.CoGrothendieck.mapCompIso u v).symm (fun _ => rfl)
    exact ⟨c.symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eiso
      (StackOver.ofSliceMap L.property.1 X.property.1 L.property.2 X.property.2 v).left⟩
  refine ⟨t, equivariant_iso_of_stackIso hT F X hDM hSep B A (t ≫ β) α (h₁.some ≪≫ e.symm), ?_⟩
  rw [coherentActionUnderlyingMap_eq, hu]
  exact ⟨eiso⟩

end HodgeAtoms
