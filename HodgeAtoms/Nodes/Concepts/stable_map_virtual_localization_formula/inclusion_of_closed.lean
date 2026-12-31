module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.finite_of_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.evaluation.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restrict
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.slice
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a separated finite-type Deligne–Mumford stack over the complex numbers with
a coherent split torus action, if evaluation from the reparametrized fixed stack is a
closed immersion and the identity stage stabilizes, each connected
component of the reparametrized fixed stack has an equivariant closed immersion
from its trivial action to the given stack over evaluation. -/
theorem fixedComponentLocalizationInclusion_nonempty_of_closed
    {r : ℕ} (X : AffineEquivariantDMStack ℂ r) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ c : C, Nonempty (FixedComponentLocalizationInclusion X R.toOriginalOver c) := by
  intro S T hT R hclosed s hs C c
  have := (torusReparametrizations_isFiltered hT).1
  let M := X.toStackOver
  have := finite_reparametrizedFixedComponents_of_closed X R hclosed
  obtain ⟨F, j, hj⟩ := exists_sliceComponent R.stackOver c
  let L := R.colimit.stackification.stack
  let D := trivialCoherentAction (yonedaGrp.obj T) L.val
  let B := trivialCoherentAction (yonedaGrp.obj T) F.val
  obtain ⟨β, hβ⟩ := identityStageEquivariantEvaluation R hT hs
  have hev : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := R.stackOver.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (coherentActionUnderlyingMap T L D X.stack X.action β).left R.toOriginalOver.left) := by
    rw [coherentActionUnderlyingMap_eq, hβ]
    exact R.toOriginalOver_iso
  obtain ⟨α, ⟨e⟩⟩ := restrictTrivialEquivariantMap T F L X.stack X.action j β
  let i := coherentActionUnderlyingMap T F B X.stack X.action α
  let φ := e ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j.left hev.some
  have hi : Stack.IsClosedImmersion i.left :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_of_iso φ.symm ((isClosedImmersion_iff_isRepresentableWith _).mp
        (closedImmersionCompositionOnStacks j.left R.toOriginalOver.left
          (isStackConnectedComponentInclusion_isClosedImmersion hj) hclosed)))
  obtain ⟨Z, u, hu, -⟩ := closedSubstack_of_stackClosedImmersion i hi
  obtain ⟨v, hv, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
  have hF := isSeparatedDMFiniteType_of_isFiberwiseEquiv v hv
    (isSeparatedDMFiniteType_closedSubstack M X.isDM Z)
  exact ⟨⟨F, hF, j, hj, α, φ, hi, isProperMorphismDMStacks_of_isClosedImmersion hF X.isDM i hi⟩⟩

end HodgeAtoms
