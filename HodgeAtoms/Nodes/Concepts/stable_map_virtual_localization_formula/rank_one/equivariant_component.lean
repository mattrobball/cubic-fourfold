module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_substack
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Each connected component carries the restricted torus action, with proper equivariant inclusion. -/
theorem strictComponentGeometry (X : AffineEquivariantDMStack k r)
    (c : ConnectedComponents (StackPoints X.toStackOver.X)) :
    ∃ (Z : AffineEquivariantDMStack k r) (a : Z.action.action ⟶ X.action.action),
      IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a).left c ∧
      IsProperMorphismDMStacks Z.isDM X.isDM
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a) ∧
      (∀ b, (a.app b).toFunctor.Full ∧ (a.app b).toFunctor.Faithful) ∧
      (∀ b, Function.Injective (a.app b).toFunctor.obj) ∧
      let i := (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a).left
      (∀ b, (i.app b).toFunctor.Full ∧ (i.app b).toFunctor.Faithful) ∧
      ∀ (T : Scheme.{0}) (x : X.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ w, (i.app ⟨op T⟩).toFunctor.obj w = x) ↔
          ∀ t : T, ConnectedComponents.mk (StackPoints.ofObj (X := X.toStackOver.X) x t) = c := by
  have := finite_connectedComponents_equivariant X
  obtain ⟨W, hinc, hw⟩ := exists_componentSubstack X c
  obtain ⟨Z, D, a, ha, hi, hff, hm⟩ := exists_componentAction X c
  let Y := StackOver.ofSlice Z.val Z.property.1 Z.property.2
  let f : StackOver.Hom Y X.toStackOver := coherentActionUnderlyingMap Tgrp Z D X.stack X.action a
  have hl : ∀ (b : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : Y.X.toSchPseudofunctor.obj b),
      W.objects.prop b ((f.left.app b).toFunctor.obj w) :=
    fun b w => (hw b.as.unop _).mpr ((hm b.as.unop _).mp ⟨w,rfl⟩)
  let e := W.liftOverStack f hl
  have he : e.left.IsFiberwiseEquiv :=
    W.liftOverStack_isFiberwiseEquiv f hl (fun b => (hff b).1) (fun b => (hff b).2)
      (fun b x hx => by
        obtain ⟨w,rfl⟩ := (hm b.as.unop x).mpr ((hw _ x).mp hx)
        exact ⟨w,⟨Iso.refl _⟩⟩)
  obtain ⟨e', he', -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hY := isSeparatedDMFiniteType_of_isFiberwiseEquiv e' he'
    (isSeparatedDMFiniteType_closedSubstack X.toStackOver X.isDM W)
  have hc : Stack.IsClosedImmersion f.left := by
    rw [← W.liftOverStack_comp f hl]
    exact (isClosedImmersion_iff_isRepresentableWith _).mpr
      (IsRepresentableWith.precomp_fiberwiseEquiv e.left he (W.inclusionOver X.toStackOver).left
        ((isClosedImmersion_iff_isRepresentableWith _).mp
          (isStackConnectedComponentInclusion_isClosedImmersion hinc)))
  refine ⟨⟨Z,D,hY⟩, a, ?_, isProperMorphismDMStacks_of_isClosedImmersion hY X.isDM f hc,
    ha, hi, hff, hm⟩
  apply isStackConnectedComponentInclusion_mk _ hc
  · refine Eq.trans ?_ (isStackConnectedComponentInclusion_range_eq hinc)
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      induction w using Quot.ind with
      | mk t =>
        let z := ((f.left.app ⟨op t.S⟩).toFunctor.obj t.x)
        exact ⟨Quot.mk _ ⟨t.S, t.isSpecOfField, ⟨z, hl _ t.x⟩⟩,
          (stackPointsMap_mk (W.inclusionOver X.toStackOver).left t.S t.isSpecOfField
            ⟨z, hl _ t.x⟩).trans (stackPointsMap_mk f.left t.S t.isSpecOfField t.x).symm⟩
    · rintro ⟨w, rfl⟩
      induction w using Quot.ind with
      | mk t =>
        obtain ⟨z, hz⟩ := (hm t.S t.x.obj).mpr ((hw _ _).mp t.x.property)
        refine ⟨Quot.mk _ ⟨t.S, t.isSpecOfField, z⟩, ?_⟩
        exact (stackPointsMap_mk f.left t.S t.isSpecOfField z).trans
          ((congrArg (fun y => (Quot.mk _ ⟨t.S,t.isSpecOfField,y⟩ : StackPoints X.toStackOver.X)) hz).trans
            (stackPointsMap_mk (W.inclusionOver X.toStackOver).left t.S t.isSpecOfField t.x).symm)
  · rw [← W.liftOverStack_comp f hl]
    exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv e.left he
      (W.inclusionOver X.toStackOver).left (isStackConnectedComponentInclusion_open hinc)

/-- Each connected component carries the restricted torus action, with proper equivariant inclusion. -/
theorem exists_equivariantComponent (X : AffineEquivariantDMStack k r)
    (c : ConnectedComponents (StackPoints X.toStackOver.X)) :
    ∃ (Z : AffineEquivariantDMStack k r) (a : Z.action.action ⟶ X.action.action),
      IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a).left c ∧
      IsProperMorphismDMStacks Z.isDM X.isDM
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a) := by
  obtain ⟨Z, a, h, hp, -⟩ := strictComponentGeometry X c
  exact ⟨Z, a, h, hp⟩

end HodgeAtoms
