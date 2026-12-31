module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Saturating an open subset of an integral inverse image along a smooth
cover gives an open subset with closed substack complement. -/
theorem chart_saturation {S : Scheme.{u}}
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hA_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A) :
    let B := V.W.pointsMap ⁻¹' (stackPointsMap k ⁻¹' (stackPointsMap k '' (V.W.pointsMap '' A)))
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B ∧
    ∃ T : ClosedSubstack V.W.toStack,
      ∀ z : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T.objects.prop ⟨op z.S⟩ z.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨z.S, z.isSpecOfField, z.x⟩) ∉ B := by
  intro B
  have hX := V.isDeligneMumford
  obtain ⟨U, pU, hpU, hpUs⟩ := hX.exists_etale_atlas
  have hpU_sm : IsRepresentableWith (HoldsViaSome @Smooth) pU :=
    ⟨hpU.1, hpU.2.1, fun T a => by
      obtain ⟨R, V, hsm⟩ := hpU.2.2 T a
      exact ⟨R, V, inferInstance⟩⟩
  let AY : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, pU, hpU_sm, hpUs⟩
  let AQ : SmoothAtlas Q.X.toSchPseudofunctor :=
    ⟨U, pU.vcomp k, compositionRepresentableEtaleSmooth pU k hpU hks,
      compositionRepresentableSurjective pU k hpU hpUs hku⟩
  obtain ⟨hYc, _, hYs⟩ := points_atlas_and_space_agreement.2 AY
  obtain ⟨_, hQo, hQs⟩ := points_atlas_and_space_agreement.2 AQ
  have hcomp : ∀ s : U, stackPointsMap k (dmFiniteTypeProperStacks.pointOfScheme Y.X U pU s) =
      dmFiniteTypeProperStacks.pointOfScheme Q.X U (pU.vcomp k) s :=
    fun s => stackPointsMap_pointOfScheme pU k s
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q.X) :=
    dmFiniteTypeProperStacks.pointsTopology Q.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have hk : Continuous (stackPointsMap k) := by
    have hchoose : Classical.choose (points_map_continuous k) = stackPointsMap k := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous k)).2 p
    rw [← hchoose]
    exact (Classical.choose_spec (points_map_continuous k)).1
  have ho : IsOpenMap (stackPointsMap k) := by
    intro W hW
    have himg : stackPointsMap k '' W =
        dmFiniteTypeProperStacks.pointOfScheme Q.X U (pU.vcomp k) ''
          (dmFiniteTypeProperStacks.pointOfScheme Y.X U pU ⁻¹' W) := by
      ext q
      constructor
      · rintro ⟨y, hyW, rfl⟩
        obtain ⟨s, rfl⟩ := hYs y
        exact ⟨s, hyW, (hcomp s).symm⟩
      · rintro ⟨s, hsW, rfl⟩
        exact ⟨dmFiniteTypeProperStacks.pointOfScheme Y.X U pU s, hsW, hcomp s⟩
    rw [himg]
    exact hQo _ (hW.preimage hYc)
  -- Every point of `V` maps into `C`, and every point of `k⁻¹(C)` lies in `Set.range V.W.pointsMap`.
  have hV_mem_C : ∀ p : dmFiniteTypeProperStacks.points V.W.toStack,
      stackPointsMap k (V.W.pointsMap p) ∈ C := by
    refine Quot.ind fun a => ?_
    rw [ClosedSubstack.pointsMap_mk V.W a.S a.isSpecOfField a.x]
    exact (hV ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
  have hV_range : ∀ y : dmFiniteTypeProperStacks.points Y.X,
      stackPointsMap k y ∈ C → ∃ p : dmFiniteTypeProperStacks.points V.W.toStack, V.W.pointsMap p = y := by
    refine Quot.ind fun a hy => ?_
    have hmem : V.W.objects.prop ⟨op a.S⟩ a.x := (hV a).mpr hy
    refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, ?_⟩
    exact ClosedSubstack.pointsMap_mk V.W a.S a.isSpecOfField ⟨a.x, hmem⟩
  -- Since `V.W.pointsMap` is an embedding, `A = V.W.pointsMap ⁻¹' O` for an open `O ⊆ |Y|`.
  have hemb : Topology.IsEmbedding V.W.pointsMap := ClosedSubstack.pointsMap_embedding V.W
  obtain ⟨O, hO_open, hO_pre⟩ := hemb.isInducing.isOpen_iff.mp hA_open

  have hB : IsOpen B := by
    have eq : B = V.W.pointsMap ⁻¹' (stackPointsMap k ⁻¹' (stackPointsMap k '' O)) := by
      ext z
      constructor
      · rintro ⟨_, ⟨p,hp,rfl⟩,h⟩
        exact ⟨_, show V.W.pointsMap p ∈ O from by rw [← hO_pre] at hp; exact hp, h⟩
      · rintro ⟨y,hy,h⟩
        obtain ⟨p,rfl⟩ := hV_range y (h.symm ▸ hV_mem_C z)
        exact ⟨_, ⟨p, by rw [← hO_pre]; exact hy, rfl⟩, h⟩
    rw [eq]
    exact ((ho O hO_open).preimage hk).preimage hemb.continuous
  let Vtop := wholeIntegralClosedSubstack Y V
  exact ⟨hB, exists_closedSubstack_of_isClosed (V.W.toStackOver Y)
    ⟨Vtop.isDeligneMumford, Vtop.isSeparated, Vtop.isFiniteType⟩ Bᶜ hB.isClosed_compl⟩

end HodgeAtoms.Stack
