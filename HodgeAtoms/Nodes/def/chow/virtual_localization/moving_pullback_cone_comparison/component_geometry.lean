module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.rank_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.construction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.algebraic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The point map of a morphism of stacks in groupoids is continuous for the point topologies. -/
theorem continuous_stackPointsMap {X Y : StackInGroupoids.{0}}
    (φ : StackInGroupoids.Hom X Y) :
    @Continuous (StackPoints X) (StackPoints Y) (StackPoints.instTopologicalSpace X)
      (StackPoints.instTopologicalSpace Y) (stackPointsMap φ) := by
  have hchoose : Classical.choose (points_map_continuous φ) = stackPointsMap φ := by
    rw [pointsMaps_choose_eq]
    funext x
    induction x using Quot.ind with
    | _ p =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous φ)).2 p
  have hcont := (Classical.choose_spec (points_map_continuous φ)).1
  rw [hchoose] at hcont
  exact hcont

/-- A point map from a preconnected space of points lands in one connected component. -/
theorem mem_connectedComponent_stackPointsMap {A B : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom A B) [PreconnectedSpace (StackPoints A)]
    (y y0 : StackPoints A) :
    stackPointsMap g y ∈ @connectedComponent (StackPoints B)
      (StackPoints.instTopologicalSpace B) (stackPointsMap g y0) := by
  have hcc : connectedComponent y0 = Set.univ := by
    have h1 : connectedComponentIn Set.univ y0 = Set.univ :=
      isPreconnected_univ.connectedComponentIn trivial
    rwa [connectedComponentIn_univ] at h1
  exact (continuous_stackPointsMap g).image_connectedComponent_subset y0
    ⟨y, by rw [hcc]; exact Set.mem_univ y, rfl⟩

/-- A finite locally free module on `[F/T]` has constant rank on every connected component of
`F`. -/
theorem exists_rank_on_component {F Y : AffineEquivariantDMStack k r}
    (b : Y.action.action ⟶ F.action.action) (c : ConnectedComponents (StackPoints F.toStackOver.X))
    (hb : IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action F.stack F.action b).left c)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) :
    ∃ s : ℕ, ∀ x, ∀ t : x.base,
      ((stackFiniteLocallyFree_pullback (equivariantQuotientMap Y F b) N).pullback x).rank t = s := by
  haveI : ConnectedSpace (StackPoints Y.toStackOver.X) :=
    fixedComponent_connectedSpace _ c hb
  haveI : Smooth (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X.hom :=
    splitTorus_smooth r
  obtain ⟨k, t, hsq, ht⟩ := stackActionQuotient_unit_isTwoCartesian Tgrp Y.stack Y.action
  obtain ⟨-, -, hsurj⟩ :=
    stackActionQuotient_unit_points_continuous_open_surjective Tgrp Y.stack Y.action Y.isDM.1
      k t hsq ht
  obtain ⟨y0⟩ := (inferInstance : Nonempty (StackPoints Y.toStackOver.X))
  haveI : ConnectedSpace (StackPoints (stackActionQuotient Tgrp Y.stack Y.action).X) := by
    have hpre : PreconnectedSpace (StackPoints (stackActionQuotient Tgrp Y.stack Y.action).X) := by
      refine preconnectedSpace_iff_connectedComponent.mpr ?_
      intro q
      obtain ⟨y, hy⟩ := hsurj q
      apply Set.eq_univ_of_forall
      intro q'
      obtain ⟨z, hz⟩ := hsurj q'
      rw [← hy, ← hz]
      exact mem_connectedComponent_stackPointsMap k z y
    exact { toPreconnectedSpace := hpre, toNonempty := ⟨stackPointsMap k y0⟩ }
  exact stackFiniteLocallyFree_const_rank_of_connectedSpace _

/-- An equivariant map from a connected component of `F` to `X` lands in one connected component
of `X`. -/
theorem exists_component_containing_range {F X Y : AffineEquivariantDMStack k r}
    (b : Y.action.action ⟶ F.action.action) (c : ConnectedComponents (StackPoints F.toStackOver.X))
    (hb : IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action F.stack F.action b).left c)
    (f : Y.action.action ⟶ X.action.action) :
    ∃ c' : ConnectedComponents (StackPoints X.toStackOver.X),
      Set.range (stackPointsMap
        (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action f).left) ⊆
        {x : StackPoints X.toStackOver.X | ConnectedComponents.mk x = c'} := by
  haveI : ConnectedSpace (StackPoints Y.toStackOver.X) :=
    fixedComponent_connectedSpace _ c hb
  obtain ⟨y0⟩ := (inferInstance : Nonempty (StackPoints Y.toStackOver.X))
  refine ⟨ConnectedComponents.mk (stackPointsMap
    (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action f).left y0), ?_⟩
  rintro _ ⟨y, rfl⟩
  have hcc : connectedComponent y0 = Set.univ := by
    have h1 : connectedComponentIn Set.univ y0 = Set.univ :=
      isPreconnected_univ.connectedComponentIn trivial
    rwa [connectedComponentIn_univ] at h1
  have hmem := (continuous_stackPointsMap
    (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action f).left)
    |>.image_connectedComponent_subset y0 ⟨y, by rw [hcc]; exact Set.mem_univ y, rfl⟩
  exact ConnectedComponents.coe_eq_coe'.mpr hmem

/-- A conormal surjection restricts to every connected component of its source. -/
theorem exists_isRestriction_component {F X Y : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (b : Y.action.action ⟶ F.action.action) (c : ConnectedComponents (StackPoints F.toStackOver.X))
    (hb : IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action F.stack F.action b).left c) :
    ∃ q' : StackConormalSurjection (equivariantQuotientMap Y X (b ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y F b) N),
      q'.IsRestriction (equivariantQuotientMap Y F b) q := by
  exact q.exists_isRestriction_of_isAlgebraicStack isAlgebraicStack_stackActionQuotient
    (isClosedImmersion_equivariantQuotientMap i hi)
    (isClosedImmersion_equivariantQuotientMap (b ≫ i)
      (isClosedImmersion_coherentActionUnderlyingMap_comp b i
        (isStackConnectedComponentInclusion_isClosedImmersion hb) hi))
    (representableOpenImmersion_equivariantQuotientMap b (isStackConnectedComponentInclusion_open hb))
    (nonempty_equivariantQuotientMap_comp_iso b i)

end HodgeAtoms
