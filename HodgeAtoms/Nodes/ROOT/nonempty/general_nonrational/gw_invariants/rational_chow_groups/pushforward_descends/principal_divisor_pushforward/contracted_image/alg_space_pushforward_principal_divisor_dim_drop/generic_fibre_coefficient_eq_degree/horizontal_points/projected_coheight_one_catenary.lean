module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.Order.HeightCoheight

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Catenary formula for a point of the normalization source: on an integral
finite-type Deligne-Mumford stack over a field, coheight plus height of a point
is the dimension. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_points.projected_coheight_one.catenary"]
theorem genericFibre_projectedCoheightOne_catenary {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : IntegralClosedSubstack X)
    (hW_dim : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (ξ : StackPoints N.source.X) :
    @Order.coheight (StackPoints N.source.X)
        (specializationPreorder (StackPoints N.source.X)) ξ +
      @Order.height (StackPoints N.source.X)
        (specializationPreorder (StackPoints N.source.X)) ξ =
      ((k.toNat + 1 : ℕ) : ℕ∞) := by
  classical
  -- Abbreviations: `d = k.toNat + 1`, source stack `S = N.source`, its whole integral substack.
  set d : ℕ := k.toNat + 1 with hd_def
  have hS : IsDeligneMumford N.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack N.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack N.source :=
    ⟨N.sourceWhole.isDeligneMumford, N.sourceWhole.isSeparated,
      N.sourceWhole.isFiniteType⟩
  have hdimSWhole : N.sourceWhole.dimension = (d : WithBot ℕ∞) := by
    rw [HodgeAtoms.Stack.IntegralSubstack.source_dimension_eq X W N, hW_dim]
    split_ifs with h
    · have hkk : (k + 1).toNat = k.toNat + 1 := by omega
      rw [hkk]
    · omega
  -- An etale surjective scheme atlas of the whole source substack, viewed as a chart to `S`.
  obtain ⟨U, a, haE, haS⟩ := N.sourceWhole.etaleAtlas_exists
  set α : StackInGroupoids.Hom (schemeStack U) N.source.X :=
    a.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left with hαdef
  have hαiff (Q : BaseHomProperty.{u}) :
      IsRepresentableWith Q α ↔ IsRepresentableWith Q a := by
    let : (N.sourceWhole.W.objects :
        N.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      N.sourceWhole.W.isClosedUnderMapObj
    exact IntegralSubstack.closedSubstackTop_repIff
      (f := a.vcomp (Pseudofunctor.ObjectProperty.ι N.sourceWhole.W.objects))
      N.sourceWhole.W.isClosedUnderMapObj N.source_is_whole rfl Q
  have hαE : IsRepresentableWith (HoldsViaSome @Etale) α := (hαiff _).mpr haE
  have hαS : IsRepresentableWith (HoldsViaSome @Surjective) α := (hαiff _).mpr haS
  have hαSmooth : IsRepresentableWith (HoldsViaSome @Smooth) α := by
    refine ⟨hαE.1, hαE.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hαE.2.2 T t
    have hEt : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  -- Lift `ξ` to a point `u` of the atlas.
  obtain ⟨u, hu⟩ : ∃ u : U, StackPoints.ofScheme α u = ξ := by
    have hsurj : Function.Surjective (StackPoints.ofScheme α) :=
      smoothAtlas_pointOfScheme_surjective N.source.X
        { U := U, map := α, isSmooth := hαSmooth, isSurjective := hαS }
    exact hsurj ξ
  -- Local finiteness of the atlas over `K`.
  set sU : U ⟶ Spec (CommRingCat.of K) :=
    N.source.str ((α.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) with hsUdef
  have hsU : LocallyOfFiniteType sU :=
    IntegralSubstack.chart_locallyOfFiniteType N.source hS.2.2 U α hαE
  letI : U.Over (Spec (CommRingCat.of K)) := ⟨sU⟩
  haveI : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of K)) := hsU
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (CommRingCat.of K))
  letI : Preorder U := specializationPreorder U
  letI : Preorder (StackPoints N.source.X) :=
    specializationPreorder (StackPoints N.source.X)
  -- Coheight transfers along the etale chart.
  have hcoh : Order.coheight ξ = Order.coheight u := by
    rw [← hu]
    exact (etaleChart_coheight N.source hS α hαE u).symm
  -- Height only grows along the chart (strict monotonicity from generization lift + fibre lemma).
  have hheight_le : Order.height u ≤ Order.height ξ := by
    have hcont : Continuous (StackPoints.ofScheme α) := by
      rw [continuous_def]
      intro s hs
      exact (StackPoints.isOpen_iff_ofScheme.mp hs) U α
    have hgen : GeneralizingMap (StackPoints.ofScheme α) := by
      intro a b h
      exact etaleChart_lift_generization N.source hS α hαE a b h
    have hstrict : StrictMono (StackPoints.ofScheme α) := by
      intro a b hab
      have hba : b ⤳ a := hab.le
      refine lt_of_le_not_ge (hba.map hcont) fun hfa => hab.not_ge ?_
      obtain ⟨c, hcb, hc⟩ := hgen hfa
      have hca := etaleChart_eq_of_specializes_of_map_eq N.source hS α hαE c a
        (hcb.trans hba) hc
      exact hca ▸ hcb
    rw [← hu]
    exact Order.height_le_height_apply_of_strictMono _ hstrict u
  -- Scheme formula at `u`: local dimension is `d` by pure dimensionality of the atlas.
  have hpure : TauCeti.IsPureDimensional d U :=
    IntegralSubstack.atlas_isPureDimensional K N.source N.sourceWhole d hdimSWhole U a haE haS
  have hloc : TauCeti.topologicalKrullDimAt U u = (d : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional K hpure u
  have hsumU_bot : (Order.coheight u : WithBot ℕ∞) + (Order.height u : WithBot ℕ∞) =
      (d : WithBot ℕ∞) := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K u
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight,
      ← TauCeti.height_eq_topologicalKrullDim_closure_singleton, hloc] at h
    exact h.symm
  -- Stack inequality: height + coheight of `ξ` is at most the dimension `d` of the point space.
  have hsumS_le_bot : (Order.height ξ : WithBot ℕ∞) + (Order.coheight ξ : WithBot ℕ∞) ≤
      (d : WithBot ℕ∞) := by
    haveI : QuasiSober (StackPoints N.source.X) := stackPoints_quasiSober N.source hS
    have hdimPts : topologicalKrullDim (StackPoints N.source.X) = (d : WithBot ℕ∞) := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology N.source.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
      have h4 : topologicalKrullDim (dmFiniteTypeProperStacks.points N.source.X) =
          topologicalKrullDim (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        (IsHomeomorph.topologicalKrullDim_eq _
          (N.sourceWhole.W.pointsMap_embedding.toHomeomorphOfSurjective
            (N.sourceWhole.W.pointsMap_surjective_of_objects_top
              N.source_is_whole)).isHomeomorph).symm
      have h5 : topologicalKrullDim (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) =
          N.sourceWhole.dimension :=
        integralClosedSubstack_points_dimension N.source N.sourceWhole
      have hdimPts' : topologicalKrullDim (dmFiniteTypeProperStacks.points N.source.X) =
          (d : WithBot ℕ∞) := by
        rw [h4, h5, hdimSWhole]
      exact hdimPts'
    have hkrull_eq : Order.krullDim (StackPoints N.source.X) =
        topologicalKrullDim (StackPoints N.source.X) := by
      rw [Order.krullDim_eq_iSup_coheight, TauCeti.topologicalKrullDim_eq_iSup_coheight]
    calc (Order.height ξ : WithBot ℕ∞) + (Order.coheight ξ : WithBot ℕ∞)
        ≤ Order.krullDim (StackPoints N.source.X) :=
          Stacks.Order.height_add_coheight_le_krullDim ξ
      _ = (d : WithBot ℕ∞) := by rw [hkrull_eq, hdimPts]
  -- Arithmetic finish in `ℕ∞`.
  have hcoh_fin : Order.coheight ξ ≠ ⊤ := by
    rw [hcoh]
    exact (TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top u).ne
  have hsumU : Order.coheight ξ + Order.height u = (d : ℕ∞) := by
    have h : ((Order.coheight ξ + Order.height u : ℕ∞) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      rw [WithBot.coe_add, hcoh]
      exact hsumU_bot
    exact_mod_cast h
  have hsumS : Order.coheight ξ + Order.height ξ ≤ (d : ℕ∞) := by
    have h : ((Order.coheight ξ + Order.height ξ : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      rw [WithBot.coe_add, add_comm]
      exact hsumS_le_bot
    exact_mod_cast h
  have hheight_rev : Order.height ξ ≤ Order.height u := by
    have hsumS' : Order.coheight ξ + Order.height ξ ≤ Order.coheight ξ + Order.height u :=
      hsumU ▸ hsumS
    exact (ENat.add_le_add_iff_left hcoh_fin).mp hsumS'
  have hheight_eq : Order.height ξ = Order.height u := le_antisymm hheight_rev hheight_le
  rw [hheight_eq, ← hsumU]

end HodgeAtoms.Stack
