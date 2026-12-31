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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points.projected_coheight_one_catenary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `ν` be a normalization datum of an integral closed substack of
dimension `k + 1` of a stack over a field. A coheight-one point of the source of
`ν` is the generic point of an integral closed substack of dimension `k`: the
reduced closure of the point. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_points.closure_substack_of_coheight_one"]
theorem genericFibre_closureSubstackOfCoheightOne {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : StackOver (Spec (CommRingCat.of K)))
    (MW : IntegralClosedSubstack S)
    (hMW_dim : MW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum S MW) :
    ∀ q : StackPoints ν.source.X,
      @Order.coheight (StackPoints ν.source.X)
        (specializationPreorder (StackPoints ν.source.X)) q = 1 →
      ∃ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) q
          (Set.range D.1.W.pointsMap) := by
  classical
  intro q hq
  have hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S :=
    ⟨MW.isDeligneMumford, MW.isSeparated, MW.isFiniteType⟩
  have hcat := genericFibre_projectedCoheightOne_catenary k hk S hS MW hMW_dim ν q
  rw [hq] at hcat
  have hheight : @Order.height (StackPoints ν.source.X)
      (specializationPreorder (StackPoints ν.source.X)) q = (k.toNat : ℕ∞) := by
    have hsum : @Order.height (StackPoints ν.source.X)
          (specializationPreorder (StackPoints ν.source.X)) q + 1 =
        (k.toNat : ℕ∞) + 1 := by
      rw [add_comm (@Order.height (StackPoints ν.source.X)
        (specializationPreorder (StackPoints ν.source.X)) q) 1, hcat]
      push_cast
      rfl
    exact WithTop.add_right_cancel WithTop.coe_ne_top hsum
  have hSsource : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  obtain ⟨W, U, t, hWdim, het, hsurj, hclosure⟩ :=
    (pointHeight_iff_substackDimension ν.source hSsource k q).mp
      ⟨k.toNat, hheight, Int.toNat_of_nonneg hk⟩
  have hWdim' : W.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
    rw [hWdim]
    simp [hk]
  refine ⟨⟨W, hWdim', hk⟩, ?_⟩
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
    ⟨het.1, het.2.1, fun T a => (het.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance⟩
  have hsurj' : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective W.W.toStack ⟨U, t, hsmooth, hsurj⟩
  have hrange : Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver ν.source W.W).left)) =
      Set.range W.W.pointsMap := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨StackPoints.ofScheme t s,
        (ClosedSubstack.pointsMap_ofScheme ν.source W.W U t s).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨s, rfl⟩ := hsurj' w
      exact ⟨s, ClosedSubstack.pointsMap_ofScheme ν.source W.W U t s⟩
  exact hclosure.trans hrange

end HodgeAtoms.Stack
