module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep

/-! # A morphism of separated finite-type DM stacks is proper once it is universally closed -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism over `B` between separated finite-type Deligne–Mumford stacks is proper as soon as
every base change to a scheme is closed on stack points. -/
@[blueprint "proper_morphism_dm_stacks_of_closed"]
theorem IsProperMorphismDMStacks.of_isClosedMap {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (h : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (stackPointsMap (X := twoFibreProductStack p.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))) :
    IsProperMorphismDMStacks hX hY p := by
  have hmap : ∀ {A C : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A C),
      Classical.choose (points_map_continuous f) = stackPointsMap f := by
    intro A C f
    rw [pointsMaps_choose_eq]
    funext x
    induction x using Quot.ind with
    | _ q =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous f)).2 q
  rw [IsProperMorphismDMStacks.iff_stackPointsMap]
  refine ⟨?_, separatedDMStack_hom_locallyOfFiniteType hX hY p,
    separatedDMStack_hom_isSeparated hX hY p, h⟩
  intro T t V hV hVc
  have hqc := separatedDMStack_hom_isQuasiCompact hX hY p T t V hV hVc
  have hp := hmap (A := twoFibreProductStack p.left t) (C := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)
  exact (congrArg (fun f : dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
      dmFiniteTypeProperStacks.points (schemeStack T) =>
    @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p.left t))
      (f ⁻¹' V)) hp).mp hqc

end HodgeAtoms.Stack
