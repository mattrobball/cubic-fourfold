module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Pulling the image of a representable open immersion back to a scheme chart gives an open
subset of that chart. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset"]
theorem chartRegularRep_openRestriction_openSubset {Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y Z)
    (hφ : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor φ)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (t.vcomp φ) s)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Z) :
    ∃ O : U.Opens,
      (O : Set U) = {x | ∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p x} := by
  classical
  have hImageOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z) (Set.range f) :=
    HodgeAtoms.Stack.IntegralSubstack.representableOpenImmersion_points_range_isOpen φ hφ f hf
  rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointsTopology] at hImageOpen
  have hpre : IsOpen ((StackPoints.ofScheme p) ⁻¹' Set.range f) :=
    (HodgeAtoms.Stack.StackPoints.isOpen_iff_ofScheme.mp hImageOpen) U p
  have hset :
      {x : U | ∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p x} =
        (StackPoints.ofScheme p) ⁻¹' Set.range f := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme]
    exact Set.mem_range.symm
  refine ⟨⟨{x | ∃ v, f v = dmFiniteTypeProperStacks.pointOfScheme Z U p x}, ?_⟩, rfl⟩
  rw [hset]
  exact hpre

end HodgeAtoms.Stack.IntegralSubstack
