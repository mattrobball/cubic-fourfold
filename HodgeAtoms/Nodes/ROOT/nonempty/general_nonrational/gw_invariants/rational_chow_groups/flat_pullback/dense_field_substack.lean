module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_from_generic_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack has a dense irreducible field-valued stack inside it. -/
@[blueprint "dm_stack_integral_points_generic.dense_field_substack"]
theorem exists_dense_field_substack {B : Scheme.{u}} {X : StackOver B}
    (Z : IntegralClosedSubstack X) :
    ∃ (K : Type u) (hK : Field K),
      letI : Field K := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))),
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
          dmFiniteTypeProperStacks.pointsTopology Y.X
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
        IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y ∧
        IrreducibleSpace (dmFiniteTypeProperStacks.points Y.X) ∧
        ∃ φ : dmFiniteTypeProperStacks.points Y.X →
            dmFiniteTypeProperStacks.points Z.W.toStack,
          Continuous φ ∧ DenseRange φ := by
  obtain ⟨U, p, hEt, hSurj⟩ := Z.etaleAtlas_exists
  obtain ⟨z, _C, _hC, _hz, hη⟩ :=
    integralClosedSubstack_atlas_genericPoint Z U p hEt hSurj
  exact exists_dense_field_substack_of_genericPoint Z.W.toStack
    (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p z) hη

end HodgeAtoms.Stack
