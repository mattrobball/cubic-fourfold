module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_cycle_pushforward_iso_maximal_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_cycle_pushforward_iso_nonmaximal_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

/-- A fiberwise equivalence pushes forward the fundamental cycle of the whole source stack to
the fundamental cycle of the whole target stack. -/
theorem closedSubstackFundamentalCycle_pushforward_iso {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (he : IsProperMorphismDMStacks hX hY e)
    (hIso : e.left.IsFiberwiseEquiv) (k : ℤ) :
    cyclePushforward hX hY e he k
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose) =
    (closedSubstackFundamentalCycle_existsUnique Y hY
        ((top_isClosedSubstack Y.X).choose) k).exists.choose := by
  classical
  have hpush : IsClosedSubstackFundamentalCycle Y hY
      ((top_isClosedSubstack Y.X).choose) k
      (cyclePushforward hX hY e he k
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose)) := by
    intro Z
    dsimp [IsClosedSubstackFundamentalCycle]
    constructor
    · intro hmax
      refine ⟨closedSubstack_witnessAtlas_exists hY
        ((top_isClosedSubstack Y.X).choose) Z.1 hmax.1 hmax.2, ?_⟩
      intro A hA p a hpe hps hLie
      exact closedSubstackFundamentalCycle_pushforward_maximal_coeff hX hY e he hIso k
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose)
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose_spec)
        Z hmax A hA p a hpe hps hLie
    · exact closedSubstackFundamentalCycle_pushforward_nonmaximal_zero hX hY e he hIso k
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose)
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose_spec) Z
  exact (closedSubstackFundamentalCycle_existsUnique Y hY
    ((top_isClosedSubstack Y.X).choose) k).unique hpush
      ((closedSubstackFundamentalCycle_existsUnique Y hY
        ((top_isClosedSubstack Y.X).choose) k).exists.choose_spec)

end HodgeAtoms.Stack
