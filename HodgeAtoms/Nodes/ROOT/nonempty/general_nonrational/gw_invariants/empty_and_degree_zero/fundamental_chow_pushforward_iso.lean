module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_of_cycle_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_cycle_pushforward_iso

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

/-- The fundamental Chow class of the whole stack is preserved under a fiberwise equivalence. -/
@[blueprint "closed_substack_fundamental_chow_pushforward_iso"]
theorem closedSubstackFundamentalChow_pushforward_iso {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (he : IsProperMorphismDMStacks hX hY e)
    (hIso : e.left.IsFiberwiseEquiv)
    (k : ℤ) :
    chowProperPushforward K k hX hY e he
        (closedSubstackFundamentalChowClass X hX ((top_isClosedSubstack X.X).choose) k) =
      closedSubstackFundamentalChowClass Y hY ((top_isClosedSubstack Y.X).choose) k := by
  exact closedSubstackFundamentalChow_pushforward_of_cycle_eq hX hY e he k
    (closedSubstackFundamentalCycle_pushforward_iso hX hY e he hIso k)

end HodgeAtoms.Stack
