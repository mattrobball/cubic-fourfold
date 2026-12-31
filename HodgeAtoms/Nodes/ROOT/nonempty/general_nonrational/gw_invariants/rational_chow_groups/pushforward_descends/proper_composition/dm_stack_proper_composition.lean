module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.sep_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

/-- The composite of proper morphisms of separated finite-type Deligne–Mumford stacks
over a scheme is proper. -/
@[blueprint "dm_stack_proper_composition"]
theorem dmStackProperComposition {B : Scheme.{u}} {X Y Z : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q) :
    IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) := by
  rcases hp with ⟨hp_qc, hp_lft, hp_sep, hp_uc⟩
  rcases hq with ⟨hq_qc, hq_lft, hq_sep, hq_uc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dmStackProperComposition_qc hY.1.isAlgebraicStack hZ.1.isAlgebraicStack
      p.left q.left hp_qc hq_qc
  · exact dmStackProperComposition_lft hY.1 hZ.1 p.left q.left hp_lft hq_lft
  · exact dmStackProperComposition_sep p.left q.left hp_sep hq_sep
  · exact dmStackProperComposition_uc hY.1.isAlgebraicStack hZ.1.isAlgebraicStack
      p.left q.left hp_uc hq_uc

end HodgeAtoms.Stack

end
