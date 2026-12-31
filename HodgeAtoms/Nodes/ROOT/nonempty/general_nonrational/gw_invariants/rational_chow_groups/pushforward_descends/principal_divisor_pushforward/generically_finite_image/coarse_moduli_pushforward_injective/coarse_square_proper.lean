module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.base_conditions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.universally_closed

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a square over a field, properness of a map to an algebraic space descends
along a coarse map on the source. -/
@[blueprint "coarse_square_proper"]
theorem coarseSquare_isProper {K : Type u} [Field K]
    {X Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M' M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π' : StackOver.Hom X (StackOver.ofAlgSpace M'))
    (hCoarse' : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M'.left π'.left)
    (q : StackOver.Hom X Z) (hq : IsProperMorphismDMStacks hX hZ q)
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hπ : IsProperMorphismDMStacks hZ hM π)
    (g : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M))
    (hcomm : (show X.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M').X.toSchPseudofunctor from π'.left) ≫ g.left =
      (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ π.left) :
    IsProperMorphismDMStacks hM' hM g := by
  have hbase := coarseSquare_proper_baseConditions hX hZ M' M hM' hM π' hCoarse' q hq π hπ g hcomm
  have hclosed := coarseSquare_proper_universallyClosed hX hZ M' M hM' hM π' hCoarse' q hq π hπ g hcomm
  exact ⟨hbase.1, hbase.2.1, hbase.2.2, hclosed⟩

end HodgeAtoms.Stack
