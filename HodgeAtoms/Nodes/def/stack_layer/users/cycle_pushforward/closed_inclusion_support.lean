module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_target

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A cycle pushed along a closed inclusion has no component outside the
substack. The scalar in the proper pushforward formula need not be nonzero. -/
@[blueprint "dm_cycle_pushforward_closed_inclusion_support"]
theorem cyclePushforward_closedInclusion_support
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (Z : IntegralClosedSubstack X)
    (hZ : IsSeparatedDMFiniteType (Z.W.toStackOver X))
    (hi : IsProperMorphismDMStacks hZ hX (Z.W.inclusionOver X))
    (k : ℤ) (α : rationalCycleGroupDMStack (Z.W.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k) :
    ∀ V ∈ (cyclePushforward hZ hX (Z.W.inclusionOver X) hi k α).support, V.1.W ≤ Z.W := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    intro V hV
    rcases Finset.mem_union.mp (Finsupp.support_add hV) with h | h
    · exact ha V h
    · exact hb V h
  | single w c =>
    rw [← Finsupp.smul_single_one w c, map_smul]
    intro V hV
    have h := Finsupp.support_smul hV
    obtain ⟨A, r, d, _, hcomm, hdense, _, heq, hzero⟩ :=
      cyclePushforward_single_spec hZ hX (Z.W.inclusionOver X) hi k w
    by_cases hdim : A.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [heq hdim, Finsupp.mem_support_single] at h
      rcases h with ⟨rfl, _⟩
      exact reducedImage_le_of_factorTarget w.1 (Z.W.inclusionOver X) A r hcomm hdense
        Z (w.1.W.inclusionOver (Z.W.toStackOver X)) ⟨Iso.refl _⟩
    · rw [hzero hdim] at h
      simp at h

end HodgeAtoms.Stack
