module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of the basis element `[V]`: the sum of every reduced component of
`X ×_Y V`, weighted by the generic length of the inverse image along that component. -/
@[blueprint "HodgeAtoms.Stack.flatPullbackBasisCycle"]
def flatPullbackBasisCycle
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (_hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y) (_hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hk : 0 ≤ k)
    (hDim : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
      Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞)) :
    rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (k + (n : ℤ)) := by
  classical
  letI := private_decl% (inverse_image_components_finite hX hY f hf V)
  letI := Fintype.ofFinite {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z}
  have hkn : 0 ≤ k + (n : ℤ) := add_nonneg hk (Int.natCast_nonneg n)
  exact ∑ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z},
    Finsupp.single ⟨Z.1, hDim Z.1 Z.2, hkn⟩
      (Classical.choose (inverse_image_length_exists hX hY f V Z.1 Z.2))

end HodgeAtoms.Stack
