module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
public section

open CategoryTheory Opposite AlgebraicGeometry TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- If a rational cycle equivalence sends a generator to the unit cycle at one stack point,
then the coefficient of any rational multiple of that generator is supported at that point. -/
@[blueprint "scheme_stack_single_generator_point_coefficient"]
theorem rationalCyclePointCoefficient_singleGenerator {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ)
    (e : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension X.X k))
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (ξ : StackPoints X.X) (α : cyclesOfDimension X.X k)
    (he : e (Finsupp.single W (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (hα : α.1 = Function.locallyFinsuppWithin.single ξ (1 : ℤ))
    (η : StackPoints X.X) (c : ℚ) :
    rationalCyclePointCoefficient η (e (Finsupp.single W c)) =
      if η = ξ then c else 0 := by
  classical
  have hsingle : Finsupp.single W c = c • Finsupp.single W (1 : ℚ) := by
    ext W'
    by_cases h : W' = W <;> simp [h]
  rw [hsingle, map_smul, he]
  rw [map_smul, rationalCyclePointCoefficient_tmul]
  simp [hα, Function.locallyFinsuppWithin.single_apply]

end HodgeAtoms.Stack
