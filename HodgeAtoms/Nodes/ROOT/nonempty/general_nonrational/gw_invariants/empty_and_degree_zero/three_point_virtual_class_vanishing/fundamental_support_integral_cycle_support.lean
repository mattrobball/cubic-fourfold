module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq

@[expose] public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

@[blueprint "degree_zero_three_point_class_vanishing.fundamental_support.integral_cycle_support"]
theorem integralClosedSubstackFundamentalChowClass_eq_zero
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (I : IntegralClosedSubstack X)
    (hW : I.W = W) (d : ℕ)
    (hd : I.dimension = WithBot.some (d : ℕ∞))
    (k : ℤ) (hk : k ≠ (d : ℤ)) :
    closedSubstackFundamentalChowClass X hX W k = 0 := by
  let α := (closedSubstackFundamentalCycle_existsUnique X hX W k).exists.choose
  have hα : IsClosedSubstackFundamentalCycle X hX W k α :=
    (closedSubstackFundamentalCycle_existsUnique X hX W k).exists.choose_spec
  have hα_zero : α = 0 := by
    ext Z
    apply (hα Z).2
    intro hmax
    have hZI : Z.1.W ≤ I.W := by
      rw [hW]
      exact hmax.1
    have hIW : I.W ≤ W := by
      simp [hW]
    have hIZ : I.W ≤ Z.1.W := hmax.2 I hIW hZI
    have hZW : Z.1.W = I.W := le_antisymm hZI hIZ
    have hZI' : Z.1 = I :=
      integralClosedSubstack_eq_of_W_eq hZW
    have hdim : WithBot.some (Int.toNat k : ℕ∞) = WithBot.some (d : ℕ∞) :=
      Z.2.1.symm.trans ((congrArg IntegralClosedSubstack.dimension hZI').trans hd)
    have hnat : Int.toNat k = d := by
      injection hdim with hdim'
      exact_mod_cast hdim'
    have hk' : k = (d : ℤ) := by
      rw [← Int.toNat_of_nonneg Z.2.2, hnat]
    exact hk hk'
  change (rationalChowQuotientComparison X hX k).exists.choose
    (Submodule.Quotient.mk α) = 0
  rw [hα_zero]
  simp

end HodgeAtoms.Stack
