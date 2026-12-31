module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The principal divisor of a power of a rational function `u` is the corresponding
rational scalar multiple of the principal divisor of `u` on the same normalization source:
the divisor is the order-system homomorphism applied to `u`, and the order at each prime
divisor is additive in the function. -/
@[blueprint "principal_divisor_pow_smul"]
theorem principalDivisor_pow_smul {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ)
    (W : IntegralSubstack.IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : IntegralSubstack.normalizationDatum X W)
    (u : (substackFunctionField X W)ˣ) (n : ℕ) :
    IntegralSubstack.principalDivisor K X k W hW N (u ^ n) =
      (n : ℚ) • IntegralSubstack.principalDivisor K X k W hW N u := by
  ext i
  simp only [Finsupp.smul_apply]
  rw [coeff_principalDivisor, coeff_principalDivisor]
  simp only [smul_eq_mul, ofMul_pow, map_nsmul, nsmul_eq_mul,
    Int.cast_natCast, Int.cast_mul]

end HodgeAtoms.Stack
