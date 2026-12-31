module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
import TauCeti.RingTheory.Localization.TensorProduct

public section

open TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The coefficients at stack points separate rationalized integral cycles. -/
@[blueprint "stack_rational_cycle_coefficients_ext"]
theorem rationalCyclePointCoefficient_ext {X : StackInGroupoids.{u}} {k : ℤ}
    {a b : ℚ ⊗[ℤ] cyclesOfDimension X k}
    (h : ∀ η : StackPoints X, rationalCyclePointCoefficient η a =
      rationalCyclePointCoefficient η b) : a = b := by
  apply sub_eq_zero.mp
  obtain ⟨n, γ, hn, hγ⟩ := TensorProduct.exists_eq_inv_natCast_tmul (a - b)
  have hz : γ = 0 := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    have hx := sub_eq_zero.mpr (h x)
    rw [← map_sub, hγ, rationalCyclePointCoefficient_tmul] at hx
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    change γ.val x = 0
    exact_mod_cast (mul_eq_zero.mp hx).resolve_right (inv_ne_zero hn')
  rw [hγ, hz, TensorProduct.tmul_zero]

end HodgeAtoms.Stack
