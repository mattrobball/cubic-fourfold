module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_induction
public import Mathlib.Algebra.Algebra.Hom

public noncomputable section

open Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Restrict a coefficientwise Novikov equation and extend it by zero to all
integer powers of the loop parameter. -/
theorem novikov_restricted_sequence_equation {Γ H A : Type*} [AddCommMonoid Γ]
    [Finset.HasAntidiagonal Γ] [Ring H] [Ring A] [Algebra ℂ H] [Algebra ℂ A]
    (ρ : H →ₐ[ℂ] A) (M : Γ → ℕ → H → H) (ξ : H) (c : Γ → ℂ)
    (d : Γ) (hM : ∀ y, M d 0 y = 0)
    (hQ : ∀ r y, c d • M d (r + 1) y + ξ * M d r y - M d r (ξ * y) =
      ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
        c p.2 • M p.1 r (M p.2 1 y)) :
    let V (e : Γ) (y : H) (i : ℤ) := if i ≤ 0 then ρ (M e (-i).toNat y) else 0
    ∀ y i, c d • V d y (i - 1) + ρ ξ * V d y i - V d (ξ * y) i =
      ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
        c p.2 • V p.1 (M p.2 1 y) i := by
  intro V y i
  by_cases hi : i ≤ 0
  · have hi' : i - 1 ≤ 0 := by omega
    have hi'' : (-(i - 1)).toNat = (-i).toNat + 1 := by omega
    have h := congrArg ρ (hQ (-i).toNat y)
    simp only [map_sub, map_add, map_smul, map_mul, map_sum] at h
    simpa only [V, ite_eq_left hi, ite_eq_left hi', hi''] using h
  · have hshift : V d y (i - 1) = 0 := by
      by_cases h : i - 1 ≤ 0
      · have hi1 : i = 1 := by omega
        simp [V, hi1, hM]
      · exact ite_eq_right h
    rw [hshift]
    simp only [V, ite_eq_right hi, smul_zero, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]

end HodgeAtoms
