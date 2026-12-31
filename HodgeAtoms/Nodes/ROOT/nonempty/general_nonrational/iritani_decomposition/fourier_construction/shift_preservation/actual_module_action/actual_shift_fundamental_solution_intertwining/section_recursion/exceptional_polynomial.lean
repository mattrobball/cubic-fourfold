module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic

public section

namespace HodgeAtoms

/-- A nonzero polynomial in the two equivariant parameters whose non-vanishing at an integral point
excludes every coincidence of weights along a constant section. -/
theorem seidelSection_exceptional_polynomial (k : ℤ) (hk : k = -1 ∨ k = 1) :
    ∃ exc : MvPolynomial Bool ℂ, exc ≠ 0 ∧ ∀ c₁ c₂ : ℤ,
      MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) exc ≠ 0 →
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ - k * c₂ ≠ 0 ∧ c₁ - 2 * k * c₂ ≠ 0 ∧ c₁ + k * c₂ ≠ 0 ∧
        (0 : ℤ) ∉ seidelSectionWeightSet k c₁ c₂ := by
  let l : MvPolynomial Bool ℂ := MvPolynomial.X true
  let z : MvPolynomial Bool ℂ := MvPolynomial.X false
  let lin (m : ℤ) : MvPolynomial Bool ℂ := l - MvPolynomial.C (m : ℂ) * z
  have hlin (m : ℤ) : lin m ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun i : Bool => if i then (1 : ℂ) else 0)) h
    simp [lin, l, z] at this
  have hz : z ≠ 0 := MvPolynomial.X_ne_zero _
  refine ⟨lin 0 * z * lin k * lin (2 * k) * lin (-k),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hlin 0) hz) (hlin k)) (hlin (2 * k)))
      (hlin (-k)), fun c₁ c₂ hc => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hc
  obtain ⟨⟨⟨⟨hc₁, hc₂⟩, hc₃⟩, hc₄⟩, hc₅⟩ := hc
  have hl (m : ℤ) (h : MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      (lin m) ≠ 0) : c₁ - m * c₂ ≠ 0 := by
    intro h'
    apply h
    simp only [lin, l, z, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      ite_true, Bool.false_eq_true, ite_false]
    exact_mod_cast h'
  have h₁ : c₁ ≠ 0 := by simpa using hl 0 hc₁
  have h₂ : c₂ ≠ 0 := by
    intro h
    apply hc₂
    simp [z, h]
  have h₃ : c₁ - k * c₂ ≠ 0 := hl k hc₃
  have h₄ : c₁ - 2 * k * c₂ ≠ 0 := hl (2 * k) hc₄
  have h₅ : c₁ + k * c₂ ≠ 0 := by
    have := hl (-k) hc₅
    rwa [neg_mul, sub_neg_eq_add] at this
  have hkk : k * k = 1 := by rcases hk with rfl | rfl <;> rfl
  have hkc1 : k * c₁ ≠ 0 := mul_ne_zero (by rcases hk with rfl | rfl <;> norm_num) h₁
  have h3' : k * c₁ - c₂ ≠ 0 := by
    have e : k * c₁ - c₂ = k * (c₁ - k * c₂) := by
      rw [mul_sub, ← mul_assoc, hkk]; ring
    rw [e]
    exact mul_ne_zero (by rcases hk with rfl | rfl <;> norm_num) h₃
  have h0 : (0 : ℤ) ∉ seidelSectionWeightSet k c₁ c₂ := by
    rw [mem_seidelSectionWeightSet]
    rintro (h | h | h | h)
    · exact h₂ h.symm
    · exact h₂ (neg_eq_zero.mp h.symm)
    · exact hkc1 h.symm
    · exact h3' h.symm
  exact ⟨h₁, h₂, h₃, h₄, h₅, h0⟩

end HodgeAtoms
