module

public import Mathlib.Analysis.Complex.Basic

public section
namespace HodgeAtoms

/-- At the two markings the base and vertical characters are nontrivial, and the
vertical character of weight k differs from the base character. Their exponents
are precisely the weights for the two corresponding summands. -/
theorem seidelMarkedSeparation {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1})
    (k c₁ c₂ n : ℤ) (hk : k = -1 ∨ k = 1) (hn : n ≠ 0)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0)
    (m : Fin 2) (v b : ℂ)
    (hv : v = (2 : ℂ) ^ (n * (c₁ - (if m = 0 then 0 else k) * c₂)))
    (hb : b = (2 : ℂ) ^ (n * c₂)) :
    let x := b ^ (if m = 0 then (1 : ℤ) else -1)
    x ≠ 1 ∧ (∀ j : Wt, v ^ j.val ≠ 1) ∧ v ^ k ≠ x ∧
    x = (2 : ℂ) ^ (n * (if m = 0 then c₂ else -c₂)) ∧
    v ^ k = (2 : ℂ) ^ (n * (if m = 0 then k * c₁ else k * c₁ - c₂)) := by
  have inj : Function.Injective fun t : ℤ => (2 : ℂ) ^ t := by
    intro r s h
    apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    simpa only [norm_zpow, Complex.norm_ofNat] using congrArg norm h
  have hpow (t : ℤ) (ht : t ≠ 0) : (2 : ℂ) ^ t ≠ 1 := by
    intro he
    exact ht (inj (he.trans (zpow_zero (2 : ℂ)).symm))
  intro x
  have hx : x = (2 : ℂ) ^ (n * (if m = 0 then c₂ else -c₂)) := by
    unfold x
    rw [hb, ← zpow_mul]
    congr 1
    split <;> ring
  have hvk : v ^ k = (2 : ℂ) ^ (n * (if m = 0 then k * c₁ else k * c₁ - c₂)) := by
    rw [hv, ← zpow_mul]
    congr 1
    rcases hk with rfl | rfl <;> split <;> ring
  refine ⟨?_, ?_, ?_, hx, hvk⟩
  · rw [hx]
    exact hpow _ (mul_ne_zero hn (by split <;> simp [h₂]))
  · intro j
    have hj : j.val = -1 ∨ j.val = 1 := by simpa using hWt j.property
    rw [hv, ← zpow_mul]
    apply hpow
    refine mul_ne_zero (mul_ne_zero hn ?_) (by omega)
    split <;> simp [h₁, h₃]
  · rw [hvk, hx]
    intro he
    have h := mul_left_cancel₀ hn (inj he)
    rcases hk with rfl | rfl <;> split at h <;> norm_num at * <;> omega

end HodgeAtoms
