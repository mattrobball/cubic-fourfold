module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_two_basis
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace HodgeAtoms

/-- A graded form of top degree `2` on a space with ranks `1, 0, 1`, with a nonzero unit in
degree `0` whose pairing computes a functional `I` on degree `2`, has the standard basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_pairing_line_basis"]
theorem graded_pairing_line_basis {K : Type*} [Field K] (H : ℕ → Type*)
    [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (B : LinearMap.BilinForm K (DirectSum ℕ H)) (I : DirectSum ℕ H →ₗ[K] K)
    (hdeg : ∀ (p q : ℕ) (x : H p) (y : H q), p + q ≠ 2 →
      B (DirectSum.of H p x) (DirectSum.of H q y) = 0)
    (hsymm : ∀ (p q : ℕ) (x : H p) (y : H q),
      B (DirectSum.of H p x) (DirectSum.of H q y) =
        (-1 : K) ^ (p * q) * B (DirectSum.of H q y) (DirectSum.of H p x))
    (one : H 0) (hone : one ≠ 0)
    (hL : ∃ β : H 2, B (DirectSum.of H 0 one) (DirectSum.of H 2 β) ≠ 0)
    (hunit : ∀ y : H 2, B (DirectSum.of H 0 one) (DirectSum.of H 2 y) = I (DirectSum.of H 2 y))
    (hfin : ∀ m, FiniteDimensional K (H m))
    (hrank : ∀ m, Module.finrank K (H m) = if Even m ∧ m ≤ 2 then 1 else 0) :
    ∃ φ₁ : H 2, ∃ b : Module.Basis (Fin 2) K (DirectSum ℕ H),
      b 0 = DirectSum.of H 0 one ∧ b 1 = DirectSum.of H 2 φ₁ ∧
      I (DirectSum.of H 2 φ₁) = 1 ∧
      B (DirectSum.of H 0 one) (DirectSum.of H 0 one) = 0 ∧
      B (DirectSum.of H 2 φ₁) (DirectSum.of H 2 φ₁) = 0 ∧
      B (DirectSum.of H 0 one) (DirectSum.of H 2 φ₁) = 1 ∧
      B (DirectSum.of H 2 φ₁) (DirectSum.of H 0 one) = 1 ∧
      ∃ bdual : Module.Basis (Fin 2) K (DirectSum ℕ H),
        bdual 0 = DirectSum.of H 2 φ₁ ∧ bdual 1 = DirectSum.of H 0 one := by
  classical
  obtain ⟨β, hβ⟩ := hL
  let c : K := B (DirectSum.of H 0 one) (DirectSum.of H 2 β)
  let φ₁ : H 2 := c⁻¹ • β
  have hB01 : B (DirectSum.of H 0 one) (DirectSum.of H 2 φ₁) = 1 := by
    have hsmul : DirectSum.of H 2 φ₁ = c⁻¹ • DirectSum.of H 2 β := by
      simp only [φ₁, ← DirectSum.lof_eq_of K, map_smul]
    rw [hsmul, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hβ
  have hφ₁ : φ₁ ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB01
    exact zero_ne_one hB01
  have hB10 : B (DirectSum.of H 2 φ₁) (DirectSum.of H 0 one) = 1 := by
    rw [hsymm 2 0 φ₁ one, hB01]
    simp
  have hs0 : ∀ x : H 0, ∃ c : K, c • one = x :=
    (finrank_eq_one_iff_of_nonzero' one hone).mp (by simpa using hrank 0)
  have hs2 : ∀ x : H 2, ∃ c : K, c • φ₁ = x :=
    (finrank_eq_one_iff_of_nonzero' φ₁ hφ₁).mp (by simpa using hrank 2)
  have hz : ∀ k, k ≠ 0 → k ≠ 2 → Subsingleton (H k) := by
    intro k hk0 hk2
    have := hfin k
    have hk : Module.finrank K (H k) = 0 := by
      rw [hrank, if_neg]
      rintro ⟨⟨r, hr⟩, hle⟩
      omega
    exact Module.finrank_zero_iff.mp hk
  obtain ⟨b, hb0, hb1, bdual, hd0, hd1⟩ := graded_two_basis H one φ₁ hone hφ₁ hs0 hs2 hz
  exact ⟨φ₁, b, hb0, hb1, (hunit φ₁).symm.trans hB01, hdeg 0 0 one one (by omega),
    hdeg 2 2 φ₁ φ₁ (by omega), hB01, hB10, bdual, hd0, hd1⟩

end HodgeAtoms
