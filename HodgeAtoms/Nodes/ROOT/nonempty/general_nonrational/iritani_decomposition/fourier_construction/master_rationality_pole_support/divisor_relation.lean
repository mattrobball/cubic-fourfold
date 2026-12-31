module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Algebra.Regular.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.correlator_relation
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace HodgeAtoms

/-- Transfer a descendant relation supported on a divisor to a relation on the
restricted fundamental solution, cancelling one copy of the normal class. -/
theorem genusZeroFundamentalSolution_restrict_divisor_relation
    {A H F D I Idx : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H] [Ring F]
    [Zero D] [LinearOrder I]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : I → H) (odd : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (v : H) (vOdd : Bool)
    (d : D) (m : I →₀ ℕ) (s : Finset Idx) (k i : Idx → ℕ) (c : Idx → A)
    (E : H) (ρ : H →+* F) (φ : A →+* F)
    (hφ : ∀ a x, ρ (a • x) = φ a * ρ x)
    (hB : ∀ x u y, B (x * u) y = B x (u * y)) (hE : IsRightRegular (ρ E))
    (h : ∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
      ∀ b : H, ∑ j ∈ s, c j * cor d (k j) xs (E ^ (i j + 1) * b) = 0) :
    ∑ j ∈ s, φ (c j) * (ρ (genusZeroFundamentalSolution B bulk odd cor v vOdd d m
      (k j + 1)) * ρ E ^ i j) = 0 := by
  let f := fun j => genusZeroFundamentalSolution B bulk odd cor v vOdd d m (k j + 1)
  have hz : ∑ j ∈ s, c j • (f j * E ^ (i j + 1)) = 0 := by
    apply B.injective
    rw [map_sum, map_zero]
    apply LinearMap.ext
    intro b
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, hB]
    exact genusZeroFundamentalSolution_correlator_relation B bulk odd cor v vOdd d m
      s k c (fun j => E ^ (i j + 1) * b) (fun xs hx => h xs hx b)
  apply hE
  change (∑ j ∈ s, φ (c j) * (ρ (f j) * ρ E ^ i j)) * ρ E = 0 * ρ E
  have he := congrArg ρ hz
  rw [map_sum, map_zero] at he
  rw [Finset.sum_mul, zero_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro j _
  rw [hφ, map_mul, map_pow, pow_succ, mul_assoc, mul_assoc]

end HodgeAtoms
