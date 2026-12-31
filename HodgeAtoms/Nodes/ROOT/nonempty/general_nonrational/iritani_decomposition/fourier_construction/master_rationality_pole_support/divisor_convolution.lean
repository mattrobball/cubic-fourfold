module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Algebra.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.divisor_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_recurrence

public section

namespace HodgeAtoms

/-- A relation on descendants with an extra divisor insertion clears the
restricted solution after replacing the normal class by its central part
and taking a power. -/
theorem genusZeroFundamentalSolution_divisor_convolution
    {A H F D I Idx : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H] [Ring F]
    [Zero D] [LinearOrder I]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : I → H) (odd : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (v : H) (vOdd : Bool)
    (d : D) (m : I →₀ ℕ) (s : Finset Idx) (k i : Idx → ℕ) (c : Idx → A)
    (E : H) (ρ : H →+* F) (φ : A →+* F)
    (hφ : ∀ a x, ρ (a • x) = φ a * ρ x)
    (hB : ∀ x u y, B (x * u) y = B x (u * y)) (hE : IsRightRegular (ρ E))
    (hc : ∀ j x, Commute (φ (c j)) x)
    (L : F) (hL : ∀ x, Commute L x) (N : ℕ) (hn : (L - ρ E) ^ N = 0)
    (h : ∀ q : ℕ, ∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
      ∀ b : H, ∑ j ∈ s, c j * cor d (q + k j) xs (E ^ (i j + 1) * b) = 0) :
    let P : Polynomial F := ∑ j ∈ s, Polynomial.monomial (k j) (φ (c j) * L ^ i j)
    let f := genusZeroFundamentalSolution B bulk odd cor v vOdd d m
    let a : ℤ → H := fun t => if t = 0 then f 0 else if t < 0 then f (-t).toNat else 0
    ∀ t : ℤ, t < 0 → (P ^ N).sum (fun n x => x * ρ (a (t - n))) = 0 := by
  intro P f a
  refine negative_convolution_of_normal_recurrence s k i (fun j => φ (c j)) L (ρ E)
    hc hL (fun t => ρ (a t)) N (fun _ _ => by rw [hn, mul_zero]) ?_
  intro t ht
  let q := (-t).toNat - 1
  have hr := genusZeroFundamentalSolution_restrict_divisor_relation B bulk odd cor v vOdd
    d m s (fun j => q + k j) i c E ρ φ hφ hB hE (h q)
  refine Eq.trans (Finset.sum_congr rfl ?_) hr
  intro j _
  have hk : t - (k j : ℤ) < 0 := by omega
  have he : (-(t - (k j : ℤ))).toNat = q + k j + 1 := by dsimp [q]; omega
  simp only [a, if_neg hk.ne, if_pos hk, he, f]

end HodgeAtoms
