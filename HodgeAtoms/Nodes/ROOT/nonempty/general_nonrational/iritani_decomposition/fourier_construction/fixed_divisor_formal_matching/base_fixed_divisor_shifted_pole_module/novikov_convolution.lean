module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api

public noncomputable section

namespace HodgeAtoms

/-- At empty bulk, a z-constant input acts by ordinary Novikov convolution
with the linear maps giving the fundamental solution on each basis column. -/
theorem fundamentalSolutionTangentCoefficient_empty_bulk_convolution
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (b : I → H) (bo : I → Bool)
    (M : D → ℕ → H →ₗ[A] H)
    (hM : ∀ d r j, genusZeroFundamentalSolution pairing bulk odd cor
      (b j) (bo j) d 0 r = M d r (b j))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (hp : ∀ d, ∀ t ∈ (p d 0).support, t.2 = 0) (d : D) (r : ℕ) :
    fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo p d 0 (-(r : ℤ)) =
      ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d,
        M e.1 r ((p e.2 0).sum fun t c => c • b t.1) := by
  classical
  rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd cor b bo p d 0 _
    (by simp), Finsupp.antidiagonal_zero]
  have hsign : bulkKoszulSign (fun j => if odd j then 1 else 0)
      (((0 : Multiset J).sort ++ (0 : Multiset J).sort).get) = (1 : ℤ) := by
    simp [bulkKoszulSign]
  simp only [Finset.sum_singleton, Finsupp.toMultiset_zero, hsign, one_zsmul]
  refine Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · exact fun e he => Finset.HasAntidiagonal.mem_antidiagonal.mpr
      ((add_comm e.2 e.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp he))
  · exact fun e he => Finset.HasAntidiagonal.mem_antidiagonal.mpr
      ((add_comm e.2 e.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp he))
  · intro e _
    unfold fundamentalSolutionPolynomialCoefficient Finsupp.sum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Prod.fst_swap, Prod.snd_swap, hp e.1 t ht, Nat.cast_zero, zero_sub, neg_neg,
      Int.toNat_natCast, map_smul, hM]
    split <;> first | rfl | omega

end HodgeAtoms
