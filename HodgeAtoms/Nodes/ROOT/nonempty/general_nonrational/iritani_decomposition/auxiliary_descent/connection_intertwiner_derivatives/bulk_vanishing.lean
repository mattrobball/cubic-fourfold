module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A derivation on the image of the bulk superpolynomial algebra that kills every bulk
generator kills the whole image. -/
theorem bulkPoly_derivation_eq_zero
    {R : Type*} [CommRing R] {J : Type*} (d : J → ℕ) {T : Type*} [Ring T] [Algebra R T]
    (φ : NatBulkSuperPolynomialAlgebra R d →ₐ[R] T) (D : T →ₗ[R] T)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (hb : ∀ j, D (φ (natBulkGenerator R d j)) = 0)
    (p : NatBulkSuperPolynomialAlgebra R d) : D (φ p) = 0 := by
  have hD1 : D 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, one_mul] at h
    exact add_eq_left.mp h.symm
  set A := Algebra.adjoin R (Set.range (natBulkGenerator R d)) with hA
  have hkill : ∀ q ∈ A, D (φ q) = 0 := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hb j
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [map_mul, hmul, hx, hy, zero_mul, mul_zero, add_zero]
  apply hkill
  have heven : A.comap (Algebra.TensorProduct.includeLeft :
      MvPolynomial {i : J // Even (d i)} R →ₐ[R] NatBulkSuperPolynomialAlgebra R d) = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨e, rfl⟩
    change MvPolynomial.X e ⊗ₜ[R] (1 : ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R)) ∈ A
    rw [← natBulkGenerator_of_even R d e.1 e.2]
    exact Algebra.subset_adjoin ⟨e.1, rfl⟩
  have hodd : A.comap (Algebra.TensorProduct.includeRight :
      ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R) →ₐ[R] NatBulkSuperPolynomialAlgebra R d) =
      ⊤ := by
    have htop : Algebra.adjoin R (Set.range (ExteriorAlgebra.ι R :
        ({i : J // Odd (d i)} →₀ R) →ₗ[R] _)) = ⊤ :=
      CliffordAlgebra.adjoin_range_ι
    rw [eq_top_iff, ← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨v, rfl⟩
    change (1 : MvPolynomial {i : J // Even (d i)} R) ⊗ₜ[R] ExteriorAlgebra.ι R v ∈ A
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, TensorProduct.tmul_zero]; exact A.zero_mem
    | add v w hv hw => rw [map_add, TensorProduct.tmul_add]; exact A.add_mem hv hw
    | single o r =>
      have h1 : Finsupp.single o r = r • Finsupp.single o (1 : R) := by
        simp [Finsupp.smul_single]
      rw [h1, map_smul, TensorProduct.tmul_smul, ← natBulkGenerator_of_odd R d o.1 o.2]
      exact A.smul_mem (Algebra.subset_adjoin ⟨o.1, rfl⟩) r
  induction p using TensorProduct.inductionOn with
  | add x y hx hy => exact A.add_mem hx hy
  | tmul q ξ =>
    have h1 : q ⊗ₜ[R] ξ = (Algebra.TensorProduct.includeLeft (S := R) q :
        NatBulkSuperPolynomialAlgebra R d) * Algebra.TensorProduct.includeRight ξ := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h1]
    refine A.mul_mem ?_ ?_
    · have h2 : q ∈ A.comap (Algebra.TensorProduct.includeLeft :
          MvPolynomial {i : J // Even (d i)} R →ₐ[R] NatBulkSuperPolynomialAlgebra R d) := by
        rw [heven]; exact Algebra.mem_top
      exact h2
    · have h2 : ξ ∈ A.comap (Algebra.TensorProduct.includeRight :
          ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R) →ₐ[R] NatBulkSuperPolynomialAlgebra R d) := by
        rw [hodd]; exact Algebra.mem_top
      exact h2

end HodgeAtoms
