module
public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Away

public section

universe u

namespace HodgeAtoms

/-- Affine symmetric-algebra obstruction for two split orthogonal quotient
projections: an ideal containing both induced graded-map kernels contains
every degree-one generator. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.symmetric_algebra_obstruction"]
theorem orthogonal_symmetricAlgebra_kernel_mem
    {R M F G : Type u} [CommRing R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]
    (φ : R →+* R)
    (pF : M →ₛₗ[φ] F) (pG : M →ₛₗ[φ] G) (iF : F →ₗ[R] M)
    (hFF : ∀ y : F, pF (iF y) = y)
    (hFG : ∀ y : F, pG (iF y) = 0)
    (P : Ideal (SymmetricAlgebra R M))
    (hF : ∀ a : SymmetricAlgebra R M,
      SymmetricAlgebra.hironakaGradedMap φ pF a = 0 → a ∈ P)
    (hG : ∀ a : SymmetricAlgebra R M,
      SymmetricAlgebra.hironakaGradedMap φ pG a = 0 → a ∈ P)
    (hex : ∃ v : M, SymmetricAlgebra.ι R M v ∉ P) : False := by
  obtain ⟨v, hv⟩ := hex
  have h1 : SymmetricAlgebra.ι R M (v - iF (pF v)) ∈ P := by
    apply hF
    rw [SymmetricAlgebra.gradedMap_ι]
    have hz : pF (v - iF (pF v)) = 0 := by
      rw [map_sub, hFF, sub_self]
    rw [hz, map_zero]
  have h2 : SymmetricAlgebra.ι R M (iF (pF v)) ∈ P := by
    apply hG
    rw [SymmetricAlgebra.gradedMap_ι, hFG, map_zero]
  have hvP : SymmetricAlgebra.ι R M v ∈ P := by
    have hsum := P.add_mem h1 h2
    rw [← map_add] at hsum
    have hveq : v - iF (pF v) + iF (pF v) = v := by abel
    rw [hveq] at hsum
    exact hsum
  exact hv hvP

end HodgeAtoms
