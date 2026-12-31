module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The pure-tensor span lies in a submodule `N` iff every generating pure tensor
`(s ⊗ m) ⊗ b` with `s ∈ S₀` and `b ∈ B₀` does. -/
theorem coneBulkPureTensorSpan_le_iff
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ)
    (S₀ : Submodule R S)
    (B₀ : Submodule R (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))))
    (N : Submodule R ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))) :
    coneBulkPureTensorSpan R S M d S₀ B₀ ≤ N ↔
      ∀ s ∈ S₀, ∀ (m : AddMonoidAlgebra R M), ∀ b ∈ B₀, (s ⊗ₜ[R] m) ⊗ₜ[R] b ∈ N := by
  rw [coneBulkPureTensorSpan, Submodule.span_le]
  constructor
  · intro h s hs m b hb
    exact h ⟨s, hs, m, b, hb, rfl⟩
  · rintro h x ⟨s, hs, m, b, hb, rfl⟩
    exact h s hs m b hb

end HodgeAtoms.BlowupCoefficientRings
