module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- If a submodule `N` of the raw cone-bulk tensor product (with natural bulk
degrees) contains every pure tensor `(s ⊗ m) ⊗ b` with `s ∈ S₀`, then the
pullback of the pure-tensor span along the parity equivalence is contained
in `N`. -/
@[blueprint "zfree_parity_pullback"]
theorem coneBulkPureTensorSpan_comap_parity_le_of_pure_mem
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ)
    (S₀ : Submodule R S)
    (N : Submodule R ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d))
    (hN : ∀ s ∈ S₀, ∀ (m : AddMonoidAlgebra R M),
      ∀ b : NatBulkSuperPolynomialAlgebra R d, (s ⊗ₜ[R] m) ⊗ₜ[R] b ∈ N) :
    (coneBulkPureTensorSpan R S M d S₀ ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
          (bulkSuperParityEquiv R d)).toLinearMap ≤ N := by
  let E := TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
    (bulkSuperParityEquiv R d)
  have hspan : coneBulkPureTensorSpan R S M d S₀ ⊤ ≤
      N.comap E.symm.toLinearMap := by
    rw [coneBulkPureTensorSpan_le_iff]
    intro s hs m b _
    show E.symm ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈ N
    show ((LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M)).symm (s ⊗ₜ[R] m)) ⊗ₜ[R]
        (bulkSuperParityEquiv R d).symm b ∈ N
    rw [LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    exact hN s hs m ((bulkSuperParityEquiv R d).symm b)
  intro x hx
  have hxN : E.symm (E x) ∈ N := hspan hx
  rwa [LinearEquiv.symm_apply_apply] at hxN

end HodgeAtoms.BlowupCoefficientRings
