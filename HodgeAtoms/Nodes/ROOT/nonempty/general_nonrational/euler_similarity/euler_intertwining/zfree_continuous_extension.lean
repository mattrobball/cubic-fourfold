module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_parity_pullback

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- If a continuous linear map `F` out of any module `W`, into a `T1` module,
vanishes under `F.comp g` on every pure tensor `(s ⊗ m) ⊗ b` with `s ∈ S₀`,
then `F` vanishes at every point of the closure of the `g`-image of the parity
pullback of the pure-tensor span. -/
@[blueprint "zfree_continuous_extension"]
theorem apply_eq_zero_of_mem_closure_image_of_forall_pureTensor
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {M : Type} [AddCommMonoid M] {d : {a : ℕ // 0 < a} → ℕ}
    (S₀ : Submodule R S)
    {W : Type*} [AddCommGroup W] [Module R W] [TopologicalSpace W]
    {V : Type*} [AddCommGroup V] [Module R V] [TopologicalSpace V] [T1Space V]
    (F : W →ₗ[R] V) (hF : Continuous F)
    (g : ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d) →ₗ[R] W)
    (hzero : ∀ (s : S), s ∈ S₀ → ∀ (m : AddMonoidAlgebra R M)
        (b : NatBulkSuperPolynomialAlgebra R d),
      F (g ((s ⊗ₜ[R] m) ⊗ₜ[R] b)) = 0)
    {y : W}
    (hy : y ∈ closure (g '' ↑((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
          (bulkSuperParityEquiv R d)).toLinearMap))) :
    F y = 0 := by
  have hL : (coneBulkPureTensorSpan R S M d S₀ ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
          (bulkSuperParityEquiv R d)).toLinearMap
      ≤ LinearMap.ker (F.comp g) := by
    apply coneBulkPureTensorSpan_comap_parity_le_of_pure_mem R S M d S₀
    intro s hs m b
    rw [LinearMap.mem_ker]
    exact hzero s hs m b
  have hsub : g '' ↑((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
          (bulkSuperParityEquiv R d)).toLinearMap) ⊆ F ⁻¹' {0} := by
    rintro _ ⟨x, hxL, rfl⟩
    have hx0 : (F.comp g) x = 0 := LinearMap.mem_ker.mp (hL hxL)
    show F (g x) ∈ ({0} : Set V)
    rw [Set.mem_singleton_iff]
    exact hx0
  have hclosed : IsClosed (F ⁻¹' ({0} : Set V)) := isClosed_singleton.preimage hF
  have hy0 : y ∈ F ⁻¹' ({0} : Set V) := closure_minimal hsub hclosed hy
  exact Set.mem_singleton_iff.mp hy0

end HodgeAtoms.BlowupCoefficientRings
