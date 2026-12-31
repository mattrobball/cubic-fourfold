module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.completion_component_alg_hom

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The canonical bulk generator is a degreewise coefficient-limit element for any scalar
submodule containing one. -/
theorem isConeBulkCoefficientLimit_natBulkGenerator
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) (h1 : (1 : S) ∈ S₀)
    (k : {a : ℕ // 0 < a}) (x : A)
    (hx : e x = degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) :
    IsConeBulkCoefficientLimit data e S₀ x := by
  classical
  let y : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d :=
    ((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k
  have hyG : y ∈ data.grading (2 - (d k : ℤ)) :=
    (coneBulkCompletion_parity_split data).2 k |>.1
  have hyT : y ∈ ((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
      (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d)).toLinearMap) := by
    change TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d) y ∈ coneBulkPureTensorSpan R S M d S₀ ⊤
    refine Submodule.subset_span ⟨1, h1, 1,
      bulkSuperParityEquiv R d (natBulkGenerator R d k), Submodule.mem_top, ?_⟩
    simp only [y, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rw [isConeBulkCoefficientLimit_iff_degreewiseLimitIn]
  intro w n
  by_cases hw : w = 2 - (d k : ℤ)
  · subst w
    refine ⟨⟨y, hyG⟩, hyT, ?_⟩
    have hcomp := degreewiseCompletionComponent_canonicalMap_coe data.quotData
      (2 - (d k : ℤ)) ⟨y, hyG⟩
    rw [hx, hcomp]
  · refine ⟨0, ?_, ?_⟩
    · exact zero_mem _
    · rw [hx]
      have hzero : degreewiseCompletionComponent data.quotData
          (degreewiseCompletionCanonicalMap data.quotData (y : _)) w = 0 := by
        have hcanon := degreewiseCompletionCanonicalMap_of_mem data.quotData
          (2 - (d k : ℤ)) ⟨y, hyG⟩
        change (show ⨁ i : ℤ, ↥(data.quotData.quotientTower i).lim from
          degreewiseCompletionCanonicalMap data.quotData (y : _)) w = 0
        rw [hcanon]
        exact DirectSum.of_eq_of_ne (2 - (d k : ℤ)) w _ hw
      rw [hzero, map_zero, map_zero]
      exact (map_zero ((data.quotData.quotientTower w).limπ n)).symm

end HodgeAtoms.BlowupCoefficientRings
