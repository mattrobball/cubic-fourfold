module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
import Mathlib.LinearAlgebra.TensorProduct.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The coefficient extraction of the raw cone-bulk tensor algebra sends every element whose
parity-renamed image is a sum of pure tensors with scalar factor in `S₀` into `S₀`. -/
private theorem coneTensorCoefficient_mem_of_pureTensorSpan
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) (S₀ : Submodule R S)
    (q : M) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (y : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (hy : TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
      (bulkSuperParityEquiv R d) y ∈ coneBulkPureTensorSpan R S M d S₀ ⊤) :
    coneTensorCoefficient d q mb y ∈ S₀ := by
  let E := TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
      (bulkSuperParityEquiv R d)
  let E' := TensorProduct.congr (LinearEquiv.refl R ((S ⧸ S₀) ⊗[R] AddMonoidAlgebra R M))
      (bulkSuperParityEquiv R d)
  let Φ := TensorProduct.map (TensorProduct.map S₀.mkQ
      (LinearMap.id : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M))
    (LinearMap.id : (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) →ₗ[R] _)
  let Ψ := TensorProduct.map (TensorProduct.map S₀.mkQ
      (LinearMap.id : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M))
    (LinearMap.id : BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) →ₗ[R] _)
  have hcomm : ∀ z, E' (Φ z) = Ψ (E z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [E, E', Φ, Ψ, TensorProduct.map_tmul, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, LinearMap.id_apply]
  have hΨ : coneBulkPureTensorSpan R S M d S₀ ⊤ ≤ LinearMap.ker Ψ := by
    rw [coneBulkPureTensorSpan_le_iff]
    intro s hs m b _
    rw [LinearMap.mem_ker]
    simp only [Ψ, TensorProduct.map_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S₀).2 hs, TensorProduct.zero_tmul]
  have h0 : Φ y = 0 := by
    apply E'.injective
    rw [hcomm, map_zero]
    exact hΨ hy
  have hmap := coneTensorCoefficient_map d q mb S₀.mkQ y
  rw [show TensorProduct.map (TensorProduct.map S₀.mkQ LinearMap.id) LinearMap.id y = Φ y
    from rfl, h0, map_zero, Submodule.mkQ_apply] at hmap
  exact (Submodule.Quotient.mk_eq_zero S₀).1 hmap.symm

/-- The cone-bulk coefficients of an element whose quotient classes have coefficients in
`S₀` lie in `S₀`. -/
theorem coneBulkCoefficient_mem_of_isConeBulkCoefficientLimit
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) (x : A) (hx : IsConeBulkCoefficientLimit data e S₀ x) (c : M)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    coneBulkCoefficient data c mb (e x) ∈ S₀ := by
  unfold IsConeBulkCoefficientLimit at hx
  unfold coneBulkCoefficient
  have hT : ∀ y ∈ ((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
          (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
            (bulkSuperParityEquiv R d)).toLinearMap),
      coneTensorCoefficient (R := R) (S := S) (M := M) d c mb y ∈ S₀ :=
    fun y hy => coneTensorCoefficient_mem_of_pureTensorSpan R S M d S₀ c mb y hy
  have key := degreewiseCompletionLevelLift_mem_of_degreewiseLimitIn data.quotData
    (coneBulkCoefficientLevel wt c mb) (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
    (coneTensorCoefficient_eq_zero_of_mem data c mb) _ S₀ hT
  with_reducible exact key (e x) hx

/-- The restriction to `Q = b = 0` of an element whose quotient classes have coefficients in
`S₀` lies in `S₀`. -/
theorem coneBulkZeroRestriction_mem_of_isConeBulkCoefficientLimit
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) (x : A) (hx : IsConeBulkCoefficientLimit data e S₀ x) :
    coneBulkZeroRestriction data (e x) ∈ S₀ := by
  unfold IsConeBulkCoefficientLimit at hx
  unfold coneBulkZeroRestriction degreewiseCompletionLevelZeroLift coneBulkConstantTerm
  have hT : ∀ y ∈ ((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
          (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
            (bulkSuperParityEquiv R d)).toLinearMap),
      coneTensorCoefficient (R := R) (S := S) (M := M) d 0 (0, ∅) y ∈ S₀ :=
    fun y hy => coneTensorCoefficient_mem_of_pureTensorSpan R S M d S₀ 0 (0, ∅) y hy
  have key := degreewiseCompletionLevelLift_mem_of_degreewiseLimitIn data.quotData
    0 (coneTensorCoefficient (R := R) (S := S) (M := M) d 0 (0, ∅))
    (coneBulkConstantTerm_eq_zero_of_mem data 0) _ S₀ hT
  with_reducible exact key (e x) hx

/-- `IsConeBulkCoefficientLimit data e S₀ x` holds iff `e x` lies in the
degreewise limit of the pure-tensor span submodule, pulled back along the
parity equivalence. -/
theorem isConeBulkCoefficientLimit_iff_degreewiseLimitIn
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) (x : A) :
    IsConeBulkCoefficientLimit data e S₀ x ↔
      degreewiseLimitIn data.quotData
        ((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
          (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
            (bulkSuperParityEquiv R d)).toLinearMap) (e x) := by
  rw [IsConeBulkCoefficientLimit.eq_def]

end HodgeAtoms.BlowupCoefficientRings
