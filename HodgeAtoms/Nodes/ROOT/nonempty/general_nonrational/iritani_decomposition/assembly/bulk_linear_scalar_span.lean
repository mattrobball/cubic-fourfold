module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct DirectSum

/-- A bulk endomorphism on the last tensor factor preserves the span with scalar
coefficients restricted to any fixed complex submodule of the coefficient algebra. -/
theorem bulkRawMap_coefficient_mem
    {S : Type} [CommRing S] [Algebra ℂ S]
    {M : Type} [AddCommMonoid M] {d : {k : ℕ // 0 < k} → ℕ}
    (S₀ : Submodule ℂ S)
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
    {x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d}
    (hx : x ∈ (coneBulkPureTensorSpan ℂ S M d S₀ ⊤).comap
      (TensorProduct.congr (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M))
        (bulkSuperParityEquiv ℂ d)).toLinearMap) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈
      (coneBulkPureTensorSpan ℂ S M d S₀ ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M))
          (bulkSuperParityEquiv ℂ d)).toLinearMap := by
  classical
  let Bulk : Type := BulkSuperPolynomialAlgebra ℂ (fun a => (d a : ℤ))
  let Raw := (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk
  let e := bulkSuperParityAlgEquiv ℂ d
  let φB : Bulk →ₐ[ℂ] Bulk :=
    e.toAlgHom.comp (φ.comp e.symm.toAlgHom)
  let Pmap : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
      (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d :=
    Algebra.TensorProduct.map
      (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ
  let PmapB : Raw →ₐ[ℂ] Raw :=
    Algebra.TensorProduct.map
      (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φB
  let E := TensorProduct.congr
    (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M))
    (bulkSuperParityEquiv ℂ d)
  have hPmapB_span : ∀ y ∈ coneBulkPureTensorSpan ℂ S M d S₀ ⊤,
      PmapB y ∈ coneBulkPureTensorSpan ℂ S M d S₀ ⊤ := by
    intro y hy
    have hle : coneBulkPureTensorSpan ℂ S M d S₀ ⊤ ≤
        (coneBulkPureTensorSpan ℂ S M d S₀ ⊤).comap PmapB.toLinearMap := by
      rw [coneBulkPureTensorSpan_le_iff]
      intro s hs m b hb
      show PmapB ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈
        coneBulkPureTensorSpan ℂ S M d S₀ ⊤
      change (Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φB)
          ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ _
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact Submodule.subset_span ⟨s, hs, m, φB b, Submodule.mem_top, rfl⟩
    exact Submodule.mem_comap.mp (hle hy)
  have hE_comm : ∀ y : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d,
      E (Pmap y) = PmapB (E y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul sm b =>
        induction sm using TensorProduct.inductionOn with
        | add sm₁ sm₂ h₁ h₂ =>
            simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul s m =>
            have hE : E ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
                (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] bulkSuperParityEquiv ℂ d b := by
              change TensorProduct.map
                (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)).toLinearMap
                (bulkSuperParityEquiv ℂ d).toLinearMap
                ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) = _
              simp
            rw [hE]
            have hL : Pmap ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
                (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] φ b := by
              change (Algebra.TensorProduct.map
                (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ)
                  ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) = _
              simp
            rw [hL]
            have hE' : E ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] φ b) =
                (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] bulkSuperParityEquiv ℂ d (φ b) := by
              change TensorProduct.map
                (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)).toLinearMap
                (bulkSuperParityEquiv ℂ d).toLinearMap
                ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] φ b) = _
              simp
            rw [hE']
            have hR : PmapB ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ]
                bulkSuperParityEquiv ℂ d b) =
                (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] φB (bulkSuperParityEquiv ℂ d b) := by
              change (Algebra.TensorProduct.map
                (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φB)
                  ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] bulkSuperParityEquiv ℂ d b) = _
              simp
            rw [hR]
            apply congrArg (fun z => (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] z)
            change e (φ b) = e (φ (e.symm (e b)))
            rw [AlgEquiv.symm_apply_apply]
  have hx' : E x ∈ coneBulkPureTensorSpan ℂ S M d S₀ ⊤ := by
    exact hx
  have hmem : PmapB (E x) ∈ coneBulkPureTensorSpan ℂ S M d S₀ ⊤ :=
    hPmapB_span (E x) hx'
  have hcomm := hE_comm x
  show E (Pmap x) ∈ coneBulkPureTensorSpan ℂ S M d S₀ ⊤
  rw [hcomm]
  exact hmem

end HodgeAtoms
