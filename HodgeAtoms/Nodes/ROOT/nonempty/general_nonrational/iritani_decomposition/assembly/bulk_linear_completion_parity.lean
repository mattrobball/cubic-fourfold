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

/-- The raw bulk substitution induced by a linear substitution of bulk coordinates preserves
each parity submodule of the raw cone-and-bulk algebra. -/
theorem bulkLinearRawMap_parity_mem
    {S : Type} [CommRing S] [Algebra ℂ S]
    {M : Type} [AddCommMonoid M] {d : {k : ℕ // 0 < k} → ℕ}
    {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}} {hj : Function.Injective j}
    {Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d)
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    (p : ZMod 2)
    {x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d}
    (hx : x ∈ (coneBulkPureTensorSpan ℂ S M d ⊤
      ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)).map
        (bulkSuperParityEquiv ℂ d).toLinearMap)).comap
      (TensorProduct.congr (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M))
        (bulkSuperParityEquiv ℂ d)).toLinearMap) :
    Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈
      (coneBulkPureTensorSpan ℂ S M d ⊤
        ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)).map
          (bulkSuperParityEquiv ℂ d).toLinearMap)).comap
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
  let B0 : Submodule ℂ Bulk :=
    (⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)).map
      (bulkSuperParityEquiv ℂ d).toLinearMap
  have hφB_B0 : ∀ y ∈ B0, φB y ∈ B0 := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_map).mp hy
    change φB (e b) ∈ B0
    have hφB : φB (e b) = e (φ b) := by
      change e (φ (e.symm (e b))) = e (φ b)
      rw [AlgEquiv.symm_apply_apply]
    rw [hφB]
    apply Submodule.mem_map.mpr
    refine ⟨φ b, ?_, rfl⟩
    have hle : (⨆ w : ℤ,
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)) ≤
        (⨆ w : ℤ,
          CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)).comap
          φ.toLinearMap := by
      apply iSup_le
      intro w
      intro z hz
      exact Submodule.mem_iSup_of_mem w
        (bulkLinearSubstitutionSuperPolyGraded j hj Mmat hM φ hφ (w, p) z hz)
    exact Submodule.mem_comap.mp (hle hb)
  have hPmapB_span : ∀ y ∈ coneBulkPureTensorSpan ℂ S M d ⊤ B0,
      PmapB y ∈ coneBulkPureTensorSpan ℂ S M d ⊤ B0 := by
    intro y hy
    have hle : coneBulkPureTensorSpan ℂ S M d ⊤ B0 ≤
        (coneBulkPureTensorSpan ℂ S M d ⊤ B0).comap PmapB.toLinearMap := by
      rw [coneBulkPureTensorSpan_le_iff]
      intro s hs m b hb
      show PmapB ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈
        coneBulkPureTensorSpan ℂ S M d ⊤ B0
      change (Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φB)
          ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ _
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact Submodule.subset_span ⟨s, hs, m, φB b, hφB_B0 b hb, rfl⟩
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
  have hx' : E x ∈ coneBulkPureTensorSpan ℂ S M d ⊤ B0 := by
    exact hx
  have hmem : PmapB (E x) ∈ coneBulkPureTensorSpan ℂ S M d ⊤ B0 :=
    hPmapB_span (E x) hx'
  have hcomm := hE_comm x
  show E (Pmap x) ∈ coneBulkPureTensorSpan ℂ S M d ⊤ B0
  rw [hcomm]
  exact hmem

end HodgeAtoms
