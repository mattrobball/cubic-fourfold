module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- A continuous lift of a finite linear bulk substitution preserves restriction
to zero curve and bulk variables when the weight is positive off the zero class. -/
theorem bulkLinearLift_zeroRestriction
    {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hwt : ∀ q : M, q ≠ 0 → 0 < wt q)
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {φ : Bulk[d] →ₐ[ℂ] Bulk[d]}
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    {Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData}
    (hcanon : ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk[d],
      Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
        degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p))
    (hcont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) Lhom)
    (y : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkZeroRestriction data (Lhom y) = coneBulkZeroRestriction data y := by
  classical
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := discreteTopology_bot _
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  obtain ⟨E, hE, hEeq, hkill⟩ :=
    coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom data hwt
  let ι := degreewiseCompletionCanonicalMap data.quotData
  have hraw : (E.comp Lhom).comp ι = E.comp ι := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      change E (Lhom (degreewiseCompletionCanonicalMap data.quotData
        (x ⊗ₜ[ℂ] (1 : Bulk[d])))) = E (degreewiseCompletionCanonicalMap data.quotData
          (x ⊗ₜ[ℂ] (1 : Bulk[d])))
      rw [hcanon, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    · apply natBulkSuperPoly_algHom_ext
      intro k
      let g : Bulk[d] →ₐ[ℂ] S := (E.comp ι).comp Algebra.TensorProduct.includeRight
      have hg : ∀ l, g (natBulkGenerator ℂ d l) = 0 := fun l => hkill l
      change E (Lhom (degreewiseCompletionCanonicalMap data.quotData
        ((1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗ₜ[ℂ] natBulkGenerator ℂ d k))) =
          g (natBulkGenerator ℂ d k)
      rw [hcanon, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hφ]
      change g (bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k) = _
      by_cases hk : ∃ γ, j γ = k
      · obtain ⟨γ, rfl⟩ := hk
        rw [bulkLinearSubstitution_apply_of_mem _ j Mmat hj γ]
        simp only [map_sum, map_smul, hg, smul_zero, Finset.sum_const_zero]
      · rw [bulkLinearSubstitution_apply_of_not_mem _ j Mmat k hk]
  have he : (fun x => E (Lhom x)) = fun x => E x := by
    apply Continuous.ext_on (degreewiseCompletionDenseRange data.quotData).2 (hE.comp hcont) hE
    rintro _ ⟨p, rfl⟩
    exact DFunLike.congr_fun hraw p
  rw [coneBulkZeroRestriction_def, ← hEeq, ← hEeq]
  exact congrFun he y

end HodgeAtoms
