module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity

public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- The raw odd-coordinate parity linear map on `(S ⊗_R R[M]) ⊗_R R[b]`, identity on the
coefficient and curve factors and the exterior grade involution on the bulk factor, preserves
each piece of the cone-bulk grading recorded in `ConeBulkCompletionData`, for a general
graded coefficient algebra `S`. -/
@[blueprint "cone_bulk_parity_lTensor_preserves_grading_general"]
theorem coneBulkParityLTensor_preservesGrading_general
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (GS : ℤ → Submodule R S)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (w : ℤ)
    (x : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (NatBulkSuperPolynomialAlgebra R d))
    (hx : x ∈ data.grading w) :
    LinearMap.lTensor _ (natBulkSuperParityMap R d) x ∈ data.grading w := by
  let GB : TauCeti.InternalGrading R (NatBulkSuperPolynomialAlgebra R d) ℤ :=
    ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
      (superPolyBulkFiltration R d).2.1⟩
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
  rw [hgrad_eq] at hx ⊢
  let GS_ig : TauCeti.InternalGrading R S ℤ := ⟨GS, hS_int⟩
  let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
  refine GSM.tensorProduct_piece_le_of_add_eq GB
    (C := ((GSM.tensorProduct GB).piece w).comap
      (LinearMap.lTensor _ (natBulkSuperParityMap R d)))
    (fun u₁ u₂ hu sm hsm b hb => ?_) hx
  change LinearMap.lTensor _ (natBulkSuperParityMap R d) (sm ⊗ₜ[R] b) ∈
    (GSM.tensorProduct GB).piece w
  rw [LinearMap.lTensor_tmul, ← hu]
  have hpiece := natConeBulkSuperGrading_piece R d u₂
  have hb' : b ∈ (natConeBulkSuperGrading R d).piece u₂ :=
    (congrArg (fun U => b ∈ U) hpiece).mpr hb
  have hpres := natConeBulkSuperParityMap_preservesGrading R d u₂ b hb'
  have hpres' : natBulkSuperParityMap R d b ∈ GB.piece u₂ :=
    (congrArg (fun U => natBulkSuperParityMap R (J := PNat) d b ∈ U) hpiece).mp hpres
  exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm hpres'

end HodgeAtoms
