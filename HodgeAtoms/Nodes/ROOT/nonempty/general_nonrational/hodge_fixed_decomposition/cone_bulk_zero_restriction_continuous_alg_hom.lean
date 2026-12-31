module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm_eq_zero_of_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.degreewise_completion_level_zero_lift_kills_canonical_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coneBulkConstantTerm_exists_algHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coneBulkConstantTerm_natBulkGenerator

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- For general cone-bulk completion data with weight positive off zero, the level-zero lift of
the raw cone-bulk constant-term map is a continuous algebra hom from the native completion to
`S` with the discrete topology, and it kills every canonical bulk generator. -/
@[blueprint "cone_bulk_zero_restriction_continuous_alg_hom"]
theorem coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (hwt : ∀ q : M, q ≠ 0 → 0 < wt q) :
    ∃ E : degreewiseBulkCoordinateCompletion data.quotData →ₐ[R] S,
      @Continuous (degreewiseBulkCoordinateCompletion data.quotData) S
          (degreewiseCompletionTopology data.quotData) ⊥ E ∧
        (∀ y, E y = degreewiseCompletionLevelZeroLift data.quotData
          (coneBulkConstantTerm R S M d) (coneBulkConstantTerm_eq_zero_of_mem data 0) y) ∧
        ∀ k : {k : ℕ // 0 < k},
          E (degreewiseCompletionCanonicalMap data.quotData
            (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
              natBulkGenerator R d k)) = 0 := by
  obtain ⟨E, hEeq, hEcont, hkill⟩ :=
    degreewiseCompletionLevelZeroLift_exists_continuousAlgHom_kills_canonicalMap_family
      data.quotData (coneBulkConstantTerm R S M d)
      (coneBulkConstantTerm_exists_algHom R S M wt hwt d)
      (coneBulkConstantTerm_eq_zero_of_mem data 0)
      (fun k => ((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        natBulkGenerator R d k)
      (fun k => coneBulkConstantTerm_natBulkGenerator R S M d k)
  refine ⟨E, hEcont, ?_, ?_⟩
  · intro y
    convert hEeq y using 1
  · intro k
    convert hkill k using 1

end HodgeAtoms
