module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense.canonical_range_le_adjoin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range

public section

namespace HodgeAtoms

open BlowupCoefficientRings

@[blueprint "HodgeAtoms.bulkFreeSubstitutionCanonicalAdjoinDense"]
theorem bulkFreeSubstitutionCanonicalAdjoinDense
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    @Dense
      (degreewiseBulkCoordinateCompletion data.quotData)
      (degreewiseCompletionTopology data.quotData)
      (Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar degA laur C degC wt d data) ∪
          ({(laurentConeBulkGenerators degA laur C degC wt d data).1} ∪
            (Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 ∪
              Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2))) :
        Set (degreewiseBulkCoordinateCompletion data.quotData)) := by
  have hdense := (degreewiseCompletionDenseRange data.quotData).2
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  exact hdense.mono (bulkFreeSubstitutionCanonicalRangeLeLaurentAdjoin degA laur degC wt data)

end HodgeAtoms
