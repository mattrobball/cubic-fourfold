module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration

public section

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- Membership in the order filtration of a graded Laurent completion: an element has order at
least `m` in `a` iff its coefficient of `z^j a^k` vanishes for every `j` and every `k < m`. -/
theorem mem_laurentOrderFiltration_iff {R : Type u} [CommRing R] {degZ degA : ℤ}
    (laur : LaurentGradedCompletionData R degZ degA) (m : ℤ) (x : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra R laur.1 := laur.2.2.1
    x ∈ laurentOrderFiltration laur m ↔ ∀ (j : ℕ) (k : ℤ), k < m → laur.2.2.2.2.1.2.2 j k x = 0 := by
  simp only [laurentOrderFiltration, Submodule.mem_iInf, LinearMap.mem_ker]

end HodgeAtoms.BlowupCoefficientRings
