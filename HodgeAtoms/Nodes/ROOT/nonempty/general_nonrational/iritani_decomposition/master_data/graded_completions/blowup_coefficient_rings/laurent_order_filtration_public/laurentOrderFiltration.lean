module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion

public section

open scoped TensorProduct

universe u v

namespace HodgeAtoms.BlowupCoefficientRings

/-- The order filtration of the graded Laurent completion `R[z]((a))`: the elements whose
coefficient of `z^j a^k` vanishes for every `j` and every `k < m` ("order at least `m` in `a`"). -/
@[blueprint "laurent_order_filtration"]
noncomputable def laurentOrderFiltration {R : Type u} [CommRing R] {degZ degA : ℤ}
    (laur : LaurentGradedCompletionData R degZ degA) (m : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra R laur.1 := laur.2.2.1
    Submodule R laur.1 :=
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra R laur.1 := laur.2.2.1
  ⨅ (j : ℕ) (k : ℤ) (_ : k < m), LinearMap.ker (laur.2.2.2.2.1.2.2 j k)


end HodgeAtoms.BlowupCoefficientRings
