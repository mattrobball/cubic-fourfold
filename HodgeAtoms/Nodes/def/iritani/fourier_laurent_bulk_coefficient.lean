module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Blueprint.Attr

public noncomputable section

namespace HodgeAtoms.BlowupCoefficientRings

attribute [local irreducible] blowupLaurent

set_option cleanup.letToHave false in
open scoped Classical in
/-- The coefficient of a Fourier bulk monomial at a cone and Laurent exponent, in loop
degree zero, over a commutative ring `R`.

The parity of a Fourier index `j : J` is transported from the completion along `enum`:
`j` is odd exactly when `d (enum j)` is odd; no independent parity on `J` is supplied.
The Fourier word is `m`'s multiset sorted in the linear order of `J`, transported along
`enum`; its Koszul sign (with weights `d` on the positive indices) is the sign of sorting
that transported word into increasing completion order. The scalar factor is the Laurent
presentation coefficient map `(blowupLaurent R r).presentation.coefficient 0 a`, at
Z-exponent `0` and A-exponent `a`, applied to the native cone-bulk coefficient. -/
@[blueprint "fourier_laurent_bulk_coefficient"]
def fourierLaurentBulkCoefficient
    {R : Type} [CommRing R] (r : ℤ) {C J : Type} [AddCommMonoid C] [LinearOrder J]
    {deg : C →+ ℤ} {wt : C →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (enum : J ≃ {a : ℕ // 0 < a})
    (data : ConeBulkCompletionData R (blowupLaurent R r).1
      (blowupLaurent R r).2.2.2.1 C deg wt d)
    (x : coneBulkCompletedAlgebra data) (c : C) (a : ℤ) (m : J →₀ ℕ) : R :=
  let m' := Finsupp.domCongr enum m
  let word := m.toMultiset.sort
  if ∃ j, Odd (d (enum j)) ∧ 1 < m j then 0 else
    (bulkKoszulSign (fun b => (d b : ℤ)) (enum ∘ word.get) : R) *
      (blowupLaurent R r).presentation.coefficient 0 a
        (coneBulkCoefficient data c
          (m'.subtypeDomain (fun b => Even (d b)), m'.support.subtype (fun b => Odd (d b))) x)

end HodgeAtoms.BlowupCoefficientRings
