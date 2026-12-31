module

public import HodgeAtoms.Nodes.«def».iritani.fourier_laurent_bulk_coefficient
import all HodgeAtoms.Nodes.«def».iritani.fourier_laurent_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

attribute [local irreducible] blowupLaurent

set_option cleanup.letToHave false in
open scoped Classical in
/-- The Fourier coefficient reader is the native Laurent coefficient reader with the
bulk order and repeated odd indices accounted for. The parity of a Fourier index is
transported along `enum`, and the scalar factor is read by the Laurent presentation
coefficient map at Z-exponent `0`. -/
theorem fourierLaurentBulkCoefficient_def
    {R : Type} [CommRing R] (r : ℤ) {C J : Type} [AddCommMonoid C] [LinearOrder J]
    {deg : C →+ ℤ} {wt : C →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (enum : J ≃ {a : ℕ // 0 < a})
    (data : ConeBulkCompletionData R (blowupLaurent R r).1
      (blowupLaurent R r).2.2.2.1 C deg wt d)
    (x : coneBulkCompletedAlgebra data) (c : C) (a : ℤ) (m : J →₀ ℕ) :
    fourierLaurentBulkCoefficient r enum data x c a m =
  let m' := Finsupp.domCongr enum m
  let word := m.toMultiset.sort
  if ∃ j, Odd (d (enum j)) ∧ 1 < m j then 0 else
    (bulkKoszulSign (fun b => (d b : ℤ)) (enum ∘ word.get) : R) *
      (blowupLaurent R r).presentation.coefficient 0 a
        (coneBulkCoefficient data c
          (m'.subtypeDomain (fun b => Even (d b)), m'.support.subtype (fun b => Odd (d b))) x) := by
  rfl

end HodgeAtoms.BlowupCoefficientRings
