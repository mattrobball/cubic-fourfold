module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Blueprint.Attr

public noncomputable section

namespace HodgeAtoms.BlowupCoefficientRings

-- Preserve the dependent lets in the coefficient reader.
set_option cleanup.letToHave false in
/-- Read the coefficient of a Fourier bulk monomial in its original order.
The Koszul sign accounts for sorting that word in the completion's enumeration. -/
@[blueprint "iritani_chamber_bulk_coefficient"]
def chamberBulkCoefficient {C J : Type} [AddCommMonoid C] [LinearOrder J]
    {deg : C →+ ℤ} {weight : C →+ ℝ}
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg weight (d ∘ e.symm))
    (x : coneBulkCompletedAlgebra data)
    (c : C) (m : J →₀ ℕ) : ℂ := by
  classical
  let d' := d ∘ e.symm
  let m' := Finsupp.domCongr e m
  let word := m.toMultiset.sort
  exact if ∃ a, Odd (d a) ∧ 1 < m a then 0 else
    (bulkKoszulSign (fun a => (d' a : ℤ)) (e ∘ word.get) : ℂ) *
      coneBulkCoefficient data c
        (m'.subtypeDomain (fun a => Even (d' a)), m'.support.subtype (fun a => Odd (d' a))) x

end HodgeAtoms.BlowupCoefficientRings
