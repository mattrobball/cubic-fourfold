module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import all HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient

public noncomputable section

open scoped Classical

namespace HodgeAtoms.BlowupCoefficientRings

/-- Unfolding equation of `chamberBulkCoefficient`. -/
@[blueprint "chamber_bulk_coefficient_def"]
theorem chamberBulkCoefficient_def {C J : Type} [AddCommMonoid C] [LinearOrder J]
    {deg : C →+ ℤ} {weight : C →+ ℝ}
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg weight (d ∘ e.symm))
    (x : coneBulkCompletedAlgebra data)
    (c : C) (m : J →₀ ℕ) :
    chamberBulkCoefficient e d data x c m =
      if ∃ a, Odd (d a) ∧ 1 < m a then 0 else
        (bulkKoszulSign (fun a => ((d ∘ e.symm) a : ℤ))
          (e ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℂ) *
          coneBulkCoefficient data c
            ((Finsupp.domCongr e m).subtypeDomain (fun a => Even ((d ∘ e.symm) a)),
             (Finsupp.domCongr e m).support.subtype (fun a => Odd ((d ∘ e.symm) a))) x := by
  rfl

end HodgeAtoms.BlowupCoefficientRings
