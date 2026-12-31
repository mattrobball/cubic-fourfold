module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

public noncomputable section

namespace HodgeAtoms.BlowupCoefficientRings

/-- The finite-coordinate part of the degreewise cone-bulk completion, in the
presentation that uses a finite set of the bulk variables. -/
@[blueprint "finite_cone_bulk_completion"]
def finiteConeBulkCompletion
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (coords : Finset {a : ℕ // 0 < a}) :
    Set (degreewiseBulkCoordinateCompletion data.quotData) :=
  {x | ∀ (β : M) (ν : ({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)}),
    (∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords) →
      coneBulkCoefficient data β ν x = 0}

/-- The finite completion consists of the series whose monomials use only the
selected variables. -/
theorem mem_finiteConeBulkCompletion
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (coords : Finset {a : ℕ // 0 < a})
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    x ∈ finiteConeBulkCompletion data coords ↔
      ∀ (β : M) (ν : ({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)}),
        (∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords) →
          coneBulkCoefficient data β ν x = 0 :=
  Iff.rfl

end HodgeAtoms.BlowupCoefficientRings
