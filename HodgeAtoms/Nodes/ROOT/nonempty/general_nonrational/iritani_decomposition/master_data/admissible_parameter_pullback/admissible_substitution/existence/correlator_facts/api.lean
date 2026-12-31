module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety) {L : ℕ}
  (φ : Module.Basis (Fin (L + 1)) ℚ
    (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
  (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)

/-- The odd profile cutoff and the extension of the reduced profile by zero. -/
theorem reducedCorrelatorCoefficient_def (i j k : Fin (L + 1))
    (c : effectiveNumericalCurveClasses Y.over.hom)
    (P : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) :
    reducedCorrelatorCoefficient Y φ deg hφ i j k c P =
  if ∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
    bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k c
      (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
  else 0 := by
  rfl

end HodgeAtoms
