module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.energy_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.QRR

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For every smooth projective complex variety, the set of binary splittings of each effective
numerical curve class is finite, and zero splits only as `(0, 0)`. -/
theorem qrr_exists_splittings (F : SmoothProjectiveComplexVariety) :
    ∃ sp : effectiveNumericalCurveClasses F.structureMap →
        Finset (effectiveNumericalCurveClasses F.structureMap ×
          effectiveNumericalCurveClasses F.structureMap),
      (∀ d x, x ∈ sp d ↔ x.1 + x.2 = d) ∧ ∀ x ∈ sp 0, x = (0, 0) := by
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety F
  exact exists_splittings F.structureMap A hA

end HodgeAtoms.QRR
