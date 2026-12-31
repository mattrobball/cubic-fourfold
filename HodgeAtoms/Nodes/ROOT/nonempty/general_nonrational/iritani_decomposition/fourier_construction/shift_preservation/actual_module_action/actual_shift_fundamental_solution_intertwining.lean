module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_expansion_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_geometric_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_kernel_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_kernel_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_parity

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- On the graded bulk completion of the localized rational Givental space of
the master blowup `W`, with its lifted `T = ℂˣ`-action, Novikov variables
`Q_W`, and bulk coordinates `θ`, the rational Givental shift `𝒮` for
`β = (0, 0, 0, 1)` intertwines the actual equivariant descendant fundamental
solution `M_W(θ)` with the actual extended Seidel shift `𝕊(θ)` for the same
`β` (cocharacter `k = -1`): `𝒮 ∘ M_W(θ) = M_W(θ) ∘ 𝕊(θ)`, using the
coefficientwise localized operators. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining"]
theorem iritaniActualShiftFundamentalSolutionIntertwining
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (degree : {a : ℕ // 0 < a} → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let M := @equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree bulk hbulk
    let S := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk false
    let rationalShift := masterRationalBulkShift X I r hr hcodim g ω degree (1 : ℤ)
    rationalShift.comp M = M.comp S := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
  have hc := masterLocalizedPairing_constants_of_forall_unit X I r hr hcodim g
    (masterLocalizedPairing_unit X I r hr hcodim g)
  have hu := masterKernelUnitarity_of_geometric_expansion X I r hr hcodim g ω degree bulk hbulk
    (masterLocalizedPairing_expansion_of_constants X I r hr hcodim g hc)
  refine iritaniShiftIntertwining_of_kernel_eq_on_loops X I r hr hcodim g ω degree bulk hbulk ?_
  refine forward_kernel_identity_of_unitarity_and_section X I r hr hcodim g ω degree bulk hbulk
    hu ?_ (equivariantFundamentalSolutionCoefficient_parity X I g degree bulk hbulk)
  refine forwardSectionPairing_of_homogeneous_constant X I r hr hcodim g ω degree bulk hbulk ?_
  intro a b na nb ha hb q mb
  refine (masterLocalizedSeidelKernel_forward_iff X I r hr hcodim g degree bulk hbulk ω hc
    q mb (Polynomial.C a) (Polynomial.C b)).2 ⟨?_, ?_⟩
  · exact forwardSectionRepresented X I r hr hcodim g degree bulk hbulk a b na nb ha hb q mb
  · refine fun hn => Finset.sum_eq_zero fun j _ => finsum_eq_zero_of_forall_eq_zero fun t => ?_
    split
    · next h =>
      have hz := not_not.mp (mt (forwardSectionSupport X I r hr hcodim g degree bulk hbulk
        a b na nb ha hb q mb j t h) hn)
      rw [hz, mul_zero]
    · exact rfl

end HodgeAtoms
