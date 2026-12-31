module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_expansion_input
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_geometric_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_parity

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- On the jointly graded rational Novikov and bulk completion of the master
blowup, the actual fundamental solution intertwines the transported, normalized
`E_{+1}(W)` correspondence `B₋(θ)` with the normalized negative rational shift
`x · 𝒮⁻¹`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_shift_intertwining"]
theorem iritaniInverseShiftIntertwining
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
    let Bminus := masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk true
    let xSminus := masterRationalBulkShift X I r hr hcodim g ω degree (-1)
    M.comp Bminus = xSminus.comp M := by
  classical
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
  have hc := masterLocalizedPairing_constants_of_forall_unit X I r hr hcodim g
    (masterLocalizedPairing_unit X I r hr hcodim g)
  have hu := masterKernelUnitarity_of_geometric_expansion X I r hr hcodim g ω degree bulk hbulk
    (masterLocalizedPairing_expansion_of_constants X I r hr hcodim g hc)
  refine iritaniInverseShiftIntertwining_of_kernel_eq_on_loops X I r hr hcodim g ω degree bulk hbulk ?_
  refine inverse_kernel_identity_of_unitarity_and_section X I r hr hcodim g ω degree bulk hbulk
    hu ?_ (equivariantFundamentalSolutionCoefficient_parity X I g degree bulk hbulk)
  refine inverseSectionPairing_of_homogeneous_constant X I r hr hcodim g ω degree bulk hbulk ?_
  intro a b na nb ha hb q mb
  refine (masterLocalizedSeidelKernel_inverse_iff X I r hr hcodim g degree bulk hbulk ω hc
    q mb (Polynomial.C a) (Polynomial.C b)).2 ⟨?_, ?_⟩
  · exact inverseSectionRepresented X I r hr hcodim g degree bulk hbulk a b na nb ha hb q mb
  · refine fun hn => Finset.sum_eq_zero fun j _ => finsum_eq_zero_of_forall_eq_zero fun t => ?_
    split
    · next h =>
      have hz := not_not.mp (mt (inverseSectionSupport X I r hr hcodim g degree bulk hbulk
        a b na nb ha hb q mb j t h) hn)
      rw [hz, mul_zero]
    · exact rfl

end HodgeAtoms
