module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat

public section

namespace HodgeAtoms

/-- Complexifying a rational top class and then integrating gives the complex
image of its rational integral for the same homological orientation. -/
@[blueprint "HodgeAtoms.complexifyKronecker_fundamental"]
theorem complexifyKronecker_fundamental
    (F : Type) [TopologicalSpace F] [T2Space F]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)
    (y : (TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) b) :
    ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      ℂ b (rationalToComplexCohomology (TopCat.of F) b y)).hom
        (coefficientFundamentalClass ℂ b F o) =
    algebraMap ℚ ℂ (((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ b y).hom (coefficientFundamentalClass ℚ b F o)) := by
  rw [← ChernPairing.changeQC_mixedKronecker, mixedKroneckerPairing_apply,
    coefficientFundamentalClass_value, coefficientFundamentalClass_value]
  exact congrArg (fun c => ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ)
    (M := ModuleCat.of ℂ ℂ) ℂ b (rationalToComplexCohomology (TopCat.of F) b y)).hom c)
      (rationalToKHomology_comp_general (TopCat.of F) b
        ((TauCeti.uliftIntHomologyIso (TopCat.of F) b).hom
          (o.fundamentalClass (Module.finrank_fin_fun ℝ)))).symm

end HodgeAtoms
