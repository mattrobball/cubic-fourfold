module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.pair_top_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
import HodgeAtoms.Nodes.def.concept.poincare_dual.child2.api.coefficient_fundamental_class_value

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

set_option linter.style.haveILetI false

/-- For a smooth projective complex variety `Y` of complex dimension `n` and a complex singular
cohomology class `a` of `Y(C)` in degree `2n`, the ordinary Poincaré pairing of `a`, viewed in
degree `2n`, with `1` equals the ordinary complex integral of `a` against the complex fundamental
class of `Y(C)` for the sealed complex chart orientation. -/
theorem ordinaryPoincarePairing_top_one_eq_complexIntegral (Y : SmoothProjectiveComplexVariety)
    (a : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * TopologicalSpace.dim Y.over.left)) :
    letI : ChartedSpace (Fin (2 * TopologicalSpace.dim Y.over.left) → ℝ)
        (ComplexPoint Y.over) :=
      complexChartRealCharts (TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over)
    ordinaryPoincarePairing Y
        (DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q)
          (2 * TopologicalSpace.dim Y.over.left) a)
        1 =
      ordinaryComplexIntegral (ComplexPoint Y.over)
        (2 * TopologicalSpace.dim Y.over.left)
        (complexChartTauOrientationData (TopologicalSpace.dim Y.over.left)
          (ComplexPoint Y.over))
        (DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q)
          (2 * TopologicalSpace.dim Y.over.left) a) := by
  let n := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension n Y.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint Y.over) :=
    complexChartRealCharts n (ComplexPoint Y.over)
  let o := complexChartTauOrientationData n (ComplexPoint Y.over)
  let c₀ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Y.over)) (2 * n) :=
    (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y.over)) (2 * n)).hom
      (o.fundamentalClass (Module.finrank_fin_fun ℝ))
  have hc₀ := complexChartTauOrientationData_spec n (ComplexPoint Y.over)
  have hfund : coefficientFundamentalClass ℂ (2 * n) (ComplexPoint Y.over) o =
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1
        (TopCat.of (ComplexPoint Y.over)) (2 * n) c₀ :=
    coefficientFundamentalClass_value ℂ (2 * n) (ComplexPoint Y.over) o
  calc
    ordinaryPoincarePairing Y
        (DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q) (2 * n) a) 1
        = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) (2 * n) a
            (rationalFundamentalClass n Y.over) :=
          ordinaryPoincarePairing_integral_unit Y a
    _ = ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℂ (2 * n) a).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) (2 * n) c₀) :=
          mixedKroneckerPairing_rationalFundamentalClass_eq_of_intFundamentalClass
            n Y.over c₀ hc₀ a
    _ = ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℂ (2 * n) a).hom
          (coefficientFundamentalClass ℂ (2 * n) (ComplexPoint Y.over) o) := by
          rw [← hfund]
    _ = ordinaryComplexIntegral (ComplexPoint Y.over) (2 * n) o
          (DirectSum.of (fun q : ℕ => OrdinaryPiece (ComplexPoint Y.over) q) (2 * n) a) :=
          (ordinaryComplexIntegral_of_eq (ComplexPoint Y.over) (2 * n) o a).symm

end HodgeAtoms
