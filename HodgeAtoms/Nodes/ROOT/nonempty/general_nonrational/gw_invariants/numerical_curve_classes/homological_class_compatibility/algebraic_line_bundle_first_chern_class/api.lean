module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The algebraic line bundle first Chern class is represented by the integral singular Chern
class of the analytic line bundle. -/
theorem algebraicLineBundleFirstChernClass_eq_integralFirstChernClass
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let Z := generalAnalyticLineBundle Y L
    letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    algebraicLineBundleFirstChernClass Y d L =
      integralFirstChernClass d (ComplexPoint Y) Z.Fiber := by
  let Z := generalAnalyticLineBundle Y L
  letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  change algebraicLineBundleFirstChernClass Y d L =
    integralFirstChernClass d (ComplexPoint Y) Z.Fiber
  dsimp only [algebraicLineBundleFirstChernClass]

end HodgeAtoms
