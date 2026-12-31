module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.iso

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The fibrewise dual analytification isomorphism acts on fibre scalars by multiplication with
the algebraic duality pairing at the charts containing `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.dual_pullback.evaluation.geometric_section.dual_iso_apply"]
theorem dualPullbackEvaluation_geometric_section_dual_iso_apply
    (Y : Over (Spec ↧ℂ)) (M : InvertibleSheaf Y.left) (z : ComplexPoint Y) (u v : ℂ) :
    dualAnalytificationIso Y M z u v =
      Point.evaluate _
        (dualAnalytificationPairing Y M
          ((generalAnalyticLineBundle Y (InvertibleSheaf.dual M)).indexAt z)
          ((generalAnalyticLineBundle Y M).indexAt z)) z * u * v := by
  calc (dualAnalytificationIso Y M z u) v
      = ((u * Point.evaluate _
          (dualAnalytificationPairing Y M
            ((generalAnalyticLineBundle Y (InvertibleSheaf.dual M)).indexAt z)
            ((generalAnalyticLineBundle Y M).indexAt z)) z) • ContinuousLinearMap.id ℂ ℂ) v := rfl
    _ = (u * Point.evaluate _
          (dualAnalytificationPairing Y M
            ((generalAnalyticLineBundle Y (InvertibleSheaf.dual M)).indexAt z)
            ((generalAnalyticLineBundle Y M).indexAt z)) z) * v := rfl
    _ = Point.evaluate _
          (dualAnalytificationPairing Y M
            ((generalAnalyticLineBundle Y (InvertibleSheaf.dual M)).indexAt z)
            ((generalAnalyticLineBundle Y M).indexAt z)) z * u * v := by ring

end HodgeAtoms
