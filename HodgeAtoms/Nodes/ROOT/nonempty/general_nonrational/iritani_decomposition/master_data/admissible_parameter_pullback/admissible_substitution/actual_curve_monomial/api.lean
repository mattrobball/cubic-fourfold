module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The Novikov monomial of the zero curve class is one. -/
theorem actualZBulkCurveMonomial_zero
    (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    actualZBulkCurveMonomial Y E hE L φ e hφ hunit 0 = 1 := by
  unfold actualZBulkCurveMonomial
  dsimp only
  refine (congrArg _ ?_).trans (map_one _)
  exact Subtype.ext TauCeti.NovikovSeries.single_zero_one

end HodgeAtoms
