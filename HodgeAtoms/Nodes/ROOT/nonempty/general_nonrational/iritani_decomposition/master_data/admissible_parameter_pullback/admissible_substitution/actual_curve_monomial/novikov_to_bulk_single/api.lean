module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local irreducible] novikovRing actualZBulkSeriesRing zBulkSeriesRing

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The scalar Novikov homomorphism sends the Novikov monomial of a curve class to the monomial
of that class in the signed bulk series ring with `z`. -/
theorem actualNovikovToBulk_hom_single
    (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : effectiveNumericalCurveClasses Y.over.hom)
    (hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
        TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom)
          (energyOnEffectiveNumericalClasses Y.over.hom E)) ∈
        novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) E hE) :
    (actualNovikovToBulk Y E hE L φ e hφ hunit).hom ⟨_, hmem⟩ =
      actualZBulkCurveMonomial Y E hE L φ e hφ hunit d := by
  unfold actualZBulkCurveMonomial
  exact actualNovikovToBulk_hom_central Y E hE L φ e hφ hunit ⟨_, hmem⟩
    (actualNovikovSeries_exists Y E hE L φ e hφ hunit)

end HodgeAtoms
