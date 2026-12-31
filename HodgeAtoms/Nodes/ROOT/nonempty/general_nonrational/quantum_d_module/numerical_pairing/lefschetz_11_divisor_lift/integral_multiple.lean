module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.finite_homology_cohomology_lift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

open CategoryTheory

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- On a compact Hausdorff topological manifold locally homeomorphic to `ℂ^d`, every rational
singular cohomology class has a positive integer multiple that is the image of an integral
singular cohomology class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple"]
theorem exists_integralMultiple_singularCohomology
    {d : ℕ} (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (Fin d → ℂ) T] (k : ℕ)
    (y : (TopCat.of T).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :
    ∃ m : ℕ, 0 < m ∧ ∃ x : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of T) k,
      (integralCoefficientMap (TopCat.of T) k).hom
        ((cochainModelComparison ℤ (TopCat.of T) k).hom x) = (m : ℚ) • y := by
  exact exists_integralMultiple_singularCohomology_of_finite_homology T k
    (compact_integral_homology_finite (d := d) T k) y

end HodgeAtoms
