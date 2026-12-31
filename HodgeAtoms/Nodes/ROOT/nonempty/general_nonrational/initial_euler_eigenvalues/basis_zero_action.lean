module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.basis_zero_is_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- If the zeroth complex Poincaré basis vector is the cup unit, it acts as the identity
on every vector of that basis. -/
@[blueprint "basis_zero_action"]
theorem basisZero_leftAction
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) n))
    (hunit : φ 0 = DirectSum.of _ 0
      (AlgebraicTopology.Singular.cohomologyUnitZero ℚ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)))) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := HodgeAtoms.singularCohomologyGSemiring T ℂ
    let cupComparison := DirectSum.congrLinearEquiv fun n =>
      (HodgeAtoms.cochainModelComparison ℂ T n).symm.toLinearEquiv
    let e := ((HodgeAtoms.quantumPoincareBasis Y φ).1).map cupComparison.symm
    ∀ l : Fin (L + 1), e 0 * e l = e l := by
  intro T H cupComparison e l
  have hzero : e 0 = 1 := by
    simpa only using HodgeAtoms.basisZero_isUnit Y L φ hunit
  rw [hzero, one_mul]

end HodgeAtoms

end
