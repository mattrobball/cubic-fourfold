module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.basis_zero_is_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.basis_zero_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- In the cup-product basis `e` attached to a graded rational basis `φ` with `φ_0 = 1`, `e_0` is the
unit, so the cup structure constants with first index `0` are those of the identity:
`c_(0 l k) = 1` if `l = k` and `0` otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_unit"]
theorem cupMatrix_unit
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cupComparison := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let e := ((quantumPoincareBasis Y φ).1).map cupComparison.symm
    ∀ l k : Fin (L + 1), e.repr (e 0 * e l) k = if l = k then 1 else 0 := by
  intro T H cupComparison e l k
  have he0 : e 0 = 1 := by
    simpa only using basisZero_isUnit Y L φ hunit
  have hmul : e 0 * e l = e l := by
    have hmul' := basisZero_leftAction Y L φ hunit
    change ∀ i : Fin (L + 1), e 0 * e i = e i at hmul'
    exact hmul' l
  have heq : e 0 * e l = 1 * e l := by rw [he0]
  have hunit : 1 * e l = e l := heq.symm.trans hmul
  calc
    e.repr (e 0 * e l) k = e.repr (1 * e l) k := by rw [heq]
    _ = e.repr (e l) k := by rw [hunit]
    _ = if l = k then 1 else 0 := by
      classical
      by_cases h : l = k <;> simp [h]

end HodgeAtoms
