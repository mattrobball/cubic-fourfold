module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicTopology.Singular.CohomologyZero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- For a smooth projective complex variety `Y` (irreducible, so `Y(ℂ)` is connected and
`H⁰(Y; ℚ) = ℚ`), in a basis `φ` of `H*(Y; ℚ)` by homogeneous classes with `φ_0 = 1`, the only member of
degree `0` is `φ_0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.degree_zero_unit"]
theorem degreeZero_eq_unit
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    ∀ i, deg i = 0 → i = 0 := by
  intro i hi
  have hpath : PathConnectedSpace (TopCat.of (ComplexPoint Y.over)) := by
    have hconn := complexPoint_connectedSpace Y.over
    exact (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace (X := Y.over)).2 hconn
  have hex : ∃ a0 : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) 0,
      φ i = DirectSum.of _ 0 a0 := by
    rw [← hi]
    · exact hφ i
  obtain ⟨a, ha⟩ := hex
  obtain ⟨r, hr⟩ := Singular.exists_smul_cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)) a
  have hsup : φ i = r • φ 0 := by
    rw [ha, hunit, ← hr, DirectSum.of_smul]
  by_contra hne
  have hrepr := congrArg φ.repr hsup
  simp only [map_smul, Module.Basis.repr_self] at hrepr
  have hi0 := congrArg (fun f => f i) hrepr
  simp [hne] at hi0

end HodgeAtoms
