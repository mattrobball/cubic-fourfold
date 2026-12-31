module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- At every geometric Borel stage the operations of the cotangent
lines at any two markings commute on all Chow classes. -/
theorem IsGeometricStableMapBorelStage.psi_comm
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (i j : Fin n) :
    ∀ (t : ℤ) (x : rationalChowGroup (stage.M PUnit.unit).X t),
      stage.psi PUnit.unit j (t - 1) (stage.psi PUnit.unit i t x) =
      stage.psi PUnit.unit i (t - 1) (stage.psi PUnit.unit j t x) := by
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  intro t x
  exact @firstChernChowOperation_commutativity ℂ _ _ _ _ _ (inv j) (inv i) t x

end HodgeAtoms
