module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.first_chern_pullback_trivial

/-!
# In class zero with three markings the cotangent operations of a Borel stage vanish
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On a geometric Borel stage of class zero with three markings every cotangent operation is
zero, because the marked cotangent lines are trivial. -/
theorem IsGeometricStableMapBorelStage.psi_eq_zero
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)]
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y 3 β s stage) (hβ : β = 0) (i : Fin 3) (t : ℤ)
    (x : rationalChowGroup (stage.M PUnit.unit).X t) : stage.psi PUnit.unit i t x = 0 := by
  subst hβ
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  obtain ⟨e⟩ := (lines i).property.nonempty_iso_unit_of_class_zero
  have key : ∀ (t : ℤ) (x : rationalChowGroup (stage.M PUnit.unit).X t),
      stage.psi PUnit.unit i t x = 0 := by
    rw [hstage_eq]
    intro t x
    exact @firstChernChowOperation_pullback_eq_zero_of_iso_unit _ _ _ _ _ _ _ e (inv i) t x
  exact key t x

end HodgeAtoms
