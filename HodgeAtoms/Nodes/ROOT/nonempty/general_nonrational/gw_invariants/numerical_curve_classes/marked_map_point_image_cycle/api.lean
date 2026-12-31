module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Coefficient of the image one-cycle of a marked map over a field. -/
@[blueprint "gw_marked_map_point_image_cycle_apply"]
theorem markedMapPointImageCycle_apply {K : Type u} [Field K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) {n : ℕ}
    (ξ : Stack.MarkedMapObject p (𝟙 (Spec (.of K))) n) (y : Y) :
    let f := ξ.of.obj.map ≫ pullback.fst p (𝟙 (Spec (.of K)))
    (markedMapPointImageCycle p ξ).1 y =
      ∑ᶠ x ∈ {x | f x = y ∧ closure {x} ∈ irreducibleComponents _ ∧
        Order.height x = 1 ∧ Order.height (f x) = 1}, (f.residueDegree x : ℤ) := by
  intro f
  let π := ξ.of.obj.curve.toBase
  let : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  let : IsNoetherian _ :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  exact imageCycle_apply f y

end HodgeAtoms
