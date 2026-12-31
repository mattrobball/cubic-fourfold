module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

/-- The pushforward of the source curve's fundamental one-cycle by a marked map over a field. -/
@[blueprint "gw_marked_map_point_image_cycle"]
noncomputable def markedMapPointImageCycle {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) {n : ℕ}
    (F : Stack.MarkedMapObject p (𝟙 (Spec (.of k))) n) :=
  let π := F.of.obj.curve.toBase
  letI : PrestableFamily π := F.of.obj.curve.prestableFamily
  letI : IsNoetherian _ :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  imageCycle (F.of.obj.map ≫ pullback.fst p (𝟙 (Spec (.of k))))

end HodgeAtoms
