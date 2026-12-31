module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u
variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}

/-- The curve map of an arrow of families is its fibre isomorphism followed by the
projection from the pulled-back curve. -/
theorem markedMapCurveMap_eq
    {a b : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY n)} (f : a ⟶ b) :
    markedMapCurveMap f =
      f.fiber.iso.hom.hom.curve.hom ≫ pullback.fst b.fiber.of.obj.curve.toBase f.base.left := by
  rfl

end HodgeAtoms
