module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
import Mathlib.AlgebraicTopology.DoldKan.Compatibility
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open scoped TensorProduct DirectSum

universe u

namespace HodgeAtoms





/-- The projection from the product with one extra first coordinate onto the tail. -/
def schemePowerDropFirst {B : Scheme.{u}} (Y : Over B) (n : ℕ) :
    schemePower Y (n + 1) ⟶ schemePower Y n :=
  schemePowerLift Y n (fun i =>
    Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.hom) i.succ)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.hom) i.succ))

end HodgeAtoms

namespace HodgeAtoms.Stack







end HodgeAtoms.Stack
