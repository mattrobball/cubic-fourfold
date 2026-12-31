module

import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe u w w' v₁ u₁

namespace HodgeAtoms

/-- The automorphism of the fibre power `Yⁿ` whose `i`-th coordinate is the `σ i`-th projection. -/
def schemePowerPerm {B : Scheme.{u}} (Y : Over B) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    schemePower Y n ⟶ schemePower Y n :=
  schemePowerLift Y n (fun i =>
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) (σ i))
      (WidePullback.π_arrow (fun _ : Fin n => Y.hom) (σ i)))


end HodgeAtoms

namespace HodgeAtoms.Stack





end HodgeAtoms.Stack
