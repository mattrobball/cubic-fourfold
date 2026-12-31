module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.FunLike.Fintype
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

/-- The automorphism representation of a bundled action on a specified object. -/
def actionAutOn {C : Type*} [Category C] {G : Type*} [Group G]
    {X : C} (A : Action C G) (h : A.V = X) : G →* Aut X :=
  h ▸ A.ρAut


namespace TargetPresheafAction







end TargetPresheafAction



section ActionConstructions































end ActionConstructions

end HodgeAtoms
