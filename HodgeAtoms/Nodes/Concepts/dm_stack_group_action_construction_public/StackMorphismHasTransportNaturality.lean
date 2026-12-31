module

import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_in_groupoids_on_site
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory





/-- A stack morphism whose naturality isomorphisms are induced by object equalities. -/
def StackMorphismHasTransportNaturality {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {K L : StackInGroupoidsOn.{u, v, w, z} J}
    (α : K ⟶ L) : Prop :=
  ∀ {V W : LocallyDiscrete Cᵒᵖ} (v : V ⟶ W) (x : K.val.obj V),
    ∃ e, (α.hom.naturality v).hom.toNatTrans.app x = eqToHom e




end HodgeAtoms
