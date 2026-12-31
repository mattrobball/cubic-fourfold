module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Stability as a property of objects of the pseudofunctor of marked maps on `Sch/S`
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Stability of genus-zero marked maps, as a property of objects of the pseudofunctor of
genus-zero `n`-marked maps to `Y` on `Sch/S`: over `(T, g)`, a marked map is in the property
when its underlying Tau Ceti prestable map is stable (`TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap`). -/
@[blueprint "def.stack_layer.stable_map_object_property"]
def stableMapObjectProperty {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    (markedMapSlicePseudofunctor sY n).ObjectProperty where
  prop T := fun ξ : MarkedMapObject sY T.as.unop.hom n => TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj

end HodgeAtoms.Stack
