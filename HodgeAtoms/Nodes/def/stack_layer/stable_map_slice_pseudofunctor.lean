module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed

/-!
# The pseudofunctor of genus-zero stable maps on the slice over a base scheme
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

/-- The pseudofunctor of genus-zero `n`-marked stable maps to `Y` on `Sch/S`: Mathlib's full
sub-pseudofunctor of `markedMapSlicePseudofunctor sY n` cut out by stability
(`stableMapObjectProperty sY n`), which its restriction functors preserve
(`stableMapObjectProperty_isClosed`). -/
@[blueprint "def.stack_layer.stable_map_slice_pseudofunctor"]
def stableMapSlicePseudofunctor {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  haveI := private_decl% (stableMapObjectProperty_isClosed sY n)
  (stableMapObjectProperty sY n).fullsubcategory

end HodgeAtoms.Stack
