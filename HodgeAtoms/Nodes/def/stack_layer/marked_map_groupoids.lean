module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.CategoryTheory.Core

/-!
# Groupoids of genus-zero marked maps over a base scheme

For schemes `Y`, `T` over a base scheme `S` (structure maps `sY : Y ⟶ S`, `sT : T ⟶ S`), the
groupoid of genus-zero `n`-marked maps over `T` to `Y`: the core of the full subcategory of
Tau Ceti's prestable maps (`TauCeti.AlgebraicGeometry.PrestableMap`) to the projection
`Y ×_S T ⟶ T` whose source curve has genus zero. This is the fibre over `(T, sT)` of the
pseudofunctor of marked maps on the slice over `S`. No base field: `S` is any scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

namespace Stack

noncomputable section

/-- The groupoid of genus-zero `n`-marked maps over `T` to `Y`, for `Y` and `T` over a base
scheme `S`: the core of the full subcategory of Tau Ceti prestable maps to the projection
`Y ×_S T ⟶ T` (with `n` markings) whose source curve `C ⟶ T` has genus zero. Its morphisms are
the isomorphisms of prestable maps; the groupoid structure is Mathlib's on the core. -/
@[blueprint "def.stack_layer.marked_map_groupoids"]
abbrev MarkedMapObject {Y T S : Scheme.{u}} (sY : Y ⟶ S) (sT : T ⟶ S) (n : ℕ) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory
    fun F : TauCeti.AlgebraicGeometry.PrestableMap (pullback.snd sY sT) n =>
      GenusZero F.curve.toBase)

example {Y T S : Scheme.{u}} (sY : Y ⟶ S) (sT : T ⟶ S) (n : ℕ) :
    Groupoid (MarkedMapObject sY sT n) := inferInstance

end

end Stack

end HodgeAtoms
