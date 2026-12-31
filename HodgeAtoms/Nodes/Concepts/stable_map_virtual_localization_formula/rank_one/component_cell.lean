module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison

/-!
# The 2-cell between the two maps from a component to the ambient stack
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- If an equivariant map to the ambient stack is isomorphic to an equivariant map to the fixed
stack followed by the inclusion, the same holds for the underlying maps of stacks. -/
theorem TorusObstructionFixedData.nonempty_componentCell {k : Type} [Field k]
    (D : TorusObstructionFixedData k) (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a) :
    Nonempty (Cell((OnBase F).X, D.space.toStackOver.X;
      (D.mapToFixed F hF t).left.vcomp D.underlyingInclusion.left, (D.mapToAmbient F hF a).left)) := by
  rw [D.underlyingInclusion_spec]
  exact coherentActionUnderlyingMap_comp_iso Tor(k, 1) F D.inclusion.stack D.space.stack
    (trivialEquivariantDMStack F hF 1).action D.fixed.action D.ambient.action t
    D.equivariantInclusion a ha

end HodgeAtoms
