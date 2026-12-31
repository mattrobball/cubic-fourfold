module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# The group coordinate of a map of action products along a change of groups
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The map of action products along a change of groups covers the change of groups. -/
theorem changeGroup_product_fst {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G.X ⟶ T.X)
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (coord : StackInGroupoids.Hom (schemeStack G.X.left) (schemeStack T.X.left))
    (hcoord : coord = schemeStackMap ρ.left) :
    ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
      (groupSchemeActionProductMap T.X i).left).vcomp (actFst (G := T.X) (OnBase X).toBase) =
      (actFst (G := G.X) (OnBase F).toBase).vcomp coord := by
  subst hcoord
  exact (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
    ((congrArg (fun z => (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp z)
      (groupSchemeActionProductMap_left_fst T.X i)).trans
        (groupSchemeActionProductChangeGroup_fst ρ (OnBase F)))

end HodgeAtoms
