module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.over_prism

public section
open CategoryTheory
namespace HodgeAtoms.Stack
universe u
open PresheafPolynomial
set_option backward.isDefEq.respectTransparency false
/-- Two lifts of the same change of augmentation between polynomial resolutions
are related by a chain of simplicial homotopies over the augmentation. -/
@[blueprint "HodgeAtoms.Stack.presheafCotangentAugmentedStages_homotopy"]
theorem presheafCotangentAugmentedStages_homotopy {C : Type u} [SmallCategory C]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (f g : presheafCotangentAugmentedStages a ⋙
      Over.map (Under.homMk b rfl : Under.mk a ⟶ Under.mk (a ≫ b)) ⟶
      presheafCotangentAugmentedStages (a ≫ b)) :
    Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
  let G := (Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)).toComonad
  exact comonadResolutionOverHomotopy G
    (Under.homMk b rfl : Under.mk a ⟶ Under.mk (a ≫ b)) f g
end HodgeAtoms.Stack
