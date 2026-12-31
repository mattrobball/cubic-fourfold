module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v u' v' w

namespace HodgeAtoms

/-- A cocone on a category-indexed diagram in a bicategory, with invertible comparison cells. -/
@[blueprint "bicategorical_cocone"]
structure BicategoricalCocone {J : Type u} [Category.{v} J] {B : Type u'}
    [Bicategory.{w, v'} B] (D : LocallyDiscrete J ⥤ᵖ B) (X : B) where
  /-- The leg at a diagram object. -/
  leg (i : J) : D.obj ⟨i⟩ ⟶ X
  /-- The invertible comparison along a diagram arrow. -/
  compare {i j : J} (f : i ⟶ j) : D.map (show (⟨i⟩ : LocallyDiscrete J) ⟶ ⟨j⟩ from ⟨f⟩) ≫
    leg j ≅ leg i
  /-- Compatibility with identities. -/
  compare_id (i : J) :
    (compare (𝟙 i)).hom = (D.mapId ⟨i⟩).hom ▷ leg i ≫ (λ_ (leg i)).hom
  /-- Compatibility with composition. -/
  compare_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (compare (f ≫ g)).hom = (D.mapComp ⟨f⟩ ⟨g⟩).hom ▷ leg k ≫ (α_ _ _ _).hom ≫
      D.map ⟨f⟩ ◁ (compare g).hom ≫ (compare f).hom

end HodgeAtoms
