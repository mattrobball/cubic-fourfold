module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u₁ v₁ u₂ v₂

/-- Abstract adjunction form of the chart-agreement equation: a morphism whose
postcomposition with a chart identification transposes to a given projection
identity already satisfies the equation before transposition. -/
@[blueprint "adjunction_map_comp_eq_of_projection"]
theorem mapComp_eq_of_homEquiv_projection
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {X Y : C} {Z : D}
    (one : X ⟶ Y) (chartHom : F.obj Y ⟶ Z) (unitMap : F.obj X ⟶ Z)
    (π : Y ⟶ G.obj Z)
    (hmate : adj.homEquiv Y Z chartHom = π)
    (hproj : one ≫ π = adj.homEquiv X Z unitMap) :
    F.map one ≫ chartHom = unitMap := by
  refine (adj.homEquiv X Z).injective ?_
  rw [Adjunction.homEquiv_naturality_left, hmate, hproj]

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra
