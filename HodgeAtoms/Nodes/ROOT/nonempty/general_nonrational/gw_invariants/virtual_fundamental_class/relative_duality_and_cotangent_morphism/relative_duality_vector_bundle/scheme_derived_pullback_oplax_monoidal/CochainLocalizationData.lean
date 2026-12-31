module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

public section

open CategoryTheory

namespace HodgeAtoms.SchemeFlatCochain

universe u w

/-- A functor from the full subcategory selected by `S` to the derived category, together with
the morphisms it inverts, where this functor is a localization at that morphism property. -/
structure CochainLocalizationData {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [HasDerivedCategory.{w} A] (S : ObjectProperty (CochainComplex A ℤ)) where
  /-- The functor to the derived category. -/
  functor : S.FullSubcategory ⥤ DerivedCategory A
  /-- The class of morphisms to be inverted. -/
  weakEquivalences : MorphismProperty S.FullSubcategory
  /-- The functor exhibits the derived category as the localization at these morphisms. -/
  isLocalization : functor.IsLocalization weakEquivalences

end HodgeAtoms.SchemeFlatCochain
