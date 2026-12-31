module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive

/-! # Transformations around a square, applied to the terms of complexes -/

public section

open CategoryTheory

namespace HodgeAtoms

/-- A natural transformation between the two composites of a square of functors, applied to each term
of a cochain complex. -/
@[blueprint "square_transformation_on_complexes"]
noncomputable def mapCochainSquare {A B B' E : Type*} [Category* A] [Category* B] [Category* B']
    [Category* E] [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive E]
    {F : A ⥤ B} {F' : B ⥤ E} {G : A ⥤ B'} {G' : B' ⥤ E} [F.Additive] [F'.Additive] [G.Additive]
    [G'.Additive] (σ : F ⋙ F' ⟶ G ⋙ G') :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ F'.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ) where
  app X := { f i := σ.app (X.X i), comm' _ _ _ := (σ.naturality _).symm }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun i => σ.naturality (φ.f i)

end HodgeAtoms
