module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.BigJAssembly

/-- A morphism factored into distinguished triangles with the listed
fibres, in order. The last identification can be any isomorphism. -/
inductive TrianglePath {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] :
    List C → {X Y : C} → (X ⟶ Y) → Prop where
  | nil {X Y : C} (e : X ≅ Y) : TrianglePath [] e.hom
  | cons {L : C} {L₀ : List C} {X Y Z : C} {l : L ⟶ X} {s : X ⟶ Y}
      {d : Y ⟶ L⟦(1 : ℤ)⟧} {r : Y ⟶ Z} (h : Triangle.mk l s d ∈ distTriang C)
      (tail : TrianglePath L₀ r) : TrianglePath (L :: L₀) (s ≫ r)

end HodgeAtoms.BigJAssembly
