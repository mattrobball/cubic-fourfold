module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Cut an extension along the first arrow of a triangle. For
distinguished triangles on `a : K ⟶ G` and on `i : G ⟶ U`, the cone of
`a ≫ i` receives the cone of `a` with the cone of `i` as quotient, and the
boundary of this last triangle is the boundary of `i` followed by the
second arrow of the first triangle. -/
theorem bigJFixed_extension_cut {K G G12 U E X : C} {a : K ⟶ G} {c : G ⟶ G12}
    {b : G12 ⟶ K⟦(1 : ℤ)⟧} {i : G ⟶ U} {v : U ⟶ E} (p : X ⟶ G) (e : E ⟶ X⟦(1 : ℤ)⟧)
    (h1 : Triangle.mk a c b ∈ distTriang C)
    (h2 : Triangle.mk i v (e ≫ p⟦(1 : ℤ)⟧') ∈ distTriang C) :
    ∃ (U' : C) (cU : U ⟶ U') (b' : U' ⟶ K⟦(1 : ℤ)⟧) (i' : G12 ⟶ U') (v' : U' ⟶ E),
      Triangle.mk (a ≫ i) cU b' ∈ distTriang C ∧
      Triangle.mk i' v' (e ≫ (p ≫ c)⟦(1 : ℤ)⟧') ∈ distTriang C ∧
      i ≫ cU = c ≫ i' ∧ i' ≫ b' = b ∧ cU ≫ v' = v ∧
      b' ≫ a⟦(1 : ℤ)⟧' = v' ≫ e ≫ p⟦(1 : ℤ)⟧' := by
  obtain ⟨U', cU, b', h3⟩ := distinguished_cocone_triangle (a ≫ i)
  obtain ⟨m₁, m₃, c1, c2, c3, c4, mem⟩ := Triangulated.someOctahedron rfl h1 h2 h3
  refine ⟨U', cU, b', m₁, m₃, h3, ?_, c1.symm, c2, c3, c4⟩
  rwa [Category.assoc, ← Functor.map_comp] at mem

end HodgeAtoms.Stack
