module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- Factor the comparison through the matching family over the uncut
prestable base. The fibre of the relative change of base is also the
fibre of restriction on shifted source terms, with the prescribed map
into the uncut term and both boundary squares. -/
theorem bigJFixed_source_octahedron
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {A B C S T K : D}
    {f : A ⟶ B} {g : A ⟶ C} {d : B ⟶ C} (hg : f ≫ d = g)
    {b : B ⟶ S} {m : S ⟶ A⟦(1 : ℤ)⟧}
    {c : C ⟶ T} {n : T ⟶ A⟦(1 : ℤ)⟧}
    (uncut : Triangle.mk b m (-f⟦(1 : ℤ)⟧') ∈ distTriang D)
    (cut : Triangle.mk c n (-g⟦(1 : ℤ)⟧') ∈ distTriang D)
    {i : K ⟶ B} {j : C ⟶ K⟦(1 : ℤ)⟧}
    (change : Triangle.mk i d j ∈ distTriang D) :
    ∃ (r : S ⟶ T) (δ : T ⟶ K⟦(1 : ℤ)⟧),
      b ≫ r = d ≫ c ∧ r ≫ n = m ∧ c ≫ δ = j ∧
      Triangle.mk (i ≫ b) r δ ∈ distTriang D := by
  have h₁ : Triangle.mk f b m ∈ distTriang D :=
    (rotate_distinguished_triangle _).mpr uncut
  have h₂ : Triangle.mk g c n ∈ distTriang D :=
    (rotate_distinguished_triangle _).mpr cut
  have h₃ : Triangle.mk d j (-i⟦(1 : ℤ)⟧') ∈ distTriang D :=
    (rotate_distinguished_triangle _).mp change
  let o := Triangulated.someOctahedron hg h₁ h₃ h₂
  refine ⟨o.m₁, o.m₃, o.comm₁, o.comm₂, o.comm₃, (rotate_distinguished_triangle _).mpr ?_⟩
  change Triangle.mk o.m₁ o.m₃ (-(i ≫ b)⟦(1 : ℤ)⟧') ∈ distTriang D
  rw [Functor.map_comp, ← Preadditive.neg_comp]
  exact o.mem

end HodgeAtoms.Stack
