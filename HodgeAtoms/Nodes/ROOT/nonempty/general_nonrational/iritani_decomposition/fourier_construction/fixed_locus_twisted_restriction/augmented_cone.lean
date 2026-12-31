module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_triangle
import StacksFrontier.CategoryTheory.Triangulated.UpperRightCorner

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- The augmented fixed relative complex is the cone of the moving absolute
summand mapping to the full relative complex. Only the projected boundary
of the full triangle is needed for this comparison. -/
theorem bigJFixed_augmented_cone {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] {E G T M S U V W : C}
    {i : E ⟶ G} {b : G ⟶ T} {c : T ⟶ E⟦(1 : ℤ)⟧}
    (fixed : Triangle.mk i b c ∈ distTriang C) (j : T ⊞ M ≅ S)
    {a : U ⟶ V} {p : V ⟶ S} {d : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a p d ∈ distTriang C) (e : E ⊞ W ≅ U)
    (h : d ≫ (e.inv ≫ biprod.fst)⟦(1 : ℤ)⟧' = j.inv ≫ biprod.fst ≫ c) :
    ∃ (v : V ⟶ G ⊞ M) (w : G ⊞ M ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.inr ≫ e.hom ≫ a) v w ∈ distTriang C := by
  have split : Triangle.mk (biprod.inr ≫ e.hom) (e.inv ≫ biprod.fst) 0 ∈ distTriang C :=
    isomorphic_distinguished _ (Stacks.CategoryTheory.Triangulated.biprod_inr_triangle_distinguished E W)
      _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp))
  obtain ⟨Z,v,w,hz⟩ := distinguished_cocone_triangle ((biprod.inr ≫ e.hom) ≫ a)
  let o := Triangulated.someOctahedron rfl split full hz
  let t := isoTriangleOfIso₁₃ _ _ (bigJFixed_augmented_triangle fixed j) o.mem
    (Iso.refl _) (Iso.refl _) (by simp; simpa using h.symm)
  let k : G ⊞ M ≅ Z := Triangle.π₂.mapIso t
  refine ⟨v ≫ k.inv, k.hom ≫ w, isomorphic_distinguished _ hz _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) k ?_ ?_ ?_)⟩
  all_goals simp

end HodgeAtoms.Stack
