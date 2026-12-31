module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

public section
open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
namespace HodgeAtoms

/-- For a cone of amplitude at least minus one, retain the degree-zero term of
the target presentation. The new negative term also lies in a triangle with
the old negative term and the object being divided out. -/
theorem bigJFixed_cone_cover {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {D B : C} {E G R : DerivedCategory C}
    {i : (singleFunctor C 0).obj D ⟶ (singleFunctor C 0).obj B}
    {j : (singleFunctor C 0).obj B ⟶ G} {δ : G ⟶ ((singleFunctor C 0).obj D)⟦1⟧}
    (pres : Triangle.mk i j δ ∈ distTriang _)
    {a : E ⟶ G} {b : G ⟶ R} {c : R ⟶ E⟦1⟧}
    (cone : Triangle.mk a b c ∈ distTriang _) (hl : E.IsLE 0) (hg : R.IsGE (-1)) :
    ∃ (K : C) (d : K ⟶ B) (e : R ⟶ ((singleFunctor C 0).obj K)⟦1⟧)
      (l : D ⟶ K) (p : (singleFunctor C 0).obj K ⟶ E),
      Triangle.mk ((singleFunctor C 0).map d) (j ≫ b) e ∈ distTriang _ ∧
      Triangle.mk ((singleFunctor C 0).map l) p (a ≫ δ) ∈ distTriang _ ∧
      (singleFunctor C 0).map (l ≫ d) = i := by
  let S := singleFunctor C 0
  obtain ⟨Z,u,v,tri⟩ := distinguished_cocone_triangle₁ (j ≫ b)
  let o := Triangulated.someOctahedron' (show j ≫ b = j ≫ b from rfl) pres cone tri
  have : Z.IsLE 0 := TStructure.t.isLE₂ _ o.mem 0
    (show (S.obj D).IsLE 0 by infer_instance) hl
  have : Z.IsGE 0 := TStructure.t.isGE₁ _ tri 0
    (show (S.obj B).IsGE 0 by infer_instance) hg
  obtain ⟨K,⟨f⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z 0
  let d := S.preimage (f.inv ≫ u)
  let l := S.preimage (o.m₁ ≫ f.hom)
  have hd : S.map d = f.inv ≫ u := S.map_preimage _
  have hL : S.map l = o.m₁ ≫ f.hom := S.map_preimage _
  refine ⟨K,d,v ≫ f.hom⟦(1 : ℤ)⟧',l,f.inv ≫ o.m₃,?_,?_,?_⟩
  · exact isomorphic_distinguished _ tri _
      (Triangle.isoMk _ _ f.symm (Iso.refl _) (Iso.refl _) (by simp [S, d])
        (by simp) (by simp [← Functor.map_comp]))
  · exact isomorphic_distinguished _ o.mem _
      (Triangle.isoMk _ _ (Iso.refl _) f.symm (Iso.refl _) (by simp [S, l])
        (by simp) (by simp))
  · change S.map (l ≫ d) = i
    rw [Functor.map_comp, hL, hd, Category.assoc, Iso.hom_inv_id_assoc]
    exact o.comm₁

end HodgeAtoms
