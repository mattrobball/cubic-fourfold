module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- If a morphism `f` of cochain complexes factors as `e ≫ g` where `Q.map e` is an
isomorphism in the derived category, then the mapping cocones of `f` and `g` are isomorphic in
the derived category. -/
theorem mappingCocone_iso_of_factor
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K K' L : CochainComplex C ℤ} (e : K ⟶ K') (f : K ⟶ L) (g : K' ⟶ L)
    (hfg : f = e ≫ g) (he : IsIso (DerivedCategory.Q.map e)) :
    Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCocone f) ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCocone g)) := by
  let T₁ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle f)
  let T₂ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle g)
  have hT₁ : T₁ ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    DerivedCategory.mappingCocone_triangle_distinguished f
  have hT₂ : T₂ ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    DerivedCategory.mappingCocone_triangle_distinguished g
  have hmor₁ : T₁.mor₂ = DerivedCategory.Q.map f := by
    simp only [T₁, CategoryTheory.Functor.mapTriangle_obj,
      CategoryTheory.Pretriangulated.Triangle.mk_mor₂]
    rfl
  have hmor₂ : T₂.mor₂ = DerivedCategory.Q.map g := by
    simp only [T₂, CategoryTheory.Functor.mapTriangle_obj,
      CategoryTheory.Pretriangulated.Triangle.mk_mor₂]
    rfl
  have hcomm : T₁.mor₂ ≫ 𝟙 (DerivedCategory.Q.obj L) =
      DerivedCategory.Q.map e ≫ T₂.mor₂ := by
    have hmap := congrArg (fun k => DerivedCategory.Q.map k) hfg
    rw [Functor.map_comp] at hmap
    calc
      T₁.mor₂ ≫ 𝟙 (DerivedCategory.Q.obj L) = T₁.mor₂ := Category.comp_id _
      _ = DerivedCategory.Q.map f := hmor₁
      _ = DerivedCategory.Q.map e ≫ DerivedCategory.Q.map g := hmap
      _ = DerivedCategory.Q.map e ≫ T₂.mor₂ := by rw [hmor₂]
  obtain ⟨a, hcomm₁, hcomm₃⟩ :=
    CategoryTheory.Pretriangulated.complete_distinguished_triangle_morphism₁
      T₁ T₂ hT₁ hT₂ (DerivedCategory.Q.map e) (𝟙 (DerivedCategory.Q.obj L)) hcomm
  let φ : T₁ ⟶ T₂ :=
    CategoryTheory.Pretriangulated.Triangle.homMk T₁ T₂ a
      (DerivedCategory.Q.map e) (𝟙 (DerivedCategory.Q.obj L)) hcomm₁ hcomm hcomm₃
  have h₂ : IsIso φ.hom₂ := by
    change IsIso (DerivedCategory.Q.map e)
    exact he
  have h₃ : IsIso φ.hom₃ := by
    change IsIso (𝟙 (DerivedCategory.Q.obj L))
    infer_instance
  have h₁ : IsIso φ.hom₁ :=
    CategoryTheory.Pretriangulated.isIso₁_of_isIso₂₃ φ hT₁ hT₂ h₂ h₃
  exact ⟨asIso φ.hom₁⟩

end HodgeAtoms.Stack
