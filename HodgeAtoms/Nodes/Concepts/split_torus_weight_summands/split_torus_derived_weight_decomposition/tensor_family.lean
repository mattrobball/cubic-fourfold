module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single

/-!
# The copies of an object inside its tensor product with a coproduct of copies of the unit
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃ w

/-- If `ι` and `π` are orthogonal retractions, then so are the maps they induce between `K` and
its tensor product with the image of `G`. -/
theorem tensorUnitFamily_retraction
    {A : Type u₁} {D : Type u₂} [Category.{v₁} A] [Category.{v₂} D] [HasZeroMorphisms A]
    [HasZeroMorphisms D] [MonoidalCategory D] (sA : A ⥤ D) [sA.PreservesZeroMorphisms]
    (K : D) [(tensorLeft K).PreservesZeroMorphisms] {I : Type w} [DecidableEq I] {O G : A}
    (ι : I → (O ⟶ G)) (π : I → (G ⟶ O))
    (h : ∀ μ ψ, ι μ ≫ π ψ = if μ = ψ then 𝟙 O else 0)
    (u : 𝟙_ D ≅ sA.obj O) (μ ψ : I) :
    ((ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ)))) ≫
        ((𝟙 K ⊗ₘ (sA.map (π ψ) ≫ u.inv)) ≫ (ρ_ K).hom) =
      if μ = ψ then 𝟙 K else 0 := by
  have h1 : ((ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ)))) ≫
        ((𝟙 K ⊗ₘ (sA.map (π ψ) ≫ u.inv)) ≫ (ρ_ K).hom) =
      (ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ ≫ π ψ) ≫ u.inv)) ≫ (ρ_ K).hom := by
    simp only [id_tensorHom, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [h1, h]
  split
  · rw [sA.map_id, Category.id_comp, u.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  · have h0 : K ◁ (0 : 𝟙_ D ⟶ 𝟙_ D) = 0 := (tensorLeft K).map_zero _ _
    rw [sA.map_zero, zero_comp, comp_zero, h0, zero_comp, comp_zero]

/-- A coproduct decomposition of `G` into copies of `O` gives jointly epimorphic maps out of the
images of the copies of `K`. -/
theorem tensorUnitFamily_hom_ext
    {A : Type u₁} {D : Type u₂} {E : Type u₃} [Category.{v₁} A] [Category.{v₂} D]
    [Category.{v₃} E] [MonoidalCategory D] (sA : A ⥤ D) (Lq : D ⥤ E) (K : D) {I : Type w}
    [PreservesColimitsOfShape (Discrete I) sA]
    [PreservesColimitsOfShape (Discrete I) (tensorLeft K)]
    [PreservesColimitsOfShape (Discrete I) Lq]
    {O G : A} (ι : I → (O ⟶ G)) (hG : IsColimit (Cofan.mk G ι)) (u : 𝟙_ D ≅ sA.obj O)
    {W : E} (f g : Lq.obj (K ⊗ sA.obj G) ⟶ W)
    (h : ∀ μ, Lq.map ((ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ)))) ≫ f =
      Lq.map ((ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ)))) ≫ g) : f = g := by
  have h1 := isColimitCofanMkObjOfIsColimit sA _ _ hG
  have h2 := isColimitCofanMkObjOfIsColimit (tensorLeft K) _ _ h1
  obtain ⟨h3⟩ := nonempty_isColimit_cofan_of_iso _ h2 (X' := fun _ : I => K)
    (fun _ => (ρ_ K).symm ≪≫ whiskerLeftIso K u) (Iso.refl _)
    (fun μ => (ρ_ K).inv ≫ (K ◁ (u.hom ≫ sA.map (ι μ)))) (fun μ => by
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.refl_hom, Category.assoc,
        MonoidalCategory.whiskerLeft_comp]
      exact (congrArg (fun m => (ρ_ K).inv ≫ (K ◁ u.hom) ≫ m) (Category.comp_id _)).symm)
  have h4 := isColimitCofanMkObjOfIsColimit Lq _ _ h3
  exact Cofan.IsColimit.hom_ext h4 _ _ h

end HodgeAtoms
