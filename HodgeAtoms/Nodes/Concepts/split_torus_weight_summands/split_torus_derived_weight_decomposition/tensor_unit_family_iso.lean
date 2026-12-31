module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single

/-!
# Tensoring a coproduct of copies of the unit with an object

If `ι : I → (O ⟶ G)` exhibits `G` as a coproduct of copies of `O`, and `u : 𝟙_ D ≅ O`
identifies the monoidal unit with `O`, then tensoring the copies with `K` exhibits `K ⊗ G`
as the coproduct of copies of `K`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

universe v u w

/-- If `ι` exhibits `G` as a coproduct of copies of `O` and `u : 𝟙_ D ≅ O`, then
`(ρ_ K).inv ≫ (K ◁ (u.hom ≫ ι μ))` exhibit `K ⊗ G` as a coproduct of copies of `K`,
provided tensoring on the left by `K` preserves `I`-indexed coproducts. -/
theorem tensorUnitFamily_isIso_sigmaDesc
    {D : Type u} [Category.{v} D] [MonoidalCategory D] {I : Type w} [HasCoproducts.{w} D] (K : D)
    [PreservesColimitsOfShape (Discrete I) (tensorLeft K)] {O G : D} (ι : I → (O ⟶ G))
    [IsIso (Sigma.desc ι)] (u : 𝟙_ D ≅ O) :
    IsIso (Sigma.desc (fun μ : I => (ρ_ K).inv ≫ (K ◁ (u.hom ≫ ι μ)))) := by
  have hG : IsColimit (Cofan.mk G ι) := by
    haveI : IsIso (Sigma.desc (Cofan.mk G ι).inj) := by
      change IsIso (Sigma.desc ι)
      infer_instance
    exact Cofan.isColimitOfIsIsoSigmaDesc (Cofan.mk G ι)
  have h2 := isColimitCofanMkObjOfIsColimit (tensorLeft K) (fun _ : I => O) ι hG
  obtain ⟨h3⟩ := nonempty_isColimit_cofan_of_iso _ h2 (X' := fun _ : I => K)
    (fun _ => (ρ_ K).symm ≪≫ whiskerLeftIso K u) (Iso.refl _)
    (fun μ => (ρ_ K).inv ≫ (K ◁ (u.hom ≫ ι μ))) (fun μ => by
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.refl_hom, Category.assoc,
        MonoidalCategory.whiskerLeft_comp]
      exact (congrArg (fun m => (ρ_ K).inv ≫ (K ◁ u.hom) ≫ m) (Category.comp_id _)).symm)
  let e := (coproductIsCoproduct (fun _ : I => K)).coconePointUniqueUpToIso h3
  have he : Sigma.desc (fun μ : I => (ρ_ K).inv ≫ (K ◁ (u.hom ≫ ι μ))) = e.hom := by
    apply Sigma.hom_ext
    intro μ
    rw [Sigma.ι_comp_desc]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct (fun _ : I => K)) h3 (Discrete.mk μ)).symm
  rw [he]
  exact e.isIso_hom

end HodgeAtoms
