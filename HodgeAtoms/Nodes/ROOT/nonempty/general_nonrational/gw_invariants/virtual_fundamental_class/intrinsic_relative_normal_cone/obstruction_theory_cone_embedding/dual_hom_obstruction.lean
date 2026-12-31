module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.Refinements

public section

open CategoryTheory Limits Pretriangulated Opposite

namespace HodgeAtoms

/-- Self-adjunction turns the first two arrows of a triangle into a weak kernel pair
in reverse order. Taking cohomology therefore gives an exact sequence. -/
theorem dualHom_homology_exact {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (dual : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C)
    (e : ∀ X Y : DerivedCategory C, (Y ⟶ dual.obj (op X)) ≃ (X ⟶ dual.obj (op Y)))
    (he : ∀ {X X' Y : DerivedCategory C} (g : X ⟶ X') (φ : Y ⟶ dual.obj (op X')),
      e X Y (φ ≫ dual.map g.op) = g ≫ e X' Y φ)
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (i : ℤ) :
    let H := DerivedCategory.homologyFunctor C i
    ∃ w, (ShortComplex.mk (H.map (dual.map T.mor₂.op))
      (H.map (dual.map T.mor₁.op)) w).Exact := by
  intro H
  have hz (X Y : DerivedCategory C) : e X Y 0 = 0 := by
    simpa only [zero_comp] using he (0 : X ⟶ X) (0 : Y ⟶ dual.obj (op X))
  have w : dual.map T.mor₂.op ≫ dual.map T.mor₁.op = 0 := by
    apply (e T.obj₁ _).injective
    rw [he, hz]
    have h := he T.mor₂ (𝟙 (dual.obj (op T.obj₃)))
    rw [Category.id_comp] at h
    rw [h, ← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
  obtain ⟨K, a, c, hS⟩ := distinguished_cocone_triangle₁ (dual.map T.mor₁.op)
  have ha : a ≫ dual.map T.mor₁.op = 0 := comp_distTriang_mor_zero₁₂ _ hS
  have hmate : T.mor₁ ≫ e T.obj₂ K a = 0 := by rw [← he, ha, hz]
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ T hT _ hmate
  let k := (e T.obj₃ K).symm b
  have hk : a = k ≫ dual.map T.mor₂.op := by
    apply (e T.obj₂ K).injective
    rw [he, hb, Equiv.apply_symm_apply]
  refine ⟨by rw [← Functor.map_comp, w, Functor.map_zero],
    (ShortComplex.exact_iff_exact_up_to_refinements _).2 ?_⟩
  intro U x hx
  obtain ⟨V, p, hp, y, hy⟩ :=
    (DerivedCategory.HomologySequence.exact₂ _ hS i).exact_up_to_refinements x hx
  refine ⟨V, p, hp, y ≫ H.map k, ?_⟩
  change p ≫ x = y ≫ H.map a at hy
  change p ≫ x = (y ≫ H.map k) ≫ H.map (dual.map T.mor₂.op)
  have hmap : H.map a = H.map k ≫ H.map (dual.map T.mor₂.op) :=
    (congrArg (fun l : K ⟶ dual.obj (op T.obj₂) => H.map l) hk).trans
      (H.map_comp k (dual.map T.mor₂.op))
  exact hy.trans ((congrArg (fun l => y ≫ l) hmap).trans
    (Category.assoc y (H.map k) (H.map (dual.map T.mor₂.op))).symm)

end HodgeAtoms
