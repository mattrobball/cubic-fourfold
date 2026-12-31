module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor

public section
open CategoryTheory Limits Pretriangulated
namespace HodgeAtoms.Stack

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- To recognize a fibre after conservative pullback it suffices that local
endomorphisms preserving the first arrow are invertible. The boundary map
on the cover need not be descended. -/
theorem distinguished_of_local_fibre
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {W E B : C} (i : W ⟶ E) (p : E ⟶ B) (hi : i ≫ p = 0)
    (reflect : ∀ {V : C} (g : W ⟶ V), IsIso (F.map g) → IsIso g)
    (rigid : ∀ u : F.obj W ⟶ F.obj W, u ≫ F.map i = F.map i → IsIso u)
    (δ : F.obj B ⟶ (F.obj W)⟦(1 : ℤ)⟧)
    (hl : Triangle.mk (F.map i) (F.map p) δ ∈ distTriang D) :
    ∃ d : B ⟶ W⟦(1 : ℤ)⟧, Triangle.mk i p d ∈ distTriang C := by
  obtain ⟨V, j, d, h⟩ := distinguished_cocone_triangle₁ p
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ h i hi
  change i = g ≫ j at hg
  have hv := F.map_distinguished _ h
  obtain ⟨k, hk, hd⟩ := complete_distinguished_triangle_morphism₁ _ _ hv hl
    (𝟙 (F.obj E)) (𝟙 (F.obj B)) (by change F.map p ≫ 𝟙 _ = 𝟙 _ ≫ F.map p; simp)
  have hkiso : IsIso k :=
    isIso₁_of_isIso₂₃ (Triangle.homMk _ _ k (𝟙 (F.obj E)) (𝟙 (F.obj B)) hk
      (by change F.map p ≫ 𝟙 _ = 𝟙 _ ≫ F.map p; simp) hd) hv hl
      (by change IsIso (𝟙 (F.obj E)); infer_instance)
      (by change IsIso (𝟙 (F.obj B)); infer_instance)
  change F.map j ≫ 𝟙 _ = k ≫ F.map i at hk
  rw [Category.comp_id] at hk
  have hu : IsIso (F.map g ≫ k) := rigid _ (by
    rw [Category.assoc, ← hk, ← F.map_comp, ← hg])
  have hgiso : IsIso g := reflect g (by
    have hcancel : (F.map g ≫ k) ≫ inv k = F.map g := by simp
    exact hcancel ▸ (inferInstance : IsIso ((F.map g ≫ k) ≫ inv k)))
  refine ⟨d ≫ (inv g)⟦(1 : ℤ)⟧', isomorphic_distinguished _ h _ ?_⟩
  refine Triangle.isoMk _ _ (asIso g) (Iso.refl E) (Iso.refl B) ?_ ?_ ?_
  · simpa using hg
  · simp
  · simp

end HodgeAtoms.Stack
