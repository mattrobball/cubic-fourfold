module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor

public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace HodgeAtoms

/-- Let `V → K₂ → K₃ → V[1]` and `V → L → L' → V[1]` be compatible distinguished triangles and let `v` be a triangulated
functor. Replacing `v L` and `v L'` by isomorphic objects, the images of the two triangles are again compatible distinguished
triangles. -/
theorem exists_pulled_triangle {𝓒 𝓓 : Type*} [Category* 𝓒] [Category* 𝓓] [HasZeroObject 𝓒] [HasZeroObject 𝓓]
    [HasShift 𝓒 ℤ] [HasShift 𝓓 ℤ] [Preadditive 𝓒] [Preadditive 𝓓]
    [∀ n : ℤ, (shiftFunctor 𝓒 n).Additive] [∀ n : ℤ, (shiftFunctor 𝓓 n).Additive] [Pretriangulated 𝓒] [Pretriangulated 𝓓]
    (v : 𝓒 ⥤ 𝓓) [v.CommShift ℤ] [v.IsTriangulated] {V K₂ K₃ L L' : 𝓒} {u : V ⟶ K₂} {x : K₂ ⟶ K₃} {w : K₃ ⟶ V⟦(1 : ℤ)⟧}
    (h : Triangle.mk u x w ∈ distTriang 𝓒) {φ : K₂ ⟶ L} {φ' : K₃ ⟶ L'} {m : L ⟶ L'} {δ : L' ⟶ V⟦(1 : ℤ)⟧}
    (h' : Triangle.mk (u ≫ φ) m δ ∈ distTriang 𝓒) (sq : x ≫ φ' = φ ≫ m) (hw : φ' ≫ δ = w)
    {M M' : 𝓓} (d : v.obj L ⟶ M) [IsIso d] (d' : v.obj L' ⟶ M') [IsIso d'] (m' : M ⟶ M') (hm : v.map m ≫ d' = d ≫ m') :
    ∃ (w₁ : v.obj K₃ ⟶ (v.obj V)⟦(1 : ℤ)⟧) (δ₀ : M' ⟶ (v.obj V)⟦(1 : ℤ)⟧),
      Triangle.mk (v.map u) (v.map x) w₁ ∈ distTriang 𝓓 ∧ (v.map φ' ≫ d') ≫ δ₀ = w₁ ∧
      v.map x ≫ v.map φ' ≫ d' = (v.map φ ≫ d) ≫ m' ∧
      Triangle.mk (v.map (u ≫ φ) ≫ d) m' δ₀ ∈ distTriang 𝓓 := by
  refine ⟨v.map w ≫ (v.commShiftIso (1 : ℤ)).hom.app V, inv d' ≫ v.map δ ≫ (v.commShiftIso (1 : ℤ)).hom.app V,
    v.map_distinguished _ h, ?_, ?_, ?_⟩
  · rw [← hw, v.map_comp]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [← Category.assoc, ← v.map_comp, sq, v.map_comp, Category.assoc, hm, Category.assoc]
  · refine isomorphic_distinguished _ (v.map_distinguished _ h') _
      (Triangle.isoMk _ _ (Iso.refl _) (asIso d).symm (asIso d').symm ?_ ?_ ?_)
    · change (v.map (u ≫ φ) ≫ d) ≫ inv d = 𝟙 _ ≫ v.map (u ≫ φ)
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · change m' ≫ inv d' = inv d ≫ v.map m
      rw [IsIso.comp_inv_eq, Category.assoc, hm, IsIso.inv_hom_id_assoc]
    · change (inv d' ≫ v.map δ ≫ (v.commShiftIso (1 : ℤ)).hom.app V) ≫ (𝟙 (v.obj V))⟦(1 : ℤ)⟧' =
        inv d' ≫ v.map δ ≫ (v.commShiftIso (1 : ℤ)).hom.app V
      exact (congrArg (fun q => (inv d' ≫ v.map δ ≫ (v.commShiftIso (1 : ℤ)).hom.app V) ≫ q)
        ((shiftFunctor 𝓓 (1 : ℤ)).map_id (v.obj V))).trans (Category.comp_id _)

end HodgeAtoms
