module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism

/-!
# The square of a toric morphism and its product with a fixed fan

The toric scheme of a product fan is the fibre product of the toric schemes. So the product of a fan
morphism with a fixed fan is a base change, and its square with the inclusions `(id, 0)` is cartesian.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

open TauCeti.Toric

variable {N₁ N₂ N₃ V₁ V₂ V₃ : Type} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃] [Module ℝ V₁] [Module ℝ V₂] [Module ℝ V₃]
  {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} {i₃ : N₃ →+ V₃}

/-- The toric scheme of a product fan is the fibre product of the toric schemes. -/
private lemma isPullback_fst_snd (Φ : TauCeti.Toric.Fan i₁) (Θ : TauCeti.Toric.Fan i₃) :
    IsPullback (FanHom.fst Φ Θ).algebraicMap (FanHom.snd Φ Θ).algebraicMap
      Φ.algebraicRealizationStructureMap Θ.algebraicRealizationStructureMap := by
  have hf : (Φ.algebraicProdIso Θ).hom ≫ pullback.fst _ _ = (FanHom.fst Φ Θ).algebraicMap := by
    rw [Fan.algebraicProdIso_hom, Fan.algebraicProdComparison_fst]
  have hs : (Φ.algebraicProdIso Θ).hom ≫ pullback.snd _ _ = (FanHom.snd Φ Θ).algebraicMap := by
    rw [Fan.algebraicProdIso_hom, Fan.algebraicProdComparison_snd]
  exact IsPullback.of_iso_pullback ⟨by simp only
    [FanHom.algebraicMap_comp_algebraicRealizationStructureMap]⟩ (Φ.algebraicProdIso Θ) hf hs

/-- Let `h : Φ ⟶ Ψ` be a morphism of fans and `Θ` a fan containing the zero cone. The square of `h`
and `h × Θ` over the inclusions `(id, 0)` of `Φ` and `Ψ` in the products with `Θ` is cartesian on
toric schemes. -/
theorem isPullback_prod_section {Φ : TauCeti.Toric.Fan i₁} {Ψ : TauCeti.Toric.Fan i₂}
    (h : FanHom Φ Ψ) (Θ : TauCeti.Toric.Fan i₃) (s : FanHom Φ (Φ.prod Θ)) (s' : FanHom Ψ (Ψ.prod Θ))
    (hs : s.latticeMap = (AddMonoidHom.id N₁).prod 0)
    (hs' : s'.latticeMap = (AddMonoidHom.id N₂).prod 0) :
    IsPullback s.algebraicMap h.algebraicMap (h.prodMap (FanHom.id Θ)).algebraicMap
      s'.algebraicMap := by
  have h1 : IsPullback (FanHom.fst Φ Θ).algebraicMap (h.prodMap (FanHom.id Θ)).algebraicMap
      h.algebraicMap (FanHom.fst Ψ Θ).algebraicMap := by
    refine IsPullback.of_bot (h₃₁ := Θ.algebraicRealizationStructureMap)
      (v₂₁ := (FanHom.snd Ψ Θ).algebraicMap) (v₂₂ := Ψ.algebraicRealizationStructureMap) ?_ ?_
      (isPullback_fst_snd Ψ Θ)
    · have e1 : (h.prodMap (FanHom.id Θ)).algebraicMap ≫ (FanHom.snd Ψ Θ).algebraicMap =
          (FanHom.snd Φ Θ).algebraicMap := by
        rw [← FanHom.algebraicMap_comp]
        congr 1
        ext x; simp
      rw [e1, FanHom.algebraicMap_comp_algebraicRealizationStructureMap]
      exact isPullback_fst_snd Φ Θ
    · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_comp]
      congr 1
      ext x; simp
  have e2 : (FanHom.fst Φ Θ).comp s = FanHom.id Φ := FanHom.ext (by
    rw [FanHom.comp_latticeMap, FanHom.fst_latticeMap, hs]; ext x; simp)
  have e3 : (FanHom.fst Ψ Θ).comp s' = FanHom.id Ψ := FanHom.ext (by
    rw [FanHom.comp_latticeMap, FanHom.fst_latticeMap, hs']; ext x; simp)
  refine IsPullback.of_right (h₁₂ := (FanHom.fst Φ Θ).algebraicMap)
    (h₂₂ := (FanHom.fst Ψ Θ).algebraicMap) (v₁₃ := h.algebraicMap) ?_ ?_ h1
  · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_comp, e2, e3, FanHom.algebraicMap_id,
      FanHom.algebraicMap_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_comp]
    congr 1
    apply FanHom.ext
    rw [FanHom.comp_latticeMap, FanHom.comp_latticeMap, FanHom.prodMap_latticeMap, hs, hs']
    ext x <;> simp

end HodgeAtoms
