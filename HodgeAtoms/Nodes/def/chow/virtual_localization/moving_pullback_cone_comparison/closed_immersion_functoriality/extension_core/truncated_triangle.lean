module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

public section

open CategoryTheory CategoryTheory.Pretriangulated

namespace HodgeAtoms
/-- Completing a change of the middle term to a morphism of triangles preserves
degree minus one on the third term if the middle comparison is invertible in
degrees minus one and zero. This applies to projection to the lower truncation. -/
theorem coneSpecialization_truncatedTriangle {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y Z Y' : DerivedCategory B}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hs : Triangle.mk f g h ∈ distTriang _) (b : Y ⟶ Y') (f' : X ⟶ Y')
    (comm : f ≫ b = f')
    (hm : IsIso ((DerivedCategory.homologyFunctor B (-1)).map b))
    (hz : IsIso ((DerivedCategory.homologyFunctor B 0).map b)) :
    ∃ (Z' : DerivedCategory B) (g' : Y' ⟶ Z') (h' : Z' ⟶ X⟦(1 : ℤ)⟧)
      (ψ : Triangle.mk f g h ⟶ Triangle.mk f' g' h'),
      Triangle.mk f' g' h' ∈ distTriang _ ∧ ψ.hom₁ = 𝟙 X ∧ ψ.hom₂ = b ∧
      IsIso ((DerivedCategory.homologyFunctor B (-1)).map ψ.hom₃) := by
  obtain ⟨Z', g', h', ht⟩ := distinguished_cocone_triangle f'
  let S := Triangle.mk f g h
  let T := Triangle.mk f' g' h'
  have w : S.mor₁ ≫ b = 𝟙 X ≫ T.mor₁ := comm.trans (Category.id_comp f').symm
  obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism S T hs ht (𝟙 X) b w
  let ψ : S ⟶ T := ⟨𝟙 X, b, c, w, hc, hc'⟩
  refine ⟨Z', g', h', ψ, ht, rfl, rfl, ?_⟩
  let F := DerivedCategory.homologyFunctor B (-1)
  let G := DerivedCategory.homologyFunctor B 0
  let row (U : Triangle (DerivedCategory B)) : ComposableArrows B 4 :=
    ComposableArrows.mk₄ (F.map U.mor₁) (F.map U.mor₂)
      (DerivedCategory.HomologySequence.δ U (-1) 0 rfl) (G.map U.mor₁)
  have ex {U : Triangle (DerivedCategory B)} (hu : U ∈ distTriang _) : (row U).Exact :=
    ComposableArrows.exact_of_δ₀
      (DerivedCategory.HomologySequence.exact₂ _ hu (-1)).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (DerivedCategory.HomologySequence.exact₃ _ hu (-1) 0 rfl).exact_toComposableArrows
        (DerivedCategory.HomologySequence.exact₁ _ hu (-1) 0 rfl).exact_toComposableArrows)
  let ladder : row S ⟶ row T :=
    ComposableArrows.homMk₄ (F.map (𝟙 X)) (F.map b) (F.map c) (G.map (𝟙 X)) (G.map b)
      (by change F.map S.mor₁ ≫ F.map b = F.map (𝟙 X) ≫ F.map T.mor₁
          rw [← Functor.map_comp, w, Functor.map_comp])
      (by change F.map S.mor₂ ≫ F.map c = F.map b ≫ F.map T.mor₂
          rw [← Functor.map_comp, hc, Functor.map_comp])
      ((DerivedCategory.homologyFunctor B 0).homologySequenceδ_naturality ψ (-1) 0 rfl).symm
      (by change G.map S.mor₁ ≫ G.map b = G.map (𝟙 X) ≫ G.map T.mor₁
          rw [← Functor.map_comp, w, Functor.map_comp])
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (ex hs) (ex ht) ladder
    (show Epi (F.map (𝟙 X)) by infer_instance) hm
    (show IsIso (G.map (𝟙 X)) by infer_instance) (show Mono (G.map b) from IsIso.mono_of_iso _)

end HodgeAtoms
