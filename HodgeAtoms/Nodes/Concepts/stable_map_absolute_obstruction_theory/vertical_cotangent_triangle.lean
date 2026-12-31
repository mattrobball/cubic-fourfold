module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory Pretriangulated Limits DerivedCategory HomologySequence

universe u v

namespace HodgeAtoms.Stack

/-- The comparison of fibres of a square of obstruction theories is an
isomorphism when the lower fibre is connective and the upper fibre is
concentrated in degree zero with injective degree-zero map. -/
theorem verticalCotangentTriangleOfSquare
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {K E F Z L M : DerivedCategory C} {k : K ⟶ E} {u : E ⟶ F} {w : F ⟶ K⟦(1 : ℤ)⟧}
    {a : Z ⟶ L} {m : L ⟶ M} {b : M ⟶ Z⟦(1 : ℤ)⟧} {φ : E ⟶ L} {ψ : F ⟶ M}
    (hT : Triangle.mk k u w ∈ distTriang _) (hB : Triangle.mk a m b ∈ distTriang _)
    (hc : u ≫ ψ = φ ≫ m) (hK : K.IsGE 0) (h0 : K.IsLE 0) (hZ : Z.IsGE 0)
    (hφ : ∀ i ≥ 0, IsIso ((homologyFunctor C i).map φ))
    (hψ : ∀ i ≥ 0, IsIso ((homologyFunctor C i).map ψ))
    (hp : Epi ((homologyFunctor C (-1)).map ψ))
    (hu : Epi ((homologyFunctor C (-1)).map u)) :
    ∃ d : M ⟶ K⟦(1 : ℤ)⟧, Triangle.mk (k ≫ φ) m d ∈ distTriang _ ∧ ψ ≫ d = w := by
  obtain ⟨ρ, h, e⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hB φ ψ hc
  change k ≫ φ = ρ ≫ a at h
  change w ≫ ρ⟦(1 : ℤ)⟧' = ψ ≫ b at e
  have hi : IsIso ρ := by
    apply (DerivedCategory.isIso_iff C ρ).mpr
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · exact (isZero_of_isGE K 0 n hn).isIso (isZero_of_isGE Z 0 n hn) _
    let G := homologyFunctor C (n-1)
    let H := homologyFunctor C n
    have eu : Epi (G.map u) := by
      rcases hn.eq_or_lt with rfl | hn
      · exact hu
      · apply (epi_homologyMap_mor₂_iff _ hT (n-1) n).mpr
        exact (isZero_of_isLE K 0 n hn).eq_of_tgt _ _
    have ep : Epi (G.map ψ) := by
      rcases hn.eq_or_lt with rfl | hn
      · exact hp
      · have : IsIso (G.map ψ) := hψ _ (by omega)
        infer_instance
    have em : Epi (G.map m) := by
      have : Epi (G.map φ ≫ G.map m) := by
        rw [← G.map_comp, ← hc, G.map_comp]
        infer_instance
      exact epi_of_epi (G.map φ) _
    have mk : Mono (H.map k) := (mono_homologyMap_mor₁_iff _ hT (n-1) n).mpr
      ((epi_homologyMap_mor₂_iff _ hT (n-1) n).mp eu)
    have ma : Mono (H.map a) := (mono_homologyMap_mor₁_iff _ hB (n-1) n).mpr
      ((epi_homologyMap_mor₂_iff _ hB (n-1) n).mp em)
    let f : ComposableArrows.mk₂ (H.map k) (H.map u) ⟶
        ComposableArrows.mk₂ (H.map a) (H.map m) :=
      ComposableArrows.homMk₂ (H.map ρ) (H.map φ) (H.map ψ)
        (show H.map k ≫ H.map φ = H.map ρ ≫ H.map a by rw [← H.map_comp, h, H.map_comp])
        (show H.map u ≫ H.map ψ = H.map φ ≫ H.map m by rw [← H.map_comp, hc, H.map_comp])
    have : IsIso (H.map ψ) := hψ n hn
    exact Abelian.isIso_of_isIso_of_mono f (exact₂ _ hT n).exact_toComposableArrows
      (exact₂ _ hB n).exact_toComposableArrows mk ma (hφ n hn)
      (show Mono (H.map ψ) by infer_instance)
  refine ⟨b ≫ (inv ρ)⟦(1 : ℤ)⟧', ?_, ?_⟩
  · refine isomorphic_distinguished _ hB _
      (Triangle.isoMk _ _ (asIso ρ) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · simp [h]
    · simp
    · simp
  · rw [← Category.assoc, ← e]
    simp

end HodgeAtoms.Stack
