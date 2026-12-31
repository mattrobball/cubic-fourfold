module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The projection morphism at the image of the tensor unit

Let `L` be a monoidal functor with right adjoint `R`. The projection morphism
`R E ⊗ K ⟶ R (E ⊗ L K)`, restricted along the transpose of a map `L 𝟙 ⟶ E`, is a transpose.
-/

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
  (L : A ⥤ B) [L.Monoidal] {R : B ⥤ A} (adj : L ⊣ R)

/-- The transpose `d'` of `d : L Q ⟶ E`, tensored with `K` and followed by the projection morphism,
is the transpose of `d` tensored with `L K`. -/
theorem homEquiv_whiskerRight_projection {Q K : A} {E : B} (d : L.obj Q ⟶ E) :
    (adj.homEquiv _ _ d ▷ K) ≫ adj.homEquiv (R.obj E ⊗ K) (E ⊗ L.obj K)
        ((Functor.Monoidal.μIso L (R.obj E) K).inv ≫ (adj.counit.app E ⊗ₘ 𝟙 (L.obj K))) =
      adj.homEquiv (Q ⊗ K) (E ⊗ L.obj K)
        ((Functor.Monoidal.μIso L Q K).inv ≫ (d ▷ L.obj K)) := by
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv, tensorHom_id,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight]
  congr 2
  rw [← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

/-- For a map `d : L 𝟙 ⟶ 𝟙`, the transpose of `d` acting on `K`, followed by the projection
morphism at the unit, is the transpose of the action on `L K` of the endomorphism of the unit given
by `d`. -/
theorem unit_projection_transpose (K : A) (d : L.obj (𝟙_ A) ⟶ 𝟙_ B) :
    (λ_ K).inv ≫ (adj.homEquiv _ _ d ▷ K) ≫
        adj.homEquiv (R.obj (𝟙_ B) ⊗ K) (𝟙_ B ⊗ L.obj K)
          ((Functor.Monoidal.μIso L (R.obj (𝟙_ B)) K).inv ≫
            (adj.counit.app (𝟙_ B) ⊗ₘ 𝟙 (L.obj K))) ≫ R.map (λ_ (L.obj K)).hom =
      adj.homEquiv K (L.obj K) ((λ_ (L.obj K)).inv ≫
        (((Functor.Monoidal.εIso L).hom ≫ d) ▷ L.obj K) ≫ (λ_ (L.obj K)).hom) := by
  rw [reassoc_of% homEquiv_whiskerRight_projection L adj d, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

end HodgeAtoms
