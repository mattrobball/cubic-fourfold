module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Monoidal.Functor

import StacksFrontier.CategoryTheory.Adjunction.UnitOfRightAdjointIsoId

public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

/-- The mate identity isomorphism preserves the tensor when the right-adjoint isomorphism does. -/
theorem leftAdjointIdIso_μ_of_right_μ
    {A : Type*} [Category* A] [MonoidalCategory A]
    {F G : A ⥤ A} (adj : F ⊣ G) [G.LaxMonoidal] [F.Monoidal]
    (hδ : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal X Y)
    (e : G ≅ 𝟭 A)
    (hμ : ∀ X Y, Functor.LaxMonoidal.μ G X Y ≫ e.hom.app (X ⊗ Y) = e.hom.app X ⊗ₘ e.hom.app Y)
    (X Y : A) :
    Functor.LaxMonoidal.μ F X Y ≫ (adj.leftAdjointIdIso e).hom.app (X ⊗ Y) =
      (adj.leftAdjointIdIso e).hom.app X ⊗ₘ (adj.leftAdjointIdIso e).hom.app Y := by
  have hconj : ∀ Z : A, adj.homEquiv Z Z ((adj.leftAdjointIdIso e).hom.app Z) = e.inv.app Z := by
    intro Z
    rw [Adjunction.homEquiv_unit]
    exact (Stacks.CategoryTheory.Adjunction.unit_comp_map_leftAdjointIdIso_hom_app adj) e Z
  have hδ_eq : (adj.leftAdjointIdIso e).hom.app (X ⊗ Y) =
      Functor.OplaxMonoidal.δ F X Y ≫
        ((adj.leftAdjointIdIso e).hom.app X ⊗ₘ (adj.leftAdjointIdIso e).hom.app Y) := by
    apply (adj.homEquiv (X ⊗ Y) (X ⊗ Y)).injective
    rw [hconj (X ⊗ Y), adj.homEquiv_naturality_right, hδ X Y,
      Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom]
    rw [(Stacks.CategoryTheory.Adjunction.unit_comp_map_leftAdjointIdIso_hom_app adj) e X,
      (Stacks.CategoryTheory.Adjunction.unit_comp_map_leftAdjointIdIso_hom_app adj) e Y]
    have hinv := congrArg (fun u => (e.inv.app X ⊗ₘ e.inv.app Y) ≫ u ≫ e.inv.app (X ⊗ Y)) (hμ X Y)
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
      ← Category.assoc (e.inv.app X ⊗ₘ e.inv.app Y), tensorHom_comp_tensorHom,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app, tensorHom_id, id_whiskerRight, Category.id_comp] at hinv
    exact hinv.symm
  have h1 := congrArg (Functor.LaxMonoidal.μ F X Y ≫ ·) hδ_eq
  rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp] at h1
  exact h1

end CategoryTheory.Adjunction
