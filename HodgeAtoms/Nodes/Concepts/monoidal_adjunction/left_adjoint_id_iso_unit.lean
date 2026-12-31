module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Monoidal.Functor

import StacksFrontier.CategoryTheory.Adjunction.UnitOfRightAdjointIsoId

public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

/-- The mate identity isomorphism preserves the unit when the right-adjoint isomorphism does. -/
theorem leftAdjointIdIso_ε_of_right_ε
    {A : Type*} [Category* A] [MonoidalCategory A]
    {F G : A ⥤ A} (adj : F ⊣ G) [G.LaxMonoidal] [F.Monoidal]
    (hη : Functor.OplaxMonoidal.η F = @Functor.OplaxMonoidal.η _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal)
    (e : G ≅ 𝟭 A)
    (he : Functor.LaxMonoidal.ε G ≫ e.hom.app (𝟙_ A) = 𝟙 (𝟙_ A)) :
    Functor.LaxMonoidal.ε F ≫ (adj.leftAdjointIdIso e).hom.app (𝟙_ A) = 𝟙 (𝟙_ A) := by
  have hη_eq : (adj.leftAdjointIdIso e).hom.app (𝟙_ A) = Functor.OplaxMonoidal.η F := by
    apply (adj.homEquiv (𝟙_ A) (𝟙_ A)).injective
    rw [Adjunction.homEquiv_unit, (Stacks.CategoryTheory.Adjunction.unit_comp_map_leftAdjointIdIso_hom_app adj),
      hη, Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]
    have hinv := congrArg (· ≫ e.inv.app (𝟙_ A)) he
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp] at hinv
    exact hinv.symm
  rw [hη_eq, Functor.Monoidal.ε_η]

end CategoryTheory.Adjunction
