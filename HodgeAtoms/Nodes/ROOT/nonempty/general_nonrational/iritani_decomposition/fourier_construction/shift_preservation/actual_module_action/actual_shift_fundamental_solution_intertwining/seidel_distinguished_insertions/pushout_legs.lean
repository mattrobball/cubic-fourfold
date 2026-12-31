module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- In a pushout square of schemes whose two legs out of the common scheme are closed
immersions, both maps into the pushout are closed immersions. -/
theorem isClosedImmersion_of_isPushout_legs {Z X Y P : Scheme.{u}}
    {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    (h : IsPushout i j a b) [IsClosedImmersion i] [IsClosedImmersion j] :
    IsClosedImmersion a ∧ IsClosedImmersion b := by
  have : HasPushout i j := Stacks.AlgebraicGeometry.hasPushout_of_isClosedImmersion i j
  let e := h.isoPushout
  constructor
  · have ha : a = pushout.inl i j ≫ e.inv := by
      calc a = a ≫ 𝟙 P := (Category.comp_id a).symm
        _ = a ≫ (e.hom ≫ e.inv) := by rw [Iso.hom_inv_id]
        _ = (a ≫ e.hom) ≫ e.inv := (Category.assoc _ _ _).symm
        _ = pushout.inl i j ≫ e.inv := by rw [h.inl_isoPushout_hom]
    rw [ha]
    infer_instance
  · have hb : b = pushout.inr i j ≫ e.inv := by
      calc b = b ≫ 𝟙 P := (Category.comp_id b).symm
        _ = b ≫ (e.hom ≫ e.inv) := by rw [Iso.hom_inv_id]
        _ = (b ≫ e.hom) ≫ e.inv := (Category.assoc _ _ _).symm
        _ = pushout.inr i j ≫ e.inv := by rw [h.inr_isoPushout_hom]
    rw [hb]
    infer_instance

end HodgeAtoms
