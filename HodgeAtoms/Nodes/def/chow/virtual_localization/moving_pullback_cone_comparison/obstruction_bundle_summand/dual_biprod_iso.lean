module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Preadditive

public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace HodgeAtoms

set_option autoImplicit false

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
  [Preadditive C] [MonoidalPreadditive C]

/-- The internal hom out of a binary biproduct into the monoidal unit is the biproduct of the
internal homs out of the summands, in a preadditive closed monoidal category. -/
theorem ihomBiprodDualIso (A B : C) [HasBinaryBiproduct A B]
    [HasBinaryBiproduct ((ihom A).obj (𝟙_ C)) ((ihom B).obj (𝟙_ C))] :
    ∃ e : ((ihom (A ⊞ B)).obj (𝟙_ C)) ≅
        (ihom A).obj (𝟙_ C) ⊞ (ihom B).obj (𝟙_ C),
      e.hom ≫ biprod.fst = (MonoidalClosed.pre biprod.inl).app (𝟙_ C) ∧
      e.hom ≫ biprod.snd = (MonoidalClosed.pre biprod.inr).app (𝟙_ C) ∧
      biprod.inl ≫ e.inv = (MonoidalClosed.pre (biprod.fst : A ⊞ B ⟶ A)).app (𝟙_ C) ∧
      biprod.inr ≫ e.inv = (MonoidalClosed.pre (biprod.snd : A ⊞ B ⟶ B)).app (𝟙_ C) := by
  have pre_add_app_unit : ∀ {X Y : C} (f g : X ⟶ Y),
      (MonoidalClosed.pre (f + g)).app (𝟙_ C) =
        (MonoidalClosed.pre f).app (𝟙_ C) + (MonoidalClosed.pre g).app (𝟙_ C) := by
    intro X Y f g
    apply MonoidalClosed.uncurry_injective
    simp [MonoidalClosed.uncurry_eq, MonoidalPreadditive.add_whiskerRight]
  have pre_zero_app_unit : ∀ {X Y : C},
      (MonoidalClosed.pre (0 : X ⟶ Y)).app (𝟙_ C) = 0 := by
    intro X Y
    simp [MonoidalClosed.pre]
  refine ⟨{
    hom := biprod.lift ((MonoidalClosed.pre biprod.inl).app (𝟙_ C))
      ((MonoidalClosed.pre biprod.inr).app (𝟙_ C))
    inv := biprod.desc ((MonoidalClosed.pre (biprod.fst : A ⊞ B ⟶ A)).app (𝟙_ C))
      ((MonoidalClosed.pre (biprod.snd : A ⊞ B ⟶ B)).app (𝟙_ C))
    hom_inv_id := by
      rw [biprod.lift_desc, ← CategoryTheory.NatTrans.comp_app,
        ← CategoryTheory.NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← MonoidalClosed.pre_map, ← pre_add_app_unit, biprod.total]
      simp
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [← CategoryTheory.NatTrans.comp_app, ← MonoidalClosed.pre_map,
          pre_zero_app_unit] }, biprod.lift_fst _ _, biprod.lift_snd _ _, biprod.inl_desc _ _,
    biprod.inr_desc _ _⟩

end HodgeAtoms
