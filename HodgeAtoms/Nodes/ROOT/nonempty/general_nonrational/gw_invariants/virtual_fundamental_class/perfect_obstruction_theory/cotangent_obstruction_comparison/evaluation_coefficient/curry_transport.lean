module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Transporting an evaluation pairing to the internal Hom
-/

public section

namespace HodgeAtoms

open CategoryTheory MonoidalCategory MonoidalClosed

/-- A pairing whose adjoint is invertible identifies its second factor with the internal Hom of
any isomorphic data, compatibly with evaluation. -/
theorem exists_iso_ihom_of_isIso_curry {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalClosed C] {Ω L J Ω' J' : C} (ev : Ω ⊗ L ⟶ J) [IsIso (MonoidalClosed.curry ev)]
    (a : Ω ≅ Ω') (b : J ≅ J') :
    ∃ c : L ≅ (ihom Ω').obj J',
      (a.hom ⊗ₘ c.hom) ≫ (ihom.ev Ω').app J' = ev ≫ b.hom := by
  have h : MonoidalClosed.curry (a.inv ▷ L ≫ ev ≫ b.hom) =
      MonoidalClosed.curry ev ≫ (ihom Ω).map b.hom ≫ (MonoidalClosed.pre a.inv).app J' := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      whisker_exchange_assoc, whisker_exchange_assoc, ihom.ev_naturality]
    congr 1
    rw [← Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have : IsIso ((MonoidalClosed.pre a.inv).app J') := by
    refine ⟨(MonoidalClosed.pre a.hom).app J', ?_, ?_⟩ <;>
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simp
  have : IsIso (MonoidalClosed.curry (a.inv ▷ L ≫ ev ≫ b.hom)) := by
    rw [h]; infer_instance
  refine ⟨asIso (MonoidalClosed.curry (a.inv ▷ L ≫ ev ≫ b.hom)), ?_⟩
  rw [asIso_hom, tensorHom_def, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry, hom_inv_whiskerRight_assoc]

end HodgeAtoms
