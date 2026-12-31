module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_section_compatibility"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_section_compatibility»
    (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules) (s : O ⟶ L) [Mono s]
      (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
      (τ : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ≅ I.toModules)
      (hDouble : IsIso (TauCeti.doubleDualMap L)),
      letI : IsIso (TauCeti.doubleDualMap L) := hDouble
      let inclusion : I.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
      let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O := by
        simpa only [Functor.comp_obj, Functor.id_obj] using
          ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
              ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
            whiskerRight s ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
            (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O)
      sigma = τ.hom ≫ inclusion →
      let canonical : O ⟶
          (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon I.toModules
          (mc.closed I.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct I.toModules).hom ≫ inclusion)
      let φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ≅ L :=
        ((@MonoidalClosed.internalHom X.Modules (inferInstance) mon).mapIso τ.op).app O ≪≫
          (asIso (TauCeti.doubleDualMap L)).symm
      canonical ≫ φ.hom = s := by
  intro mon mc O L s _ I hI τ hDouble inclusion sigma hσ canonical φ
  -- hσ in raw (unfolded) form
  have hσraw :
      (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
          mon.toMonoidalCategoryStruct
          ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
        whiskerRight s ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
        (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O =
        τ.hom ≫ inclusion := hσ
  have ecan : canonical = MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion) := rfl
  have eφ : φ.hom = (MonoidalClosed.pre τ.hom).app O ≫
      inv (TauCeti.doubleDualMap L) := rfl
  have hconj : MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion) ≫
      ((MonoidalClosed.pre τ.hom).app O ≫ inv (TauCeti.doubleDualMap L)) = s := by
    have ddunc : MonoidalClosed.uncurry (TauCeti.doubleDualMap L) =
        (β_ ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) L).hom ≫
          (ihom.ev L).app O :=
      TauCeti.uncurry_doubleDualMap L
    have h2 : MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion) ≫
        (MonoidalClosed.pre τ.hom).app O = s ≫ TauCeti.doubleDualMap L := by
      rw [MonoidalClosed.curry_pre_app, MonoidalCategory.rightUnitor_naturality_assoc, ← hσraw,
        MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_left, ddunc]
      rw [← Category.assoc, ← Category.assoc, ← braiding_tensorUnit_right, ← Category.assoc,
        BraidedCategory.braiding_naturality_right]
    rw [← Category.assoc, h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have key : canonical ≫ φ.hom = s := by
    rw [ecan, eφ, hconj]
  exact key

