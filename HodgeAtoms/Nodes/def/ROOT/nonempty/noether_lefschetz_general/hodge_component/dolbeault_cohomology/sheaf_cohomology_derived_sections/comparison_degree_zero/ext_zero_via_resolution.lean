module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Minimal
public section

open CategoryTheory CategoryTheory.Abelian

universe v u

namespace HodgeAtoms

/-- The degree-zero Ext class of a morphism is represented in an injective resolution by
composing it with the resolution augmentation. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_degree_zero.ext_zero_via_resolution"]
theorem extZero_via_resolution
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    {A Y : C} (R : InjectiveResolution Y) (f : A ⟶ Y) :
    R.extMk (f ≫ R.ι₀) 1 (by norm_num) (by simp) = Ext.mk₀ f := by
  rw [← InjectiveResolution.mk₀_comp_extMk (hf := R.ι₀_comp_d)]
  have h1 : R.extMk R.ι₀ 1 (by norm_num) (by simp) = Ext.mk₀ (𝟙 Y) := by
    let := HasDerivedCategory.standard C
    ext
    simp only [InjectiveResolution.extMk_hom, Ext.mk₀_hom]
    have hc : CochainComplex.HomComplex.Cocycle.equivHomShift.symm
        (CochainComplex.HomComplex.Cocycle.fromSingleMk
          (R.ι₀ ≫ (R.cochainComplexXIso (0 : ℕ) 0 rfl).inv) (zero_add _) (1 : ℕ)
          (by simp) (by
            rw [R.cochainComplex_d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) 0 1 rfl rfl]
            simp [reassoc_of% R.ι₀_comp_d])) = ShiftedHom.mk₀ (0 : ℤ) rfl R.ι' := by
      apply CochainComplex.HomComplex.Cocycle.equivHomShift.injective
      rw [AddEquiv.apply_symm_apply]
      ext p q hpq
      simp only [CochainComplex.HomComplex.Cocycle.equivHomShift_apply]
      obtain rfl : p = q := by lia
      by_cases hp : p = 0
      · subst hp
        simp [CochainComplex.HomComplex.Cochain.fromSingleMk_v,
          CochainComplex.HomComplex.Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero 0),
          ShiftedHom.mk₀, InjectiveResolution.ι'_f_zero, InjectiveResolution.ι_f_zero]
        rw [shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_inv_app_f]
        simp
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _
    rw [hc]
    erw [ShiftedHom.map_mk₀]
    rw [ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
    congr 1
    simp
  rw [h1, Ext.mk₀_comp_mk₀, Category.comp_id]

end HodgeAtoms
