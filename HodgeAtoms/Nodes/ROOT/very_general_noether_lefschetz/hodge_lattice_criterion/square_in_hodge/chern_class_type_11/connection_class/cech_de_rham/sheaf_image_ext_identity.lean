module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- HomComplex class of an Ext class whose derived morphism is precomposition, cocycle of `z`,
and inverse augmentation equals the class of the cocycle precomposed with `ι` and postcomposed
with `t'`. -/
theorem extIdentity {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [HasExt C] {X Y : C} (R : InjectiveResolution Y)
    {S : CochainComplex C ℤ}
    (ε : (CochainComplex.singleFunctor C 0).obj Y ⟶ S)
    [IsIso (DerivedCategory.Q.map ε)]
    (t' : S ⟶ R.cochainComplex) (hεt : ε ≫ t' = R.ι')
    (ι : X ⟶ Y)
    (z : CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj Y) S 2) :
    let Siso := DerivedCategory.singleFunctorIsoCompQ C 0
    let pre := (DerivedCategory.singleFunctor C 0).map ι ≫ (Siso.app Y).hom
    ∀ (σ : Abelian.Ext X Y 2),
      σ.hom = pre ≫
        ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
          DerivedCategory.Q ≫
        (inv (DerivedCategory.Q.map ε) ≫ (Siso.app Y).inv)⟦(2 : ℤ)⟧' →
      R.extEquivCohomologyClass σ =
        CochainComplex.HomComplex.CohomologyClass.mk
          (CochainComplex.HomComplex.Cocycle.equivHomShift
            ((CochainComplex.singleFunctor C 0).map ι ≫
              CochainComplex.HomComplex.Cocycle.equivHomShift.symm z ≫
              (shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).map t')) := by
  intro Siso pre σ hσ
  apply R.extEquivCohomologyClass.symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Abelian.Ext.homAddEquiv.injective
  simp only [Abelian.Ext.homAddEquiv_apply]
  rw [hσ, CategoryTheory.InjectiveResolution.extEquivCohomologyClass_symm_mk_hom]
  simp only [AddEquiv.symm_apply_apply]
  have hcomp : ((CochainComplex.singleFunctor C 0).map ι ≫
        CochainComplex.HomComplex.Cocycle.equivHomShift.symm z ≫
        (shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).map t') =
      (ShiftedHom.mk₀ 0 rfl ((CochainComplex.singleFunctor C 0).map ι)).comp
        (ShiftedHom.comp (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
          (ShiftedHom.mk₀ 0 rfl t') (zero_add (2 : ℤ))) (add_zero (2 : ℤ)) := by
    simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  rw [hcomp, ShiftedHom.map_comp, ShiftedHom.map_comp]
  have hQ : DerivedCategory.Q.map ε ≫ DerivedCategory.Q.map t' =
      DerivedCategory.Q.map R.ι' := by
    rw [← Functor.map_comp, hεt]
  haveI : IsIso (DerivedCategory.Q.map t') := by
    have h3 : DerivedCategory.Q.map t' =
        inv (DerivedCategory.Q.map ε) ≫ DerivedCategory.Q.map R.ι' := by
      rw [← hQ, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [h3]
    infer_instance
  simp only [← hQ, IsIso.inv_comp]
  simp only [ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀,
    ShiftedHom.mk₀_comp]
  cat_disch

end HodgeAtoms
