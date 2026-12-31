module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option autoImplicit false

/-- Homology in degree zero of the projection from a complex biproduct with a module
concentrated in degree `-1` is an isomorphism, since the second summand has no homology
in degree zero. -/
theorem isIso_homologyFunctor_map_Q_map_biprod_fst_of_single
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (A : CochainComplex C ℤ) (P : C) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map (DerivedCategory.Q.map
      (biprod.fst : A ⊞ (CochainComplex.singleFunctor C (-1)).obj P ⟶ A))) := by
    have hzX : IsZero (((CochainComplex.singleFunctor C
        (-1)).obj P).X 0) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)
    have hzS0 : IsZero (((CochainComplex.singleFunctor C
        (-1)).obj P).homology 0) := by
      apply ShortComplex.isZero_homology_of_isZero_X₂
        (S := ((CochainComplex.singleFunctor C (-1)).obj P).sc 0)
      exact hzX
    have hfstIsoHom : IsIso (biprod.fst : A.homology 0 ⊞
        (((CochainComplex.singleFunctor C (-1)).obj P).homology 0) ⟶
          A.homology 0) :=
      ⟨⟨biprod.inl, by
        apply biprod.hom_ext
        · simp
        · simp [biprod.inl_snd, hzS0.eq_of_tgt biprod.snd (0 : _ ⟶ _)], biprod.inl_fst⟩⟩
    have hHCiso : IsIso ((HomologicalComplex.homologyFunctor C
        (ComplexShape.up ℤ) 0).map (biprod.fst : A ⊞
          (CochainComplex.singleFunctor C (-1)).obj P ⟶
            A)) := by
      have hA : (HomologicalComplex.homologyBiprodIso A
            ((CochainComplex.singleFunctor C (-1)).obj P) 0).hom =
          biprod.lift (HomologicalComplex.homologyMap biprod.fst 0)
            (HomologicalComplex.homologyMap biprod.snd 0) := by
        rw [← HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
          show biprod.lift (biprod.fst : A ⊞
              (CochainComplex.singleFunctor C (-1)).obj P ⟶
                A) biprod.snd = 𝟙 _ by
            apply biprod.hom_ext <;> simp,
          HomologicalComplex.homologyMap_id, Category.id_comp]
      have heqHC : HomologicalComplex.homologyMap biprod.fst 0 =
          (HomologicalComplex.homologyBiprodIso A
            ((CochainComplex.singleFunctor C (-1)).obj P) 0).hom ≫
            biprod.fst := by
        rw [hA, biprod.lift_fst]
      rw [HomologicalComplex.homologyFunctor_map, heqHC]
      exact IsIso.comp_isIso'
        (HomologicalComplex.homologyBiprodIso A
          ((CochainComplex.singleFunctor C (-1)).obj P) 0).isIso_hom
        hfstIsoHom
    have hnat : (DerivedCategory.homologyFunctorFactors C
          0).hom.app (A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P) ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).map (biprod.fst : A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P ⟶
              A) =
      (DerivedCategory.homologyFunctor C 0).map
          (DerivedCategory.Q.map (biprod.fst : A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P ⟶
              A)) ≫
        (DerivedCategory.homologyFunctorFactors C 0).hom.app
          A :=
      by
        have h := ((DerivedCategory.homologyFunctorFactors
          C 0).hom.naturality
          (biprod.fst : A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P ⟶
              A)).symm
        simpa only [Functor.comp_map] using h
    have heq2 : (DerivedCategory.homologyFunctor C 0).map
          (DerivedCategory.Q.map (biprod.fst : A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P ⟶
              A)) =
      (DerivedCategory.homologyFunctorFactors C 0).hom.app
          (A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P) ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).map (biprod.fst : A ⊞
            (CochainComplex.singleFunctor C (-1)).obj P ⟶
              A) ≫
        (DerivedCategory.homologyFunctorFactors C 0).inv.app
          A := by
      apply (cancel_mono ((DerivedCategory.homologyFunctorFactors
        C 0).hom.app A)).mp
      simp [hnat]
    rw [heq2]
    exact IsIso.comp_isIso'
      ((DerivedCategory.homologyFunctorFactors C 0).app
        (A ⊞
          (CochainComplex.singleFunctor C (-1)).obj P)).isIso_hom
      (IsIso.comp_isIso' hHCiso
        ((DerivedCategory.homologyFunctorFactors C 0).app
          A).isIso_inv)

end HodgeAtoms
