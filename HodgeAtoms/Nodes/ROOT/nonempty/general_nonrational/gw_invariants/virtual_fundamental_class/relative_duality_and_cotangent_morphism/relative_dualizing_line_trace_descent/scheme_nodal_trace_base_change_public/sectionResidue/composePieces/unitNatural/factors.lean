module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso

public section

open CategoryTheory

namespace HodgeAtoms

universe v w u

/-- For exact additive functors `F : C₁ ⥤ C₂` and `G : C₂ ⥤ C₃` between abelian categories with
derived categories, the lifting comparison for the composite from the factor isomorphisms of `F`
and `G` and the associators. -/
noncomputable def compDerivedFactorsIso
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    (G : C₂ ⥤ C₃) [G.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G] :
    DerivedCategory.Q (C := C₁) ⋙ (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ≅
      (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C₃) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q (C := C₂)) G.mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ)) G.mapDerivedCategoryFactors

/-- The lifting comparison of a composite exact functor, at a single-term complex, is the
composite of the two single-term comparisons followed by the inverse of the single-term
comparison of the composite. -/
theorem compDerivedFactorsIso_hom_app_single
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    (G : C₂ ⥤ C₃) [G.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G] (m : ℤ) (X : C₁) :
    (compDerivedFactorsIso F G).hom.app
        ((CochainComplex.singleFunctor C₁ m).obj X) =
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor m).hom.app X) ≫
        (G.mapDerivedCategorySingleFunctor m).hom.app (F.obj X) ≫
          inv ((DerivedCategory.Q (C := C₃)).map
            ((HomologicalComplex.singleMapHomologicalComplex (F ⋙ G)
              (ComplexShape.up ℤ) m).hom.app X)) := by
  let K : CochainComplex C₁ ℤ := (CochainComplex.singleFunctor C₁ m).obj X
  let sF := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) m
  let sG := HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) m
  let sFG := HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (ComplexShape.up ℤ) m
  have he : (compDerivedFactorsIso F G).hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
    simp [compDerivedFactorsIso, K, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  have hF : (F.mapDerivedCategorySingleFunctor m).hom.app X =
      F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₁ m).obj X) ≫
        (DerivedCategory.Q (C := C₂)).map
          ((HomologicalComplex.singleMapHomologicalComplex F
            (ComplexShape.up ℤ) m).hom.app X) := by
    simp only [Functor.comp_obj, Functor.mapDerivedCategorySingleFunctor,
      DerivedCategory.singleFunctorIsoCompQ, Functor.isoWhiskerRight_refl,
      Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, DerivedCategory.Q_obj_single_obj, Functor.whiskerRight_app,
      NatTrans.id_app, Category.comp_id, Category.id_comp]
    exact Category.id_comp _
  have hG : (G.mapDerivedCategorySingleFunctor m).hom.app (F.obj X) =
      G.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor C₂ m).obj (F.obj X)) ≫
        (DerivedCategory.Q (C := C₃)).map
          ((HomologicalComplex.singleMapHomologicalComplex G
            (ComplexShape.up ℤ) m).hom.app (F.obj X)) := by
    simp only [Functor.comp_obj, Functor.mapDerivedCategorySingleFunctor,
      DerivedCategory.singleFunctorIsoCompQ, Functor.isoWhiskerRight_refl,
      Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, DerivedCategory.Q_obj_single_obj, Functor.whiskerRight_app,
      NatTrans.id_app, Category.comp_id, Category.id_comp]
    exact Category.id_comp _
  have hnat := G.mapDerivedCategoryFactors.hom.naturality (sF.hom.app X)
  have hnat' : G.mapDerivedCategory.map ((DerivedCategory.Q (C := C₂)).map (sF.hom.app X)) ≫
        G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₂ m).obj (F.obj X)) =
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.Q (C := C₃)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (sF.hom.app X)) := by
    simpa [K, Functor.comp_obj, Functor.comp_map] using hnat
  simp only [sF, sG, sFG] at hnat'
  have hcomp := Stacks.HomologicalComplex.singleMapHomologicalComplex_comp
    (c := ComplexShape.up ℤ) F G m X
  have hcancelM :
      (DerivedCategory.Q (C := C₃)).map
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) m).hom.app X)) ≫
        (DerivedCategory.Q (C := C₃)).map
          ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) m).hom.app (F.obj X)) ≫
        inv ((DerivedCategory.Q (C := C₃)).map
          ((HomologicalComplex.singleMapHomologicalComplex (F ⋙ G)
            (ComplexShape.up ℤ) m).hom.app X)) = 𝟙 _ := by
    rw [← Category.assoc, ← (DerivedCategory.Q (C := C₃)).map_comp, hcomp]
    simp only [IsIso.hom_inv_id]
  rw [he, hF, hG]
  simp only [Functor.map_comp, Category.assoc]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [hnat']
  simp only [Category.assoc]
  rw [hcancelM]
  exact (Category.comp_id _).symm

end HodgeAtoms
