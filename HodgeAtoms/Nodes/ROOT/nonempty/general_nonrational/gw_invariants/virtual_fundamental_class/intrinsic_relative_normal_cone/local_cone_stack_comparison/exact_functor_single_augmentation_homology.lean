module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

universe u

/-- For an exact functor `F : 𝒜 ⥤ ℬ` identified with `LF : D(𝒜) ⥤ D(ℬ)` via `lift`,
a cochain map `n : F(K₁) ⟶ K₂` compatible with degree-zero augmentations `aug₁, aug₂`
through `l : F(Ω₁) ⟶ Ω₂` induces the corresponding commutative square on degree-zero
cohomology under the canonical homology isomorphism `θRaw`. -/
@[blueprint "exact_functor_single_augmentation_homology"]
theorem exactFunctorSingleAugmentation_homology
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (LF : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
    (lift : F.mapDerivedCategory ⟶ LF) [IsIso lift]
    (K₁ : CochainComplex 𝒜 ℤ) (K₂ : CochainComplex ℬ ℤ)
    (Ω₁ : 𝒜) (Ω₂ : ℬ)
    (aug₁ : K₁ ⟶ (CochainComplex.singleFunctor 𝒜 0).obj Ω₁)
    (aug₂ : K₂ ⟶ (CochainComplex.singleFunctor ℬ 0).obj Ω₂)
    (n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ K₂)
    (l : F.obj Ω₁ ⟶ Ω₂)
    (hcochain : n ≫ aug₂ =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁ ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app Ω₁ ≫
        (CochainComplex.singleFunctor ℬ 0).map l)
    (μ : LF.obj (DerivedCategory.Q.obj K₁) ⟶ DerivedCategory.Q.obj K₂)
    (hμ : lift.app (DerivedCategory.Q.obj K₁) ≫ μ =
      F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map n)
    (θRaw : (DerivedCategory.homologyFunctor ℬ 0).obj (LF.obj (DerivedCategory.Q.obj K₁)) ≅
      F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj (DerivedCategory.Q.obj K₁)))
    (hθRaw_eq :
      θRaw.hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj K₁))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app K₁) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁) ≫
          ((K₁.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app K₁)) :
    θRaw.inv ≫ (DerivedCategory.homologyFunctor ℬ 0).map μ ≫
        (DerivedCategory.homologyFunctor ℬ 0).map (DerivedCategory.Q.map aug₂) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso ℬ 0).hom.app Ω₂ =
      F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (DerivedCategory.Q.map aug₁) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒜 0).hom.app Ω₁) ≫ l := by
  have hSingleSelf :
      ∀ {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] [Abelian 𝒞] [HasDerivedCategory.{u + 1} 𝒞]
        (X : 𝒞),
      (DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒞 0).hom.app X =
        (DerivedCategory.homologyFunctorFactors 𝒞 0).hom.app
          ((CochainComplex.singleFunctor 𝒞 0).obj X) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).hom := by
    intro 𝒞 _ _ _ X
    simp [DerivedCategory.singleFunctorCompHomologyFunctorIso,
      DerivedCategory.singleFunctorsPostcompQIso,
      HomologicalComplex.homologyFunctorSingleIso]
  have hSingleMap :
      HomologicalComplex.homologyMap ((F.mapCochainComplexSingleFunctor 0).hom.app Ω₁) 0 ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj Ω₁)).hom =
        ((((CochainComplex.singleFunctor 𝒜 0).obj Ω₁).sc 0).mapHomologyIso F).hom ≫
          F.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Ω₁).hom := by
    have hπ : ∀ {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] [Abelian 𝒞] (X : 𝒞),
        ((HomologicalComplex.single 𝒞 (ComplexShape.up ℤ) 0).obj X).homologyπ 0 ≫
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).hom =
          ((HomologicalComplex.single 𝒞 (ComplexShape.up ℤ) 0).obj X).iCycles 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom := fun X => by
      rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
        HomologicalComplex.singleObjCyclesSelfIso_hom]
    refine (cancel_epi (((CochainComplex.singleFunctor 𝒜 0 ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Ω₁).homologyπ 0)).1 ?_
    have h2 : ((F.mapCochainComplexSingleFunctor 0).hom.app Ω₁).f 0 =
        F.map (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₁).hom ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj Ω₁)).inv :=
      singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) 0 Ω₁
    have hL : ((CochainComplex.singleFunctor 𝒜 0 ⋙
        F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Ω₁).homologyπ 0 ≫
        homologyMap ((F.mapCochainComplexSingleFunctor 0).hom.app Ω₁) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj Ω₁)).hom =
        ((CochainComplex.singleFunctor 𝒜 0 ⋙
          F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Ω₁).iCycles 0 ≫
          F.map (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₁).hom := by
      rw [homologyπ_naturality_assoc]
      refine (congrArg (_ ≫ ·) (hπ (F.obj Ω₁))).trans ?_
      refine (cyclesMap_i_assoc ((F.mapCochainComplexSingleFunctor 0).hom.app Ω₁) 0 _).trans ?_
      rw [h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hR : ((((single 𝒜 (ComplexShape.up ℤ) 0).obj Ω₁).sc 0).map F).homologyπ ≫
        (((((single 𝒜 (ComplexShape.up ℤ) 0).obj Ω₁).sc 0).mapHomologyIso F).hom ≫
          F.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Ω₁).hom) =
        ((((single 𝒜 (ComplexShape.up ℤ) 0).obj Ω₁).sc 0).map F).iCycles ≫
          F.map (singleObjXSelf (ComplexShape.up ℤ) 0 Ω₁).hom := by
      rw [CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom_assoc]
      rw [← F.map_comp]
      erw [hπ Ω₁]
      rw [F.map_comp, ← Category.assoc]
      congr 1
      exact ShortComplex.mapCyclesIso_hom_iCycles _ F
    exact hL.trans hR.symm
  have hμ' : μ = inv (lift.app (DerivedCategory.Q.obj K₁)) ≫
      F.mapDerivedCategoryFactors.hom.app K₁ ≫ DerivedCategory.Q.map n := by
    rw [IsIso.eq_inv_comp]
    exact hμ
  rw [Iso.inv_comp_eq, hθRaw_eq, hμ', hSingleSelf Ω₂, hSingleSelf Ω₁]
  simp only [Functor.map_comp, Category.assoc]
  congr 1; congr 1
  -- LHS: H₀(Q.map n) ≫ H₀(Q.map aug₂) ≫ homologyFunctorFactors ℬ 0 (single Ω₂) ≫ singleObjHomologySelfIso Ω₂
  -- RHS: homologyFunctorFactors ℬ 0 (F K₁) ≫ (K₁.sc 0).mapHomologyIso F ≫
  --      F(homologyFunctorFactors 𝒜 0.inv K₁) ≫ F(H₀(Q.map aug₁)) ≫
  --      F(homologyFunctorFactors 𝒜 0 (single Ω₁)) ≫ F(singleObjHomologySelfIso Ω₁) ≫ l
  have hL1 :
      (DerivedCategory.homologyFunctor ℬ 0).map (DerivedCategory.Q.map n) ≫
        (DerivedCategory.homologyFunctor ℬ 0).map (DerivedCategory.Q.map aug₂) ≫
        (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
          ((CochainComplex.singleFunctor ℬ 0).obj Ω₂) =
      (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁) ≫
        HomologicalComplex.homologyMap (n ≫ aug₂) 0 := by
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact DerivedCategory.homologyFunctorFactors_hom_naturality (n ≫ aug₂) 0
  have hR1 :
      F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app K₁) ≫
        F.map ((DerivedCategory.homologyFunctor 𝒜 0).map (DerivedCategory.Q.map aug₁)) ≫
        F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).hom.app
          ((CochainComplex.singleFunctor 𝒜 0).obj Ω₁)) =
      F.map (HomologicalComplex.homologyMap aug₁ 0) := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality aug₁ 0, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% hL1]
  congr 1
  rw [reassoc_of% hR1]
  rw [hcochain, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    Category.assoc, Category.assoc]
  have hnat_l :
      HomologicalComplex.homologyMap ((CochainComplex.singleFunctor ℬ 0).map l) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Ω₂).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj Ω₁)).hom ≫ l :=
    (HomologicalComplex.homologyFunctorSingleIso ℬ (ComplexShape.up ℤ) 0).hom.naturality l
  rw [hnat_l, ← Category.assoc (HomologicalComplex.homologyMap
    ((F.mapCochainComplexSingleFunctor 0).hom.app Ω₁) 0), hSingleMap, Category.assoc]
  have hnat_aug₁ :
      HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map aug₁) 0 ≫
        ((((CochainComplex.singleFunctor 𝒜 0).obj Ω₁).sc 0).mapHomologyIso F).hom =
      ((K₁.sc 0).mapHomologyIso F).hom ≫ F.map (HomologicalComplex.homologyMap aug₁ 0) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor 𝒜 (ComplexShape.up ℤ) 0).map aug₁) F
  rw [← Category.assoc, hnat_aug₁, Category.assoc]

end HodgeAtoms.Stack
