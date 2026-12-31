module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization DerivedCategory

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-- Degree-zero homology comparisons for exact functors are compatible with an
isomorphism of a functor with a composite. -/
theorem exactHomologyComparison_comp
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
    (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (Ψ : H ≅ F ⋙ G)
    (κF : F.mapDerivedCategory ⋙ homologyFunctor B 0 ≅ homologyFunctor A 0 ⋙ F)
    (hκF : ∀ M : CochainComplex A ℤ, κF.hom.app (Q.obj M) =
      (homologyFunctor B 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctorFactors B 0).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        ((M.sc 0).mapHomologyIso F).hom ≫ F.map ((homologyFunctorFactors A 0).inv.app M))
    (κG : G.mapDerivedCategory ⋙ homologyFunctor C 0 ≅ homologyFunctor B 0 ⋙ G)
    (hκG : ∀ M : CochainComplex B ℤ, κG.hom.app (Q.obj M) =
      (homologyFunctor C 0).map (G.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctorFactors C 0).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        ((M.sc 0).mapHomologyIso G).hom ≫ G.map ((homologyFunctorFactors B 0).inv.app M))
    (κH : H.mapDerivedCategory ⋙ homologyFunctor C 0 ≅ homologyFunctor A 0 ⋙ H)
    (hκH : ∀ M : CochainComplex A ℤ, κH.hom.app (Q.obj M) =
      (homologyFunctor C 0).map (H.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctorFactors C 0).hom.app
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        ((M.sc 0).mapHomologyIso H).hom ≫ H.map ((homologyFunctorFactors A 0).inv.app M)) :
    ∃ ψ : H.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory,
      (∀ M : CochainComplex A ℤ, ψ.hom.app (Q.obj M) =
        H.mapDerivedCategoryFactors.hom.app M ≫
          Q.map ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).inv.app M) ≫
          G.mapDerivedCategoryFactors.inv.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app M)) ∧
      ∀ K : DerivedCategory A,
        κH.hom.app K ≫ Ψ.hom.app ((homologyFunctor A 0).obj K) =
          (homologyFunctor C 0).map (ψ.hom.app K) ≫
            κG.hom.app (F.mapDerivedCategory.obj K) ≫ G.map (κF.hom.app K) := by
  let e : Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm
  letI : Lifting Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) := ⟨e⟩
  let ψ : H.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
    liftNatIso Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ Q) _ _
      (Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).symm Q)
  have hψ : ∀ M : CochainComplex A ℤ, ψ.hom.app (Q.obj M) =
      H.mapDerivedCategoryFactors.hom.app M ≫
        Q.map ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).inv.app M) ≫
        G.mapDerivedCategoryFactors.inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app M) := fun M => by
    simp only [ψ, liftNatIso_hom, liftNatTrans_app, Lifting.iso,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv, NatIso.ofComponents_hom_app]
    change _ ≫ Q.map ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).inv.app M) ≫
      e.inv.app M = _
    simp [e]
  refine ⟨ψ, hψ, fun K => ?_⟩
  obtain ⟨M, ⟨k⟩⟩ : ∃ M : CochainComplex A ℤ, Nonempty (Q.obj M ≅ K) :=
    ⟨_, ⟨Q.objObjPreimageIso K⟩⟩
  have hG : κG.hom.app (F.mapDerivedCategory.obj (Q.obj M)) =
      (homologyFunctor C 0).map (G.mapDerivedCategory.map
          (F.mapDerivedCategoryFactors.hom.app M)) ≫
        κG.hom.app (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ≫
        G.map ((homologyFunctor B 0).map (F.mapDerivedCategoryFactors.inv.app M)) := by
    have h : (homologyFunctor C 0).map (G.mapDerivedCategory.map
          (F.mapDerivedCategoryFactors.hom.app M)) ≫
        κG.hom.app (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) =
        κG.hom.app (F.mapDerivedCategory.obj (Q.obj M)) ≫
          G.map ((homologyFunctor B 0).map (F.mapDerivedCategoryFactors.hom.app M)) :=
      κG.hom.naturality (F.mapDerivedCategoryFactors.hom.app M)
    have hc : (homologyFunctor B 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctor B 0).map (F.mapDerivedCategoryFactors.inv.app M) = 𝟙 _ := by
      rw [← Functor.map_comp]
      erw [F.mapDerivedCategoryFactors.hom_inv_id_app M]
      exact (homologyFunctor B 0).map_id _
    rw [reassoc_of% h, ← G.map_comp, hc]
    erw [G.map_id, Category.comp_id]
  have hQ : κH.hom.app (Q.obj M) ≫ Ψ.hom.app ((homologyFunctor A 0).obj (Q.obj M)) =
      (homologyFunctor C 0).map (ψ.hom.app (Q.obj M)) ≫
        κG.hom.app (F.mapDerivedCategory.obj (Q.obj M)) ≫ G.map (κF.hom.app (Q.obj M)) := by
    have hsc : ((M.sc 0).mapHomologyIso H).hom ≫ Ψ.hom.app ((M.sc 0).homology) =
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso Ψ.symm (ComplexShape.up ℤ)).inv.app M) 0 ≫
          ((M.sc 0).mapHomologyIso (F ⋙ G)).hom := by
      rw [NatTrans.app_homology Ψ.hom (M.sc 0), Iso.hom_inv_id_assoc]
      rfl
    have hmhi : ((M.sc 0).mapHomologyIso (F ⋙ G)).hom =
        ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).sc 0).mapHomologyIso G).hom ≫
          G.map ((M.sc 0).mapHomologyIso F).hom := by
      have h1 := ShortComplex.LeftHomologyData.mapHomologyIso_eq
        ((M.sc 0).homologyData.left.map F) G
      have h2 := ShortComplex.LeftHomologyData.mapHomologyIso_eq (M.sc 0).homologyData.left F
      have h3 := ShortComplex.LeftHomologyData.mapHomologyIso_eq (M.sc 0).homologyData.left
        (F ⋙ G)
      change _ = (((M.sc 0).map F).mapHomologyIso G).hom ≫ _
      rw [h1, h2, h3]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map,
        Category.assoc, Functor.map_comp]
      rw [← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
      have hdata : ((M.sc 0).homologyData.left.map (F ⋙ G)).homologyIso =
          (((M.sc 0).homologyData.left.map F).map G).homologyIso := by
        let l₁ := (M.sc 0).homologyData.left.map (F ⋙ G)
        let l₂ := ((M.sc 0).homologyData.left.map F).map G
        have hc : l₁.cyclesIso.inv = l₂.cyclesIso.inv := by
          refine (cancel_mono ((M.sc 0).map (F ⋙ G)).iCycles).1 ?_
          exact l₁.cyclesIso_inv_comp_iCycles.trans l₂.cyclesIso_inv_comp_iCycles.symm
        have hi : l₁.homologyIso.inv = l₂.homologyIso.inv := by
          refine (cancel_epi l₁.π).1 ?_
          refine l₁.π_comp_homologyIso_inv.trans ?_
          refine Eq.trans ?_ l₂.π_comp_homologyIso_inv.symm
          exact congrArg (fun k => k ≫ ((M.sc 0).map (F ⋙ G)).homologyπ) hc
        exact Iso.symm_eq_iff.1 (Iso.ext hi)
      rw [hdata]
    have e1 : F.mapDerivedCategoryFactors.inv.app M ≫ F.mapDerivedCategoryFactors.hom.app M =
        𝟙 _ := F.mapDerivedCategoryFactors.inv_hom_id_app M
    have e2 : G.mapDerivedCategoryFactors.inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) = 𝟙 _ :=
      G.mapDerivedCategoryFactors.inv_hom_id_app _
    rw [hκH, hψ, hG, hκG, hκF]
    simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
    rw [e1]
    erw [G.mapDerivedCategory.map_id, Category.id_comp, e2, Category.comp_id,
      (homologyFunctor B 0).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
    rw [Functor.map_comp, Category.assoc]
    congr 1
    erw [homologyFunctorFactors_hom_naturality_assoc]
    congr 1
    erw [Ψ.hom.naturality, reassoc_of% hsc, hmhi]
    simp only [Category.assoc, Functor.comp_map, Functor.map_comp]
  have h1 : κH.hom.app K = (homologyFunctor C 0).map (H.mapDerivedCategory.map k.inv) ≫
      κH.hom.app (Q.obj M) ≫ H.map ((homologyFunctor A 0).map k.hom) := by
    have h := κH.hom.naturality k.hom
    simp only [Functor.comp_map] at h
    rw [← h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  have h2 : Ψ.hom.app ((homologyFunctor A 0).obj K) =
      H.map ((homologyFunctor A 0).map k.inv) ≫
        Ψ.hom.app ((homologyFunctor A 0).obj (Q.obj M)) ≫
        G.map (F.map ((homologyFunctor A 0).map k.hom)) := by
    have h := Ψ.hom.naturality ((homologyFunctor A 0).map k.hom)
    simp only [Functor.comp_map] at h
    rw [← h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  have h3 : ψ.hom.app K = H.mapDerivedCategory.map k.inv ≫ ψ.hom.app (Q.obj M) ≫
      G.mapDerivedCategory.map (F.mapDerivedCategory.map k.hom) := by
    have h := ψ.hom.naturality k.hom
    simp only [Functor.comp_map] at h
    rw [← h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  have h4 : κG.hom.app (F.mapDerivedCategory.obj K) =
      (homologyFunctor C 0).map (G.mapDerivedCategory.map (F.mapDerivedCategory.map k.inv)) ≫
        κG.hom.app (F.mapDerivedCategory.obj (Q.obj M)) ≫
        G.map ((homologyFunctor B 0).map (F.mapDerivedCategory.map k.hom)) := by
    have h := κG.hom.naturality (F.mapDerivedCategory.map k.hom)
    simp only [Functor.comp_map] at h
    rw [← h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  have h5 : κF.hom.app K = (homologyFunctor B 0).map (F.mapDerivedCategory.map k.inv) ≫
      κF.hom.app (Q.obj M) ≫ F.map ((homologyFunctor A 0).map k.hom) := by
    have h := κF.hom.naturality k.hom
    simp only [Functor.comp_map] at h
    rw [← h]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  have hcancel : (homologyFunctor B 0).map (F.mapDerivedCategory.map k.hom) ≫
      (homologyFunctor B 0).map (F.mapDerivedCategory.map k.inv) = 𝟙 _ := by
    simp [← Functor.map_comp]
  have hcancel' : (homologyFunctor C 0).map (G.mapDerivedCategory.map
        (F.mapDerivedCategory.map k.hom)) ≫
      (homologyFunctor C 0).map (G.mapDerivedCategory.map
        (F.mapDerivedCategory.map k.inv)) = 𝟙 _ := by
    simp [← Functor.map_comp]
  rw [h1, h2, h3, h4, h5]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcancel']
  congr 1
  have hFc : G.map ((homologyFunctor B 0).map (F.mapDerivedCategory.map k.hom)) ≫
      G.map ((homologyFunctor B 0).map (F.mapDerivedCategory.map k.inv)) = 𝟙 _ := by
    rw [← G.map_comp, hcancel, G.map_id]
  rw [reassoc_of% hFc]
  have hHc : H.map ((homologyFunctor A 0).map k.hom) ≫ H.map ((homologyFunctor A 0).map k.inv) =
      𝟙 _ := by
    simp [← Functor.map_comp]
  rw [reassoc_of% hHc, reassoc_of% hQ]

end HodgeAtoms.Stack
