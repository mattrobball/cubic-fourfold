module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.SheafSingular

/-- The algebraic core of transporting a specified-degree cocycle class across
a commuting augmentation square whose augmentations become isomorphisms in the
derived categories. -/
@[blueprint "ext_pullback_derived_cocycle_transport_core"]
theorem ext_pullback_derived_cocycle_transport_core
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : D ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {A : CochainComplex C ℤ} {B : CochainComplex D ℤ}
    {S : CochainComplex C ℤ} {T : CochainComplex D ℤ}
    (u : A ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B)
    (v : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B ⟶ A)
    (huv : u ≫ v = 𝟙 A)
    (hvu : v ≫ u = 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B))
    (εA : A ⟶ S) (εB : B ⟶ T)
    (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj T ⟶ S)
    (k : ℕ)
    (zB : CochainComplex.HomComplex.Cocycle B T (k : ℤ))
    (zA : CochainComplex.HomComplex.Cocycle A S (k : ℤ))
    [IsIso (DerivedCategory.Q.map εA)] [IsIso (DerivedCategory.Q.map εB)]
    (hAug : u ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB ≫ p = εA)
    (hInter : CochainComplex.HomComplex.Cocycle.equivHomShift.symm zA =
      u ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app T ≫
          p⟦(k : ℤ)⟧') :
    ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zA)
        DerivedCategory.Q ≫
      (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
    DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
      ShiftedHom.map
        (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            DerivedCategory.Q ≫
          (inv (DerivedCategory.Q.map εB))⟦(k : ℤ)⟧')
        F.mapDerivedCategory ≫
      F.mapDerivedCategoryFactors.hom.app B⟦(k : ℤ)⟧' ≫
      (DerivedCategory.Q.map v)⟦(k : ℤ)⟧' := by
  haveI hQuIso : IsIso (DerivedCategory.Q.map u) :=
    ⟨⟨DerivedCategory.Q.map v, by simp [← Functor.map_comp, huv],
      by simp [← Functor.map_comp, hvu]⟩⟩
  have hQu_inv : inv (DerivedCategory.Q.map u) = DerivedCategory.Q.map v :=
    IsIso.inv_eq_of_hom_inv_id (by simp [← Functor.map_comp, huv])
  have hQAug : DerivedCategory.Q.map εA =
      DerivedCategory.Q.map u ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB) ≫
        DerivedCategory.Q.map p := by
    rw [← hAug]
    simp only [Functor.map_comp]
  have hnatεB := F.mapDerivedCategoryFactors_hom_naturality εB
  have hQFmεB : DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB) =
      F.mapDerivedCategoryFactors.inv.app B ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map εB) ≫
        F.mapDerivedCategoryFactors.hom.app T := by
    rw [hnatεB]
    simp
  haveI : IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB)) := by
    rw [hQFmεB]
    infer_instance
  haveI : IsIso (DerivedCategory.Q.map u ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB) ≫
      DerivedCategory.Q.map p) := by
    rw [← hQAug]
    infer_instance
  haveI : IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB) ≫
      DerivedCategory.Q.map p) :=
    IsIso.of_isIso_comp_left (DerivedCategory.Q.map u) _
  haveI : IsIso (DerivedCategory.Q.map p) :=
    IsIso.of_isIso_comp_left
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB)) _
  have hωAmap : ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zA)
        DerivedCategory.Q =
      DerivedCategory.Q.map u ≫
        ShiftedHom.map (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
          (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q ≫
        (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' := by
    simp only [hInter, ShiftedHom.map, Functor.map_comp,
      Functor.commShiftIso_hom_naturality, Category.assoc]
  have hconj : F.mapDerivedCategoryFactors.hom.app B ≫
        ShiftedHom.map (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
          (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q =
      ShiftedHom.map (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
          DerivedCategory.Q) F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app T)⟦(k : ℤ)⟧' := by
    have hnat := ShiftedHom.map_naturality
      (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
      F.mapDerivedCategoryFactors.hom
    simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at hnat
    exact hnat.symm
  have hθBmap : ShiftedHom.map
        (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            DerivedCategory.Q ≫
          (inv (DerivedCategory.Q.map εB))⟦(k : ℤ)⟧') F.mapDerivedCategory =
      ShiftedHom.map (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
          DerivedCategory.Q) F.mapDerivedCategory ≫
        (inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)))⟦(k : ℤ)⟧' := by
    simp only [ShiftedHom.map, Functor.map_comp,
      Functor.commShiftIso_hom_naturality, Category.assoc]
    rw [Functor.map_inv]
  have hInvA : inv (DerivedCategory.Q.map εA) =
      inv (DerivedCategory.Q.map p) ≫
        inv (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB)) ≫
        DerivedCategory.Q.map v := by
    simp only [hQAug, IsIso.inv_comp, Category.assoc, hQu_inv]
  have hInvFm : inv (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map εB)) =
      F.mapDerivedCategoryFactors.inv.app T ≫
        inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)) ≫
        F.mapDerivedCategoryFactors.hom.app B := by
    simp only [hQFmεB, IsIso.inv_comp, Category.assoc, NatIso.inv_hom_app, NatIso.inv_inv_app]
  have hKey : F.mapDerivedCategoryFactors.hom.app T ≫ DerivedCategory.Q.map p ≫
        inv (DerivedCategory.Q.map εA) =
      inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)) ≫
        F.mapDerivedCategoryFactors.hom.app B ≫ DerivedCategory.Q.map v := by
    rw [hInvA, hInvFm]
    simp
  have hKeyShift : (F.mapDerivedCategoryFactors.hom.app T)⟦(k : ℤ)⟧' ≫
        (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫
        (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
      (inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)))⟦(k : ℤ)⟧' ≫
        (F.mapDerivedCategoryFactors.hom.app B)⟦(k : ℤ)⟧' ≫
        (DerivedCategory.Q.map v)⟦(k : ℤ)⟧' := by
    have h := congrArg (shiftFunctor (DerivedCategory C) (k : ℤ)).map hKey
    simp only [Functor.map_comp] at h
    exact h
  have heq : F.mapDerivedCategoryFactors.hom.app B⟦(k : ℤ)⟧' =
      (F.mapDerivedCategoryFactors.hom.app B)⟦(k : ℤ)⟧' := rfl
  have step1 : ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zA)
          DerivedCategory.Q ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
        DerivedCategory.Q.map u ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q ≫
          (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' := by
    rw [hωAmap]
    simp only [Category.assoc]
  have h1 : DerivedCategory.Q.map u ≫
        ShiftedHom.map (ShiftedHom.map
          (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
          (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q =
      DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
        ShiftedHom.map (ShiftedHom.map
          (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) DerivedCategory.Q)
          F.mapDerivedCategory ≫ (F.mapDerivedCategoryFactors.hom.app T)⟦(k : ℤ)⟧' := by
    rw [← hconj]
    simp
  have step2 : DerivedCategory.Q.map u ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q ≫
          (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
        DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) DerivedCategory.Q)
            F.mapDerivedCategory ≫ (F.mapDerivedCategoryFactors.hom.app T)⟦(k : ℤ)⟧' ≫
          (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' := by
    have e1 : DerivedCategory.Q.map u ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q ≫
          (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
        (DerivedCategory.Q.map u ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
            (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q) ≫
          ((DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧') := by
      rw [Category.assoc]
    rw [e1, h1]
    simp only [Category.assoc]
  have step3 : DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) DerivedCategory.Q)
            F.mapDerivedCategory ≫ (F.mapDerivedCategoryFactors.hom.app T)⟦(k : ℤ)⟧' ≫
          (DerivedCategory.Q.map p)⟦(k : ℤ)⟧' ≫ (inv (DerivedCategory.Q.map εA))⟦(k : ℤ)⟧' =
        DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) DerivedCategory.Q)
            F.mapDerivedCategory ≫
          (inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)))⟦(k : ℤ)⟧' ≫
          (F.mapDerivedCategoryFactors.hom.app B)⟦(k : ℤ)⟧' ≫
          (DerivedCategory.Q.map v)⟦(k : ℤ)⟧' := by
    rw [hKeyShift]
  have step4 : DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
          ShiftedHom.map (ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB) DerivedCategory.Q)
            F.mapDerivedCategory ≫
          (inv (F.mapDerivedCategory.map (DerivedCategory.Q.map εB)))⟦(k : ℤ)⟧' ≫
          (F.mapDerivedCategoryFactors.hom.app B)⟦(k : ℤ)⟧' ≫
          (DerivedCategory.Q.map v)⟦(k : ℤ)⟧' =
        DerivedCategory.Q.map u ≫ F.mapDerivedCategoryFactors.inv.app B ≫
          ShiftedHom.map
            (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zB)
                DerivedCategory.Q ≫ (inv (DerivedCategory.Q.map εB))⟦(k : ℤ)⟧')
            F.mapDerivedCategory ≫ F.mapDerivedCategoryFactors.hom.app B⟦(k : ℤ)⟧' ≫
          (DerivedCategory.Q.map v)⟦(k : ℤ)⟧' := by
    rw [hθBmap, heq]
    simp only [Category.assoc]
  exact step1.trans (step2.trans (step3.trans step4))

end HodgeAtoms.SheafSingular
