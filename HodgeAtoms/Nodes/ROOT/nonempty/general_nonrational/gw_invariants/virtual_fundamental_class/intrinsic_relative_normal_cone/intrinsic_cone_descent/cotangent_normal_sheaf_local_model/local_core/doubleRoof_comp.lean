module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transportedDoubleRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.doubleLower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.mappedLower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedTransposeFactors
public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal
universe t t'

/-- Transporting a two-term roof in two steps agrees with transporting it in
one step through the composite functor, under the canonical comparisons. -/
theorem doubleRoof_comp
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t} B] [HasDerivedCategory.{t'} E]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (R : B ⥤ E) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (L : A ⥤ E) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (h : L = F ⋙ R) {a d x : Arrow A} {b c : Arrow B}
    (l : x ⟶ a) (r : x ⟶ d) (s : b ⟶ F.mapArrow.obj a) (e : c ≅ F.mapArrow.obj d) :
    let Y := cochainDoubleFunctor A 0 ⋙ DerivedCategory.Q
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    ∀ (φ : Y.obj a ⟶ Y.obj d) (ψ : G.obj b ⟶ G.obj c),
    IsIso (Y.map l) → Y.map l ≫ φ = Y.map r →
    G.map s ≫ (derivedTwoTermRestrictionIso F 0 (a := a) (Iso.refl _)).hom ≫
      F.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso F 0 e).inv = ψ →
    let I : L.mapArrow ⋙ D ≅ Y ⋙ L.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso L 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor A 0)
        L.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    let I' : R.mapArrow ⋙ D ≅ G ⋙ R.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso R 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor B 0)
        R.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    let k := eqToIso (congrArg Functor.mapArrow h)
    D.map (R.mapArrow.map s ≫ k.inv.app a) ≫
      (I.hom.app a ≫ L.mapDerivedCategory.map φ ≫ I.inv.app d) ≫
      D.map (k.hom.app d ≫ R.mapArrow.map e.inv) =
      I'.hom.app b ≫ R.mapDerivedCategory.map ψ ≫ I'.inv.app c := by
  subst h
  refine fun φ ψ hl hr hψ => ?_
  intro I I' k
  obtain ⟨hisoF, hfracF⟩ := transportedDoubleRoof F 0 l r φ hl hr
  haveI := hisoF
  obtain ⟨_hisoFR, hfracFR⟩ := transportedDoubleRoof (F ⋙ R) 0 l r φ hl hr
  have hF : inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
        (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) =
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).hom.app a) ≫
        F.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor A 0).obj a) ≫
        F.mapDerivedCategory.map φ ≫
        F.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor A 0).obj d) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).inv.app d) := by
    simpa using hfracF
  have hFR : inv ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map ((F ⋙ R).mapArrow.map l)) ≫
        (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map ((F ⋙ R).mapArrow.map r) =
      I.hom.app a ≫ (F ⋙ R).mapDerivedCategory.map φ ≫ I.inv.app d := hfracFR
  have hk1 : k.inv.app a = 𝟙 _ := by
    show (eqToIso (congrArg Functor.mapArrow (Eq.refl (F ⋙ R)))).inv.app a = 𝟙 _
    simp
  have hk2 : k.hom.app d = 𝟙 _ := by
    show (eqToIso (congrArg Functor.mapArrow (Eq.refl (F ⋙ R)))).hom.app d = 𝟙 _
    simp
  have hφ' : (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l) ≫
        (inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
          (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) ≫
          (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv) =
      (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r ≫ e.inv) := by
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, ← Functor.map_comp]
  have step : (DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).hom.app a) ≫
        F.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor A 0).obj a) ≫
        F.mapDerivedCategory.map φ ≫
        F.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor A 0).obj d) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).inv.app d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map e.inv) =
    inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
      (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) ≫
      (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv := by
    rw [← hF]
    simp only [Category.assoc, Functor.comp_map]
  have hψ2 : ψ = (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map s ≫
      (inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
        (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) ≫
        (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv) := by
    rw [← hψ, HodgeAtoms.derivedTwoTermRestrictionIso_hom_eq,
      HodgeAtoms.derivedTwoTermRestrictionIso_inv_eq]
    simp only [Functor.mapIso_refl, Iso.refl_trans, Iso.trans_inv, Iso.app_hom,
      Iso.app_inv, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc, Functor.comp_map]
    simp only [Category.assoc, Functor.comp_map] at step
    exact congrArg _ step
  obtain ⟨_hisoR, hfracR⟩ := transportedDoubleRoof R 0 (F.mapArrow.map l) (F.mapArrow.map r ≫ e.inv)
    (inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
      (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) ≫
      (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv) hisoF hφ'
  have hR : inv ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map l))) ≫
        (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map r ≫ e.inv)) =
      I'.hom.app (F.mapArrow.obj a) ≫
        R.mapDerivedCategory.map (inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l)) ≫
          (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r) ≫
          (cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv) ≫
        I'.inv.app c := hfracR
  have hnat : I'.hom.app b ≫ R.mapDerivedCategory.map ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map s) =
      (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map s) ≫
        I'.hom.app (F.mapArrow.obj a) := (I'.hom.naturality s).symm
  have hL : (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map s) ≫
        inv ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map l))) ≫
        (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map r ≫ e.inv)) =
      I'.hom.app b ≫ R.mapDerivedCategory.map ψ ≫ I'.inv.app c := by
    rw [hR, hψ2]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (I'.hom.app b)
        (R.mapDerivedCategory.map ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map s))
        (R.mapDerivedCategory.map (inv ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map l))) ≫
          R.mapDerivedCategory.map ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map (F.mapArrow.map r)) ≫
          R.mapDerivedCategory.map ((cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q).map e.inv) ≫
          I'.inv.app c),
      hnat]
    simp only [Category.assoc]
  have hk3 : R.mapArrow.map s ≫ k.inv.app a = R.mapArrow.map s := by
    rw [hk1]
    exact Category.comp_id _
  have hk4 : k.hom.app d ≫ R.mapArrow.map e.inv = R.mapArrow.map e.inv := by
    rw [hk2]
    exact Category.id_comp _
  rw [hk3, hk4, ← hFR]
  simp only [Category.assoc]
  show (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map s) ≫
      inv ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map l))) ≫
      (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map (F.mapArrow.map r)) ≫
      (cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map (R.mapArrow.map e.inv) =
    I'.hom.app b ≫ R.mapDerivedCategory.map ψ ≫ I'.inv.app c
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact hL

end HodgeAtoms.Stack.CotangentLocal
