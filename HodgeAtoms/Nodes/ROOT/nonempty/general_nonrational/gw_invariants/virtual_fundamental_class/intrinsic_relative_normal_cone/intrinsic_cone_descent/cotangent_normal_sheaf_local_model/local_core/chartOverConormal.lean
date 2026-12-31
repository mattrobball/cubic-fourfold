module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalRestrictionTriangle

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- The comparison on cochains determines the conormal square after restriction.
The intrinsic square is tested on the arrow induced by the module comparison. -/
theorem chartOver_conormal {I A B C E : Type*}
    [Category* I] [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory E]
    {F : A ⥤ B} {T : A ⥤ C} {W : C ⥤ E} {S : B ⥤ E}
    [F.Additive] [T.Additive] [W.Additive] [S.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [S.IsEquivalence]
    (α : T ⋙ W ⟶ F ⋙ S)
    (L : DerivedCategory C ⥤ DerivedCategory E)
    (τ : DerivedCategory.Q ⋙ L ⟶ W.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (P : I ⥤ DerivedCategory A) (P' : I ⥤ DerivedCategory B)
    (δ : P ⋙ F.mapDerivedCategory ≅ P')
    {J : I ⥤ DerivedCategory C} {J' : I ⥤ DerivedCategory E}
    (i : J ≅ P ⋙ T.mapDerivedCategory) (j : J' ≅ P' ⋙ S.mapDerivedCategory)
    (g : J' ≅ J ⋙ L)
    (h : ∃ σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory,
      (∀ X, L.map (T.mapDerivedCategoryFactors.hom.app X) ≫
        τ.app _ ≫ DerivedCategory.Q.map ((mapCochainSquare α).app X) =
        σ.hom.app (DerivedCategory.Q.obj X) ≫
          S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
          S.mapDerivedCategoryFactors.hom.app _) ∧
      ∀ K, g.hom.app K ≫ L.map (i.hom.app K) ≫ σ.hom.app (P.obj K) ≫
        S.mapDerivedCategory.map (δ.hom.app K) = j.hom.app K)
    (K : I) {a : Arrow A} {b : Arrow B} (β : F.mapArrow.obj a ⟶ b) :
    let n : ℤ := -1
    let X := (cochainDoubleFunctor A n).obj a
    let X' := (cochainDoubleFunctor B n).obj b
    let Y := (cochainDoubleFunctor C n).obj (T.mapArrow.obj a)
    let y := T.mapDerivedCategoryFactors.app X ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex T n).choose.app a).symm
    let y' := S.mapDerivedCategoryFactors.app X' ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex S n).choose.app b).symm
    ∀ {U : DerivedCategory C} {U' : DerivedCategory E}
      (c : P.obj K ⟶ DerivedCategory.Q.obj X) (c' : P'.obj K ⟶ DerivedCategory.Q.obj X')
      (t : J.obj K ≅ U) (t' : J'.obj K ≅ U') (p : L.obj U ⟶ U'),
    let e := (i.app K).symm ≪≫ t
    let e' := (j.app K).symm ≪≫ t'
    g.hom.app K ≫ L.map t.hom ≫ p = t'.hom →
    (∀ (k : W.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj b),
      α.app a.left ≫ S.map β.left = k.left →
      α.app a.right ≫ S.map β.right = k.right →
    L.map (e.inv ≫ T.mapDerivedCategory.map c ≫ y.hom) ≫
      τ.app Y ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso W n).inv.app (T.mapArrow.obj a) ≫
          (cochainDoubleFunctor E n).map k) =
      p ≫ e'.inv ≫ S.mapDerivedCategory.map c' ≫ y'.hom) →
    F.mapDerivedCategory.map c ≫ (derivedTwoTermRestrictionIso F n (a := a) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor B n ⋙ DerivedCategory.Q).map β = δ.hom.app K ≫ c' := by
  intro n X X' Y y y' U U' c c' t t' p e e' ht hc
  obtain ⟨σ, hσ, hi⟩ := h
  let k : W.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj b :=
    ((Functor.mapArrowFunctor A E).map α).app a ≫ S.mapArrow.map β
  exact conormalRestriction_of_triangle α L τ σ β k rfl rfl c c' (δ.app K)
    (i.app K) (j.app K) (g.app K) t t' p ht (hi K) (hσ X) (hc k rfl rfl)

end HodgeAtoms.Stack.CotangentLocal
