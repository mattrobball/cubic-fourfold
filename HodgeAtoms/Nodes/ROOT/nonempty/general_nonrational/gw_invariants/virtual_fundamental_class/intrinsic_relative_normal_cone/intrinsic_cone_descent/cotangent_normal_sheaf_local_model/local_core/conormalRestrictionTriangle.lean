module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalRestrictionEtale

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- Descend a chart square using the two compatible triangles, one for
the cotangent comparison and one for the change of module restrictions. -/
theorem conormalRestriction_of_triangle {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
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
    (σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory)
    {a : Arrow A} {b : Arrow B}
    (β : F.mapArrow.obj a ⟶ b)
    (k : W.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj b)
    (hl : α.app a.left ≫ S.map β.left = k.left)
    (hr : α.app a.right ≫ S.map β.right = k.right) :
    let n : ℤ := -1
    let X := (cochainDoubleFunctor A n).obj a
    let X' := (cochainDoubleFunctor B n).obj b
    let Y := (cochainDoubleFunctor C n).obj (T.mapArrow.obj a)
    let y := T.mapDerivedCategoryFactors.app X ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex T n).choose.app a).symm
    let y' := S.mapDerivedCategoryFactors.app X' ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex S n).choose.app b).symm
    ∀ {Z : DerivedCategory A} {Z' : DerivedCategory B}
      {U : DerivedCategory C} {U' : DerivedCategory E}
      (c : Z ⟶ DerivedCategory.Q.obj X) (c' : Z' ⟶ DerivedCategory.Q.obj X')
      (δ : F.mapDerivedCategory.obj Z ≅ Z')
      {P : DerivedCategory C} {Q : DerivedCategory E}
      (i : P ≅ T.mapDerivedCategory.obj Z) (j : Q ≅ S.mapDerivedCategory.obj Z')
      (g : Q ≅ L.obj P) (t : P ≅ U) (t' : Q ≅ U') (p : L.obj U ⟶ U'),
    let e := i.symm ≪≫ t
    let e' := j.symm ≪≫ t'
    g.hom ≫ L.map t.hom ≫ p = t'.hom →
    g.hom ≫ L.map i.hom ≫ σ.hom.app Z ≫ S.mapDerivedCategory.map δ.hom = j.hom →
    L.map (T.mapDerivedCategoryFactors.hom.app X) ≫
        τ.app _ ≫ DerivedCategory.Q.map ((mapCochainSquare α).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
        S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        S.mapDerivedCategoryFactors.hom.app _ →
    L.map (e.inv ≫ T.mapDerivedCategory.map c ≫ y.hom) ≫
      τ.app Y ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso W n).inv.app (T.mapArrow.obj a) ≫
          (cochainDoubleFunctor E n).map k) =
      p ≫ e'.inv ≫ S.mapDerivedCategory.map c' ≫ y'.hom →
    F.mapDerivedCategory.map c ≫ (derivedTwoTermRestrictionIso F n (a := a) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor B n ⋙ DerivedCategory.Q).map β = δ.hom ≫ c' := by
  intro n X X' Y y y' Z Z' U U' c c' δ P Q i j g t t' p e e' ht hi hσ hc
  refine conormalRestriction_of_etale α L τ σ β k hl hr c c' δ e e' p ?_ hσ hc
  apply (cancel_epi (g.hom ≫ L.map i.hom)).mp
  simp only [e, e', Iso.trans_hom, Iso.symm_hom, L.map_comp, Category.assoc,
    ← Functor.mapIso_hom, ← Functor.mapIso_inv, Iso.hom_inv_id_assoc]
  rw [Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, ht, reassoc_of% hi, j.hom_inv_id_assoc]

end HodgeAtoms.Stack.CotangentLocal
