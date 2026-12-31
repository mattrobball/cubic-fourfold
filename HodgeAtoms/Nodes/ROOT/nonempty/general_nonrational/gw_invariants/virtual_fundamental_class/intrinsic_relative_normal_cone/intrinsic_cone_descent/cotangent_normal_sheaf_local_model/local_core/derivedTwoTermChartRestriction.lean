module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.twoTermChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- Compatibility of a derived comparison on double complexes follows from
its comparison on cochains and the two component squares. -/
theorem derivedTwoTerm_chartRestriction {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory E]
    {F : A ⥤ B} {T : A ⥤ C} {W : C ⥤ E} {S : B ⥤ E}
    [F.Additive] [T.Additive] [W.Additive] [S.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (α : T ⋙ W ⟶ F ⋙ S)
    (L : DerivedCategory C ⥤ DerivedCategory E)
    (τ : DerivedCategory.Q ⋙ L ⟶ W.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory)
    (n : ℤ) {a : Arrow A} {b : Arrow B}
    (β : F.mapArrow.obj a ⟶ b)
    (k : W.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj b)
    (hl : α.app a.left ≫ S.map β.left = k.left)
    (hr : α.app a.right ≫ S.map β.right = k.right) :
    let X := (cochainDoubleFunctor A n).obj a
    let Y := (cochainDoubleFunctor C n).obj (T.mapArrow.obj a)
    L.map (T.mapDerivedCategoryFactors.hom.app X) ≫
        τ.app _ ≫ DerivedCategory.Q.map ((mapCochainSquare α).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
        S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        S.mapDerivedCategoryFactors.hom.app _ →
    L.map (derivedTwoTermRestrictionIso T n (a := a) (Iso.refl _)).inv ≫
      τ.app Y ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso W n).inv.app (T.mapArrow.obj a) ≫
          (cochainDoubleFunctor E n).map k) =
    σ.hom.app (DerivedCategory.Q.obj X) ≫
      S.mapDerivedCategory.map ((derivedTwoTermRestrictionIso F n (a := a) (Iso.refl _)).inv ≫
        (cochainDoubleFunctor B n ⋙ DerivedCategory.Q).map β) ≫
      (derivedTwoTermRestrictionIso S n (a := b) (Iso.refl _)).inv := by
  intro X Y hσ
  have ht := τ.naturality ((cochainDoubleFunctorMapComplexIso T n).inv.app a)
  simp only [Functor.comp_map] at ht
  have hc := twoTerm_chartRestriction α n β k hl hr
  simp only [derivedTwoTermRestrictionIso_inv_eq, Iso.trans_inv, Functor.mapIso_inv,
    Iso.refl_inv, CategoryTheory.Functor.map_id, Category.comp_id, Iso.app_inv,
    Functor.comp_map, Category.assoc]
  rw [L.map_comp, Category.assoc, reassoc_of% ht, ← DerivedCategory.Q.map_comp, hc,
    DerivedCategory.Q.map_comp, reassoc_of% hσ, S.mapDerivedCategory.map_comp,
    Category.assoc, ← DerivedCategory.Q.map_comp,
    reassoc_of% S.mapDerivedCategoryFactors_hom_naturality, DerivedCategory.Q.map_comp]

end HodgeAtoms.Stack.CotangentLocal
