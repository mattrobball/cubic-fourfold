module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedTwoTermChartRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso.api
import StacksFrontier.AlgebraicGeometry.LocalCohomology.GeneralSupports.SupportedDerivedCategory

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- An intrinsic étale chart square descends to the slices. The first
compatibility identifies the cotangent transition, while the next three
identify pullback on cochains and on the terms of the conormal arrow. -/
theorem conormalRestriction_of_etale {A B C E : Type*}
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
      (e : T.mapDerivedCategory.obj Z ≅ U) (e' : S.mapDerivedCategory.obj Z' ≅ U')
      (p : L.obj U ⟶ U'),
    L.map e.hom ≫ p = σ.hom.app Z ≫ S.mapDerivedCategory.map δ.hom ≫ e'.hom →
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
  intro n X X' Y y y' Z Z' U U' c c' δ e e' p hp hσ hc
  have : S.asEquivalence.functor.Additive := inferInstanceAs S.Additive
  have : S.mapDerivedCategory.IsEquivalence :=
    Stacks.Module.mapDerivedCategory_isEquivalence_of_equivalence S.asEquivalence
  refine conormalRestriction_of_chart _ _ L _ σ c c' δ _ e e' y y' p _ hp ?_ hc
  have h := derivedTwoTerm_chartRestriction α L τ σ n β k hl hr hσ
  simpa only [derivedTwoTermRestrictionIso_def T, derivedTwoTermRestrictionIso_def S,
    Functor.mapIso_refl, Iso.refl_trans, Iso.trans_inv, Iso.symm_inv, Iso.app_hom,
    y, y', X, X', Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Y] using! h

end HodgeAtoms.Stack.CotangentLocal
