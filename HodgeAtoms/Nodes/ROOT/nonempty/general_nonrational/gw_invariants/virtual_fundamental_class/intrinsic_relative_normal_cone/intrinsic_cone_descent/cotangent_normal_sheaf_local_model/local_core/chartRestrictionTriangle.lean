module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionDerivedTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionDerived

public noncomputable section
open CategoryTheory Limits Functor
namespace HodgeAtoms.Stack.CotangentLocal

/-- The restriction square of derived functors has a comparison compatible
both with cochain representatives and with the specified chart triangle. -/
theorem chartRestriction_triangle {H A B C E : Type*}
    [Category* H] [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian H] [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory H] [HasDerivedCategory A] [HasDerivedCategory B]
    [HasDerivedCategory C] [HasDerivedCategory E]
    {F : A ⥤ B} {T : A ⥤ C} {W : C ⥤ E} {S : B ⥤ E}
    {P : H ⥤ A} {P' : H ⥤ B} {U : H ⥤ C} {V : H ⥤ E}
    [P.Additive] [P'.Additive] [U.Additive] [V.Additive]
    [F.Additive] [T.Additive] [W.Additive] [S.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
    (α : T ⋙ W ≅ F ⋙ S) (i : U ≅ P ⋙ T) (j : V ≅ P' ⋙ S)
    (m : V ≅ U ⋙ W) (r : P ⋙ F ≅ P')
    (ho : ∀ M, m.hom.app M ≫ W.map (i.hom.app M) ≫ α.hom.app (P.obj M) ≫
      S.map (r.hom.app M) = j.hom.app M)
    (L : DerivedCategory C ⥤ DerivedCategory E)
    (τ : DerivedCategory.Q ⋙ L ⟶ W.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [IsIso τ]
    {D : DerivedCategory H ⥤ DerivedCategory C} {D' : DerivedCategory H ⥤ DerivedCategory E}
    (a : D ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
    (b : D' ≅ P'.mapDerivedCategory ⋙ S.mapDerivedCategory)
    (g : D' ≅ D ⋙ L) (δ : P.mapDerivedCategory ⋙ F.mapDerivedCategory ≅ P'.mapDerivedCategory)
    (d : DerivedCategory.Q ⋙ D ⟶ U.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (d' : DerivedCategory.Q ⋙ D' ⟶ V.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (ha : ∀ K, a.hom.app (DerivedCategory.Q.obj K) ≫
      T.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      T.mapDerivedCategoryFactors.hom.app _ = d.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex i (ComplexShape.up ℤ)).hom.app K))
    (hb : ∀ K, b.hom.app (DerivedCategory.Q.obj K) ≫
      S.mapDerivedCategory.map (P'.mapDerivedCategoryFactors.hom.app K) ≫
      S.mapDerivedCategoryFactors.hom.app _ = d'.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex j (ComplexShape.up ℤ)).hom.app K))
    (hδ : ∀ K, δ.hom.app (DerivedCategory.Q.obj K) ≫ P'.mapDerivedCategoryFactors.hom.app K =
      F.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso r (ComplexShape.up ℤ)).hom.app K))
    (hg : ∀ K, g.hom.app (DerivedCategory.Q.obj K) ≫ L.map (d.app K) ≫ τ.app _ =
      d'.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)) :
    ∃ σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory,
    (∀ X, L.map (T.mapDerivedCategoryFactors.hom.app X) ≫ τ.app _ ≫
      DerivedCategory.Q.map ((mapCochainSquare α.hom).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
      S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
      S.mapDerivedCategoryFactors.hom.app _) ∧
    ∀ K, g.hom.app K ≫ L.map (a.hom.app K) ≫ σ.hom.app (P.mapDerivedCategory.obj K) ≫
      S.mapDerivedCategory.map (δ.hom.app K) = b.hom.app K := by
  obtain ⟨σ, hσ⟩ := chartRestriction_derivedComparison α L τ
  refine ⟨σ, hσ, ?_⟩
  let z : D' ⟶ P'.mapDerivedCategory ⋙ S.mapDerivedCategory :=
    g.hom ≫ whiskerRight a.hom L ≫ whiskerLeft P.mapDerivedCategory σ.hom ≫
      whiskerRight δ.hom S.mapDerivedCategory
  have hz : z = b.hom := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso H (ComplexShape.up ℤ))
    intro K
    exact chartRestriction_derivedTriangle α i j m r ho L τ σ K
      (a.app _) (b.app _) (g.app _) (δ.app _) (d.app K) (d'.app K)
      (ha K) (hb K) (hδ K) (hσ _) (hg K)
  exact fun K => NatTrans.congr_app hz K

end HodgeAtoms.Stack.CotangentLocal
