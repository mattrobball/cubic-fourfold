module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionPaste

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- Compatibility of chart restriction on the derived object represented
by a cochain complex, from the ordinary triangle on each term. -/
theorem chartRestriction_derivedTriangle {H A B C E : Type*}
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
    (σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory)
    (K : CochainComplex H ℤ) :
    let c := ComplexShape.up ℤ
    let X := (P.mapHomologicalComplex c).obj K
    let X' := (P'.mapHomologicalComplex c).obj K
    let I := (NatIso.mapHomologicalComplex i c).hom.app K
    let J := (NatIso.mapHomologicalComplex j c).hom.app K
    let R := (Functor.mapHomologicalComplexCompIso r c).hom.app K
    let M := (NatIso.mapHomologicalComplex m c).app K
    ∀ {Y : DerivedCategory C} {Z : DerivedCategory E}
      (a : Y ≅ T.mapDerivedCategory.obj (P.mapDerivedCategory.obj (DerivedCategory.Q.obj K)))
      (b : Z ≅ S.mapDerivedCategory.obj (P'.mapDerivedCategory.obj (DerivedCategory.Q.obj K)))
      (g : Z ≅ L.obj Y)
      (δ : F.mapDerivedCategory.obj (P.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
        P'.mapDerivedCategory.obj (DerivedCategory.Q.obj K))
      (d : Y ⟶ DerivedCategory.Q.obj ((U.mapHomologicalComplex c).obj K))
      (d' : Z ⟶ DerivedCategory.Q.obj ((V.mapHomologicalComplex c).obj K)),
    a.hom ≫ T.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      T.mapDerivedCategoryFactors.hom.app X = d ≫ DerivedCategory.Q.map I →
    b.hom ≫ S.mapDerivedCategory.map (P'.mapDerivedCategoryFactors.hom.app K) ≫
      S.mapDerivedCategoryFactors.hom.app X' = d' ≫ DerivedCategory.Q.map J →
    δ.hom ≫ P'.mapDerivedCategoryFactors.hom.app K =
      F.mapDerivedCategory.map (P.mapDerivedCategoryFactors.hom.app K) ≫
      F.mapDerivedCategoryFactors.hom.app X ≫ DerivedCategory.Q.map R →
    L.map (T.mapDerivedCategoryFactors.hom.app X) ≫ τ.app _ ≫
      DerivedCategory.Q.map ((mapCochainSquare α.hom).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
      S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
      S.mapDerivedCategoryFactors.hom.app _ →
    g.hom ≫ L.map d ≫ τ.app _ = d' ≫ DerivedCategory.Q.map M.hom →
    g.hom ≫ L.map a.hom ≫ σ.hom.app (P.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
      S.mapDerivedCategory.map δ.hom = b.hom := by
  intro c X X' I J R M Y Z a b g δ d d' ha hb hδ hσ hg
  let Q := DerivedCategory.Q (C := E)
  let Y₁ := (F.mapHomologicalComplex c).obj X
  refine chartRestriction_paste F.mapDerivedCategory T.mapDerivedCategory L S.mapDerivedCategory
    σ a b g δ (P.mapDerivedCategoryFactors.app K) (P'.mapDerivedCategoryFactors.app K)
    (T.mapDerivedCategoryFactors.app X) (S.mapDerivedCategoryFactors.app X')
    (F.mapDerivedCategoryFactors.app X) (S.mapDerivedCategoryFactors.app Y₁)
    (DerivedCategory.Q.map R) d (DerivedCategory.Q.map I) d' (Q.map J)
    (τ.app _) (Q.map ((mapCochainSquare α.hom).app X))
    (τ.app _ ≫ Q.map M.inv) ha hb hδ hσ ?_ ?_
  · rw [← Category.assoc (L.map d), ← Category.assoc, ← Category.assoc, Category.assoc _ (L.map d), hg]
    simp [Q, ← Functor.map_comp]
  · have hn := τ.naturality I
    simp only [Functor.comp_map] at hn
    have hR := S.mapDerivedCategoryFactors_hom_naturality R
    have hK : (W.mapHomologicalComplex c).map I ≫ (mapCochainSquare α.hom).app X ≫
        (S.mapHomologicalComplex c).map R = M.inv ≫ J := by
      rw [Iso.eq_inv_comp]
      ext n : 1
      simp only [HomologicalComplex.comp_f, M, I, J, R, NatIso.mapHomologicalComplex_hom_app_f,
        Functor.mapHomologicalComplexCompIso_hom_app_f, Iso.app_hom, mapCochainSquare_app_f,
        Functor.mapHomologicalComplex_map_f]
      exact ho (K.X n)
    simp only [Iso.app_inv, Iso.app_hom, Category.assoc]
    erw [reassoc_of% hn, hR, S.mapDerivedCategoryFactors.inv_hom_id_app_assoc,
      ← Q.map_comp, ← Q.map_comp, hK, Q.map_comp]

end HodgeAtoms.Stack.CotangentLocal
