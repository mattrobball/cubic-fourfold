module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api

public noncomputable section
open CategoryTheory Limits CategoryTheory.Functor
namespace HodgeAtoms.Stack.CotangentLocal

/-- A comparison on modules gives a comparison on derived categories with
the prescribed values on cochain representatives. -/
theorem chartRestriction_derivedComparison {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory E]
    {F : A ⥤ B} {T : A ⥤ C} {W : C ⥤ E} {S : B ⥤ E}
    [F.Additive] [T.Additive] [W.Additive] [S.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (α : T ⋙ W ≅ F ⋙ S)
    (L : DerivedCategory C ⥤ DerivedCategory E)
    (τ : DerivedCategory.Q ⋙ L ⟶ W.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [IsIso τ] :
    ∃ σ : T.mapDerivedCategory ⋙ L ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory,
    ∀ X : CochainComplex A ℤ,
      L.map (T.mapDerivedCategoryFactors.hom.app X) ≫
        τ.app _ ≫ DerivedCategory.Q.map ((mapCochainSquare α.hom).app X) =
      σ.hom.app (DerivedCategory.Q.obj X) ≫
        S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        S.mapDerivedCategoryFactors.hom.app _ := by
  let e : T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ W.mapHomologicalComplex _ ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ S.mapHomologicalComplex _ :=
    { hom := mapCochainSquare α.hom
      inv := mapCochainSquare α.inv
      hom_inv_id := by ext X i; simp [mapCochainSquare_app_f]
      inv_hom_id := by ext X i; simp [mapCochainSquare_app_f] }
  let P := Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory E)
  let r : DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ S.mapDerivedCategory) ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ S.mapHomologicalComplex _) ⋙ DerivedCategory.Q :=
    isoWhiskerRight F.mapDerivedCategoryFactors S.mapDerivedCategory ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ)) S.mapDerivedCategoryFactors
  let l : DerivedCategory.Q ⋙ (T.mapDerivedCategory ⋙ L) ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ S.mapHomologicalComplex _) ⋙ DerivedCategory.Q :=
    isoWhiskerRight T.mapDerivedCategoryFactors L ≪≫
      isoWhiskerLeft (T.mapHomologicalComplex (ComplexShape.up ℤ)) (asIso τ) ≪≫ isoWhiskerRight e DerivedCategory.Q
  refine ⟨P.preimageIso (X := T.mapDerivedCategory ⋙ L)
    (Y := F.mapDerivedCategory ⋙ S.mapDerivedCategory) (l ≪≫ r.symm), fun X => ?_⟩
  have h := NatTrans.congr_app (P.map_preimage (X := T.mapDerivedCategory ⋙ L)
    (Y := F.mapDerivedCategory ⋙ S.mapDerivedCategory) (l ≪≫ r.symm).hom) X
  change l.hom.app X = _ ≫ r.hom.app X
  exact (show l.hom.app X = (l ≪≫ r.symm).hom.app X ≫ r.hom.app X by simp).trans
    (congrArg (· ≫ r.hom.app X) h.symm)

end HodgeAtoms.Stack.CotangentLocal
