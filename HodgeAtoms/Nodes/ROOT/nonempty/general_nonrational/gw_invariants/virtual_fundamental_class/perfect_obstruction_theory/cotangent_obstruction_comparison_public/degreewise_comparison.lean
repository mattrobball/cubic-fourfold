module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ w₄

/-- Apply an abelian comparison degreewise and conjugate it by the
localization comparisons of the exact functors. -/
@[blueprint "HodgeAtoms.Stack.degreewiseComparison_to_derived"]
theorem degreewiseComparison_to_derived
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} A] [HasDerivedCategory.{w₄} B]
    (U : C ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (V : D ⥤ B) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : C ⥤ D) [F.Additive] (b : U ⋙ G ⟶ F ⋙ V) :
    let c := ComplexShape.up ℤ
    ∃ β : DerivedCategory.Q ⋙ (U.mapDerivedCategory ⋙ G.mapDerivedCategory) ⟶
        (F.mapHomologicalComplex c ⋙ DerivedCategory.Q) ⋙ V.mapDerivedCategory,
      ∀ X : CochainComplex C ℤ, β.app X =
        G.mapDerivedCategory.map (U.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((U.mapHomologicalComplex c).obj X) ≫
        DerivedCategory.Q.map ((b.mapHomologicalComplex c).app X) ≫
        V.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex c).obj X) := by
  intro c
  let β₀ : U.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c ⟶
      F.mapHomologicalComplex c ⋙ V.mapHomologicalComplex c := b.mapHomologicalComplex c
  let β := (associator DerivedCategory.Q U.mapDerivedCategory G.mapDerivedCategory).inv ≫
    whiskerRight U.mapDerivedCategoryFactors.hom G.mapDerivedCategory ≫
    (associator _ _ _).hom ≫
    whiskerLeft (U.mapHomologicalComplex c) G.mapDerivedCategoryFactors.hom ≫
    (associator _ _ _).inv ≫ whiskerRight β₀ DerivedCategory.Q ≫
    (associator _ _ _).hom ≫
    whiskerLeft (F.mapHomologicalComplex c) V.mapDerivedCategoryFactors.inv ≫
    (associator _ _ _).inv
  refine ⟨β, fun X => ?_⟩
  simp only [β, NatTrans.comp_app, associator_inv_app, associator_hom_app,
    whiskerRight_app, whiskerLeft_app, Category.id_comp, Category.comp_id]
  rfl

end HodgeAtoms.Stack
