module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- The action of an exact functor on a map between one-term complexes in the derived category that is
given by maps of complexes. -/
theorem mapDerivedCategory_single_comp {C C' : Type*} [Category* C] [Category* C'] [Abelian C]
    [Abelian C'] (F : C ⥤ C') [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] {K : CochainComplex C ℤ} {a b : ℤ} {B T : C}
    (x : K ⟶ (CochainComplex.singleFunctor C a).obj B)
    (q : K ⟶ (CochainComplex.singleFunctor C b).obj T)
    (σ : (DerivedCategory.singleFunctor C a).obj B ⟶ (DerivedCategory.singleFunctor C b).obj T)
    (hσ : DerivedCategory.Q.map x ≫ σ = DerivedCategory.Q.map q) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a).hom.app B) ≫
      (F.mapDerivedCategorySingleFunctor a).inv.app B ≫ F.mapDerivedCategory.map σ ≫
        (F.mapDerivedCategorySingleFunctor b).hom.app T =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) b).hom.app T) := by
  have key {n : ℤ} {Y : C} (z : K ⟶ (CochainComplex.singleFunctor C n).obj Y) :
      F.mapDerivedCategory.map (DerivedCategory.Q.map z) ≫
          (F.mapDerivedCategorySingleFunctor n).hom.app Y =
        F.mapDerivedCategoryFactors.hom.app K ≫
          DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map z ≫
            (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app Y) := by
    rw [Functor.map_comp, ← F.mapDerivedCategoryFactors_hom_naturality_assoc]
    simp [Functor.mapDerivedCategorySingleFunctor_hom_app,
      DerivedCategory.singleFunctorIsoCompQ_hom_app, DerivedCategory.singleFunctorIsoCompQ_inv_app]
  have h1 := key x
  have h2 := key q
  rw [← hσ, Functor.map_comp, Category.assoc] at h2
  rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app K), ← h2, ← Category.assoc, ← h1]
  simp

/-- An exact functor carries a map to a one-term complex that is an isomorphism in the derived
category to one with the same property. -/
theorem isIso_Q_map_mapped_single {C C' : Type*} [Category* C] [Category* C'] [Abelian C]
    [Abelian C'] (F : C ⥤ C') [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] {K : CochainComplex C ℤ} {a : ℤ} {B : C}
    (x : K ⟶ (CochainComplex.singleFunctor C a).obj B) [IsIso (DerivedCategory.Q.map x)] :
    IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a).hom.app B)) := by
  have : IsIso (F.mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map x)) := by
    rw [← F.mapDerivedCategoryFactors_hom_naturality]
    infer_instance
  have := IsIso.of_isIso_comp_left (F.mapDerivedCategoryFactors.hom.app K)
    (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map x))
  rw [Functor.map_comp]
  infer_instance

end HodgeAtoms
