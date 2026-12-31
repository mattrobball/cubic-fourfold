module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_degreewise

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ w₄

/-- Read a localized degreewise comparison on a complex concentrated
in one degree. -/
@[blueprint "HodgeAtoms.Stack.degreewiseComparison_to_derived_single"]
theorem degreewiseComparison_to_derived_single
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} A] [HasDerivedCategory.{w₄} B]
    (U : C ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (V : D ⥤ B) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : C ⥤ D) [F.Additive] (b : U ⋙ G ⟶ F ⋙ V) :
    let c := ComplexShape.up ℤ
    ∀ (n : ℤ) (M : C),
      let X := (single C c n).obj M
      G.mapDerivedCategory.map (U.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((U.mapHomologicalComplex c).obj X) ≫
        DerivedCategory.Q.map ((b.mapHomologicalComplex c).app X) ≫
        V.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex c).obj X) ≫
        V.mapDerivedCategory.map
          (DerivedCategory.Q.map ((singleMapHomologicalComplex F c n).hom.app M)) ≫
        (V.mapDerivedCategorySingleFunctor n).hom.app (F.obj M) =
      G.mapDerivedCategory.map ((U.mapDerivedCategorySingleFunctor n).hom.app M) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app (U.obj M) ≫
        (DerivedCategory.singleFunctor B n).map (b.app M) := by
  intro c n M X
  have hq := congrArg DerivedCategory.Q.map (degreewiseComparison_single U V G F b n M)
  simp only [map_comp, DerivedCategory.Q_map_single_map, Category.assoc] at hq
  rw [mapDerivedCategorySingle_hom_eq_factors V, mapDerivedCategorySingle_hom_eq_factors U,
    mapDerivedCategorySingle_hom_eq_factors G, G.mapDerivedCategory.map_comp]
  simp only [Category.assoc]
  erw [mapDerivedCategoryFactors_hom_naturality_assoc V,
    Iso.inv_hom_id_app_assoc, mapDerivedCategoryFactors_hom_naturality_assoc G]
  exact congrArg (fun t => G.mapDerivedCategory.map (U.mapDerivedCategoryFactors.hom.app X) ≫
    G.mapDerivedCategoryFactors.hom.app ((U.mapHomologicalComplex c).obj X) ≫ t) hq

end HodgeAtoms.Stack
