module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_unit_transfer

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ w₄

/-- Compare a morphism between single complexes after either route. -/
@[blueprint "HodgeAtoms.Stack.singleComparison_class_transfer"]
theorem singleComparison_class_transfer
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} A] [HasDerivedCategory.{w₄} B]
    (U : C ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (V : D ⥤ B) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : C ⥤ D) (b : U ⋙ G ⟶ F ⋙ V)
    {X : C} {Y : D} {Z : A} {W : B}
    (k : W ⟶ G.obj Z) (a : Z ⟶ U.obj X) (d : W ⟶ V.obj Y)
    (e : Y ≅ F.obj X) (hu : k ≫ G.map a ≫ b.app X = d ≫ V.map e.hom)
    (L : DerivedCategory C ⥤ DerivedCategory D)
    (l : (DerivedCategory.singleFunctor D 0).obj Y ≅
      L.obj ((DerivedCategory.singleFunctor C 0).obj X))
    (χ : ∀ (i : ℤ) (T : C), L.obj ((DerivedCategory.singleFunctor C i).obj T) ⟶
      (DerivedCategory.singleFunctor D i).obj (F.obj T))
    (hl : l.hom ≫ χ 0 X = (DerivedCategory.singleFunctor D 0).map e.hom)
    (θ : U.mapDerivedCategory ⋙ G.mapDerivedCategory ⟶ L ⋙ V.mapDerivedCategory)
    (hθ : ∀ i T, θ.app ((DerivedCategory.singleFunctor C i).obj T) ≫
        V.mapDerivedCategory.map (χ i T) ≫
        (V.mapDerivedCategorySingleFunctor i).hom.app (F.obj T) =
      G.mapDerivedCategory.map ((U.mapDerivedCategorySingleFunctor i).hom.app T) ≫
        (G.mapDerivedCategorySingleFunctor i).hom.app (U.obj T) ≫
        (DerivedCategory.singleFunctor B i).map (b.app T))
    (n : ℤ) (M : C) (x : (DerivedCategory.singleFunctor C 0).obj X ⟶
      (DerivedCategory.singleFunctor C n).obj M) :
    (DerivedCategory.singleFunctor B 0).map d ≫
        (V.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
        V.mapDerivedCategory.map (l.hom ≫ L.map x ≫ χ n M) ≫
        (V.mapDerivedCategorySingleFunctor n).hom.app (F.obj M) =
      (DerivedCategory.singleFunctor B 0).map k ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
        G.mapDerivedCategory.map ((DerivedCategory.singleFunctor A 0).map a ≫
          (U.mapDerivedCategorySingleFunctor 0).inv.app X ≫ U.mapDerivedCategory.map x ≫
          (U.mapDerivedCategorySingleFunctor n).hom.app M) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app (U.obj M) ≫
        (DerivedCategory.singleFunctor B n).map (b.app M) := by
  have h := singleComparison_unit_transfer U V G F b k a d e hu l (χ 0 X) hl _ (hθ 0 X)
  have hnat := θ.naturality_assoc x (V.mapDerivedCategory.map (χ n M) ≫
    (V.mapDerivedCategorySingleFunctor n).hom.app (F.obj M))
  simp only [Functor.comp_map, Category.assoc, hθ] at hnat
  have h' := congrArg (fun f => f ≫ V.mapDerivedCategory.map (L.map x) ≫
    V.mapDerivedCategory.map (χ n M) ≫
    (V.mapDerivedCategorySingleFunctor n).hom.app (F.obj M)) h
  simp only [Functor.map_comp, Category.assoc, ← hnat] at h' ⊢
  exact h'

end HodgeAtoms.Stack
