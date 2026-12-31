module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace HodgeAtoms.Stack

universe w₁ w₂ w₃ w₄

/-- Lift a compatible square on the two chosen units along the
degree-zero comparison of exact functors. -/
@[blueprint "HodgeAtoms.Stack.singleComparison_unit_transfer"]
theorem singleComparison_unit_transfer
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
    {P : DerivedCategory D}
    (l : (DerivedCategory.singleFunctor D 0).obj Y ≅ P)
    (χ : P ⟶ (DerivedCategory.singleFunctor D 0).obj (F.obj X))
    (hl : l.hom ≫ χ = (DerivedCategory.singleFunctor D 0).map e.hom)
    (t : G.mapDerivedCategory.obj (U.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor C 0).obj X)) ⟶ V.mapDerivedCategory.obj P)
    (ht : t ≫ V.mapDerivedCategory.map χ ≫
        (V.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) =
      G.mapDerivedCategory.map ((U.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app (U.obj X) ≫
        (DerivedCategory.singleFunctor B 0).map (b.app X)) :
    (DerivedCategory.singleFunctor B 0).map d ≫
        (V.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
        V.mapDerivedCategory.map l.hom =
      (DerivedCategory.singleFunctor B 0).map k ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
        G.mapDerivedCategory.map ((DerivedCategory.singleFunctor A 0).map a ≫
          (U.mapDerivedCategorySingleFunctor 0).inv.app X) ≫ t := by
  have : IsIso (l.hom ≫ χ) := hl.symm ▸ inferInstance
  have : IsIso χ := IsIso.of_isIso_comp_left l.hom χ
  have hv := (V.mapDerivedCategorySingleFunctor 0).hom.naturality e.hom
  have hg := (G.mapDerivedCategorySingleFunctor 0).hom.naturality a
  simp only [Functor.comp_map] at hv hg
  apply (cancel_mono (V.mapDerivedCategory.map χ ≫
    (V.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X))).mp
  simp only [Category.assoc, ht, G.mapDerivedCategory.map_comp]
  erw [← V.mapDerivedCategory.map_comp_assoc, hl, hv, Iso.inv_hom_id_app_assoc,
    ← G.mapDerivedCategory.map_comp_assoc ((U.mapDerivedCategorySingleFunctor 0).inv.app X),
    Iso.inv_hom_id_app, G.mapDerivedCategory.map_id, Category.id_comp,
    ← Category.assoc (G.mapDerivedCategory.map _), hg]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← (DerivedCategory.singleFunctor B 0).map_comp,
    hu]

end HodgeAtoms.Stack
