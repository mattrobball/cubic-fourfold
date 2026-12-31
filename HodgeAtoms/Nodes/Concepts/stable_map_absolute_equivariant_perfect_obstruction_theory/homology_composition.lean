module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization DerivedCategory

namespace HodgeAtoms

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-- Transport the normalization factor on a cochain through a composite. -/
theorem homologyCompositionNormalization
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
    (F : A ⥤ B) (G : B ⥤ C) (T : A ⥤ C) [F.Additive] [G.Additive] [T.Additive]
    [F.PreservesHomology] [G.PreservesHomology] [T.PreservesHomology]
    (e : T ≅ F ⋙ G) (j : ℤ) (M : CochainComplex A ℤ) :
    let MF := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
    let u := (Functor.mapHomologicalComplexCompIso e.symm (ComplexShape.up ℤ)).inv.app M
    T.map ((homologyFunctorFactors A j).hom.app M) ≫ ((M.sc j).mapHomologyIso T).inv ≫
        HomologicalComplex.homologyMap u j =
      e.hom.app ((homologyFunctor A j).obj (Q.obj M)) ≫
        G.map (F.map ((homologyFunctorFactors A j).hom.app M) ≫
          ((M.sc j).mapHomologyIso F).inv) ≫ ((MF.sc j).mapHomologyIso G).inv := by
  intro MF u
  have : (F ⋙ G).PreservesHomology :=
    Stacks.CategoryTheory.Functor.preservesHomology_comp F G
  have hsc : ((M.sc j).mapHomologyIso T).inv ≫ HomologicalComplex.homologyMap u j =
      e.hom.app ((M.sc j).homology) ≫ ((M.sc j).mapHomologyIso (F ⋙ G)).inv := by
    rw [NatTrans.app_homology e.hom (M.sc j)]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hn : T.map ((homologyFunctorFactors A j).hom.app M) ≫ e.hom.app ((M.sc j).homology) =
      e.hom.app ((homologyFunctor A j).obj (Q.obj M)) ≫
        G.map (F.map ((homologyFunctorFactors A j).hom.app M)) :=
    e.hom.naturality ((homologyFunctorFactors A j).hom.app M)
  rw [hsc, Stacks.CategoryTheory.ShortComplex.mapHomologyIso_comp_inv,
    ← Category.assoc, hn, Category.assoc, G.map_comp, Category.assoc]
  rfl

end HodgeAtoms
