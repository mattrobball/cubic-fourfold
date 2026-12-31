module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_composition
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization DerivedCategory

namespace HodgeAtoms

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-- Compose the two cochain formulas before passing back to the derived category. -/
theorem pullbackCochainNormalization
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
    (F : A ⥤ B) (G : B ⥤ C) (T : A ⥤ C) [F.Additive] [G.Additive] [T.Additive]
    [F.PreservesHomology] [G.PreservesHomology] [T.PreservesHomology]
    (e : T ≅ F ⋙ G) (j : ℤ)
    (L : DerivedCategory B ⥤ DerivedCategory C)
    (cg : homologyFunctor B j ⋙ G ≅ L ⋙ homologyFunctor C j)
    (M : CochainComplex A ℤ) (U : DerivedCategory B) (V : DerivedCategory C)
    (s : V ≅ L.obj U)
    (cf : F.obj ((homologyFunctor A j).obj (Q.obj M)) ⟶ (homologyFunctor B j).obj U)
    (a : U ⟶ Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
    (b : L.obj (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ⟶
      Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (c : V ⟶ Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) :
    let MF := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
    let MT := (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
    let MFG := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj MF
    let u := (Functor.mapHomologicalComplexCompIso e.symm (ComplexShape.up ℤ)).inv.app M
    s.hom ≫ L.map a ≫ b = c ≫ Q.map u →
    cf ≫ (homologyFunctor B j).map a ≫ (homologyFunctorFactors B j).hom.app MF =
      F.map ((homologyFunctorFactors A j).hom.app M) ≫ ((M.sc j).mapHomologyIso F).inv →
    cg.hom.app (Q.obj MF) ≫ (homologyFunctor C j).map b ≫
      (homologyFunctorFactors C j).hom.app MFG =
      G.map ((homologyFunctorFactors B j).hom.app MF) ≫ ((MF.sc j).mapHomologyIso G).inv →
    (e.hom.app ((homologyFunctor A j).obj (Q.obj M)) ≫ G.map cf ≫ cg.hom.app U ≫
      (homologyFunctor C j).map s.inv) ≫ (homologyFunctor C j).map c ≫
        (homologyFunctorFactors C j).hom.app MT =
      T.map ((homologyFunctorFactors A j).hom.app M) ≫ ((M.sc j).mapHomologyIso T).inv := by
  intro MF MT MFG u hcomp hf hg
  let H := homologyFunctor C j
  have hn : cg.hom.app U ≫ H.map (L.map a) =
      G.map ((homologyFunctor B j).map a) ≫ cg.hom.app (Q.obj MF) := (cg.hom.naturality a).symm
  have hsc := homologyCompositionNormalization F G T e j M
  have hu : IsIso (HomologicalComplex.homologyMap u j) := by
    change IsIso ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) j).map u)
    infer_instance
  apply (cancel_mono (HomologicalComplex.homologyMap u j)).mp
  rw [Category.assoc (T.map _), hsc]
  simp only [Category.assoc]
  have h : s.inv ≫ c ≫ Q.map u = L.map a ≫ b := by
    rw [← hcomp, Iso.inv_hom_id_assoc]
  erw [← homologyFunctorFactors_hom_naturality, ← H.map_comp_assoc c (Q.map u), ← H.map_comp_assoc, h,
    H.map_comp, Category.assoc, reassoc_of% hn, hg, ← G.map_comp_assoc, ← G.map_comp_assoc,
    Category.assoc cf, hf]

end HodgeAtoms
