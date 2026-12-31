module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int
public import TauCeti.Algebra.Homology.Monoidal.Basic
import StacksFrontier.Homology.MapHomologicalComplexMonoidal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

private theorem exists_oplaxMonoidal_lift_comp_ι
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.OplaxMonoidal]
    (CY : ObjectProperty C) [CY.IsMonoidal] (CX : ObjectProperty D) [CX.IsMonoidal]
    (h : ∀ K : CY.FullSubcategory, CX (F.obj K.obj)) :
    ∃ g : (CX.lift (CY.ι ⋙ F) h).OplaxMonoidal,
      letI := g
      (Functor.OplaxMonoidal.η (CX.lift (CY.ι ⋙ F) h)).hom =
          Functor.OplaxMonoidal.η F ∧
        ∀ K M : CY.FullSubcategory,
          (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ F) h) K M).hom =
            Functor.OplaxMonoidal.δ F K.obj M.obj := by
  refine ⟨{
    η := CX.homMk (Functor.OplaxMonoidal.η F)
    δ := fun K M => CX.homMk (Functor.OplaxMonoidal.δ F K.obj M.obj)
    δ_natural_left := by
      intro K K' φ M
      apply CX.hom_ext
      exact Functor.OplaxMonoidal.δ_natural_left F φ.hom M.obj
    δ_natural_right := by
      intro K K' M φ
      apply CX.hom_ext
      exact Functor.OplaxMonoidal.δ_natural_right F M.obj φ.hom
    oplax_associativity := by
      intro K M N
      apply CX.hom_ext
      exact Functor.OplaxMonoidal.oplax_associativity F K.obj M.obj N.obj
    oplax_left_unitality := by
      intro K
      apply CX.hom_ext
      exact Functor.OplaxMonoidal.oplax_left_unitality F K.obj
    oplax_right_unitality := by
      intro K
      apply CX.hom_ext
      exact Functor.OplaxMonoidal.oplax_right_unitality F K.obj
  }, ?_, ?_⟩
  · rfl
  · intro K M
    rfl

@[blueprint "scheme_pullback_flat_resolution_oplax"]
theorem schemePullbackFlatResolutionOplax {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback f
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      HomologicalComplex.monoidalCategory AY (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      HomologicalComplex.monoidalCategory AX (ComplexShape.up ℤ)
    ∀ (CY : ObjectProperty (CochainComplex AY ℤ)), [CY.IsMonoidal] →
      ∀ (CX : ObjectProperty (CochainComplex AX ℤ)), [CX.IsMonoidal] →
      ∀ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj)),
      let G := CX.lift (CY.ι ⋙ P) h
      ∃ (g : G.OplaxMonoidal),
        letI := g
        letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
        (∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
          F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
              (Functor.OplaxMonoidal.δ G K M).hom.f n =
            Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
              ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq) ∧
        ((Functor.OplaxMonoidal.η G).hom.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom =
          F.map
              (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AY)).hom ≫
            Functor.OplaxMonoidal.η F) := by
  dsimp only
  intro CY instCY CX instCX h
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf Y.sheaf)) ℤ) :=
    HomologicalComplex.monoidalCategory _ _
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf X.sheaf)) ℤ) :=
    HomologicalComplex.monoidalCategory _ _
  letI : (Scheme.Modules.pullback f).Monoidal :=
    (Scheme.Modules.pullbackBraided f).toMonoidal
  haveI : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  haveI : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  haveI : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  haveI : (MonoidalCategory.curriedTensor Y.Modules).Additive :=
    inferInstanceAs ((MonoidalCategory.curriedTensor
      (SheafOfModules.{u} (ringCatSheaf Y.sheaf))).Additive)
  haveI : (MonoidalCategory.curriedTensor X.Modules).Additive :=
    inferInstanceAs ((MonoidalCategory.curriedTensor
      (SheafOfModules.{u} (ringCatSheaf X.sheaf))).Additive)
  haveI : ∀ A : Y.Modules, ((MonoidalCategory.curriedTensor Y.Modules).obj A).Additive :=
    fun A => inferInstanceAs (((MonoidalCategory.curriedTensor
      (SheafOfModules.{u} (ringCatSheaf Y.sheaf))).obj A).Additive)
  haveI : ∀ A : X.Modules, ((MonoidalCategory.curriedTensor X.Modules).obj A).Additive :=
    fun A => inferInstanceAs (((MonoidalCategory.curriedTensor
      (SheafOfModules.{u} (ringCatSheaf X.sheaf))).obj A).Additive)
  letI : ((Scheme.Modules.pullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).Monoidal := inferInstance
  obtain ⟨g, hgη, hgδ⟩ := exists_oplaxMonoidal_lift_comp_ι
    ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)) CY CX h
  refine ⟨g, ?_, ?_⟩
  · intro K M p q n hpq
    rw [hgδ]
    have hμ : Functor.LaxMonoidal.μ
        ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))
        K.obj M.obj =
        (Stacks.CategoryTheory.Functor.mapHomologicalComplexTensorator
          (Scheme.Modules.pullback f :
            SheafOfModules.{u} (ringCatSheaf Y.sheaf) ⥤
              SheafOfModules.{u} (ringCatSheaf X.sheaf))
          K.obj M.obj).hom := rfl
    have hι := Stacks.CategoryTheory.Functor.ι_mapHomologicalComplexTensorator_hom
      (Scheme.Modules.pullback f :
        SheafOfModules.{u} (ringCatSheaf Y.sheaf) ⥤
          SheafOfModules.{u} (ringCatSheaf X.sheaf))
      K.obj M.obj p q n hpq
    rw [← hμ] at hι
    simp only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj]
    apply (cancel_mono (((Stacks.CategoryTheory.Functor.mapHomologicalComplexTensorator
      (Scheme.Modules.pullback f :
        SheafOfModules.{u} (ringCatSheaf Y.sheaf) ⥤
          SheafOfModules.{u} (ringCatSheaf X.sheaf))
      K.obj M.obj).hom).f n)).mp
    simp only [Category.assoc, ← hμ, ← HomologicalComplex.comp_f, Functor.Monoidal.δ_μ,
      HomologicalComplex.id_f]
    calc (Scheme.Modules.pullback f).map (ιTensorObj K.obj M.obj p q n hpq) ≫
          𝟙 ((((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (K.obj ⊗ M.obj)).X n)
        = (Scheme.Modules.pullback f).map (ιTensorObj K.obj M.obj p q n hpq) :=
        Category.comp_id _
      _ = (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.obj.X p) (M.obj.X q) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) (K.obj.X p) (M.obj.X q)) ≫
            (Scheme.Modules.pullback f).map (ιTensorObj K.obj M.obj p q n hpq) :=
        (Category.id_comp _).symm.trans
          (congrArg (· ≫ (Scheme.Modules.pullback f).map
              (ιTensorObj K.obj M.obj p q n hpq))
            (Functor.Monoidal.δ_μ (Scheme.Modules.pullback f)
              (K.obj.X p) (M.obj.X q)).symm)
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (K.obj.X p) (M.obj.X q) ≫
            ιTensorObj (((Scheme.Modules.pullback f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)
              (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                M.obj) p q n hpq ≫
            (Functor.LaxMonoidal.μ ((Scheme.Modules.pullback f).mapHomologicalComplex
              (ComplexShape.up ℤ)) K.obj M.obj).f n := by
          rw [Category.assoc]
          exact (congrArg (fun φ => Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f)
              (K.obj.X p) (M.obj.X q) ≫ φ) hι).symm
  · rw [hgη]
    have hε : Functor.LaxMonoidal.ε
        ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)) =
        (Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso
          (Scheme.Modules.pullback f :
            SheafOfModules.{u} (ringCatSheaf Y.sheaf) ⥤
              SheafOfModules.{u} (ringCatSheaf X.sheaf))).hom := rfl
    have hu := Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso_hom_f_zero
      (c := ComplexShape.up ℤ)
      (Scheme.Modules.pullback f :
        SheafOfModules.{u} (ringCatSheaf Y.sheaf) ⥤
          SheafOfModules.{u} (ringCatSheaf X.sheaf))
    rw [← hε] at hu
    apply (cancel_epi ((Functor.LaxMonoidal.ε
      ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ))).f 0)).mp
    simp only [← Category.assoc, ← HomologicalComplex.comp_f, Functor.Monoidal.ε_η,
      HomologicalComplex.id_f, Category.id_comp,
      Functor.mapHomologicalComplex_obj_X]
    exact ((congrArg (· ≫ Functor.OplaxMonoidal.η (Scheme.Modules.pullback f)) hu).trans
      (by rw [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]; rfl)).symm

end HodgeAtoms
