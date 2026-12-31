module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard






/-- Total left derived functors commute with the shift. Mathlib has this for right
derived functors only, so the isomorphism is built from the same Kan-extension
argument: both `shift ⋙ LF` and `LF ⋙ shift` are left derived functors of the
shifted underlying functor. -/
noncomputable def totalLeftDerivedShiftIso
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (F : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [F.HasLeftDerivedFunctor W]
    {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
    [W.IsCompatibleWithShift A] [F.CommShift A] [L.CommShift A] (a : A) :
    shiftFunctor D a ⋙ F.totalLeftDerived L W ≅
      F.totalLeftDerived L W ⋙ shiftFunctor H a := by
  let LF := F.totalLeftDerived L W
  let α := F.totalLeftDerivedCounit L W
  let pre : L ⋙ shiftFunctor D a ⋙ LF ⟶ shiftFunctor C a ⋙ F :=
    (Functor.associator L (shiftFunctor D a) LF).inv ≫
      Functor.whiskerRight (L.commShiftIso a).inv LF ≫
      (Functor.associator (shiftFunctor C a) L LF).hom ≫
      Functor.whiskerLeft (shiftFunctor C a) α
  let post : L ⋙ (LF ⋙ shiftFunctor H a) ⟶ F ⋙ shiftFunctor H a :=
    (Functor.associator L LF (shiftFunctor H a)).inv ≫
      Functor.whiskerRight α (shiftFunctor H a)
  haveI : (shiftFunctor D a ⋙ LF).IsLeftDerivedFunctor pre W := by
    rw [← (W.shiftLocalizerMorphism a).isLeftDerivedFunctor_iff_precomp
      L L (shiftFunctor D a) (L.commShiftIso a) pre α (Iso.refl _) (Iso.refl _)]
    infer_instance
  haveI : (LF ⋙ shiftFunctor H a).IsLeftDerivedFunctor post W := inferInstance
  exact Functor.leftDerivedNatIso (shiftFunctor D a ⋙ LF) (LF ⋙ shiftFunctor H a)
    pre post W (F.commShiftIso a)
























/- The tensor and unit comparisons are separate localization steps. -/












end HodgeAtoms
