module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.LinearAlgebra.ExteriorPower.DerivedSquare
public import Mathlib.Algebra.Homology.Additive

public section

open CategoryTheory CategoryTheory.Limits

universe uA uA' uB uB' vA vA' vB vB'

namespace HodgeAtoms.Stack

/-- If an additive functor `F` commutes with an exact functor `E'` up to a natural isomorphism,
the exact functor applied to the homology of `F` is the homology of the other side of the
square. Exactness of `E'` is the hypothesis that it preserves homology. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_square_homology"]
noncomputable def sliceSquare_homologyIso
    {A : Type uA} [Category.{vA} A] [Abelian A]
    {A' : Type uA'} [Category.{vA'} A'] [Abelian A']
    {B : Type uB} [Category.{vB} B] [Abelian B]
    {B' : Type uB'} [Category.{vB'} B'] [Abelian B']
    (F : A ⥤ B) [F.Additive] (F' : A' ⥤ B') [F'.Additive]
    (E : A ⥤ A') [E.Additive] (E' : B ⥤ B') [E'.Additive] [E'.PreservesHomology]
    (c : F ⋙ E' ≅ E ⋙ F')
    (I : CochainComplex A ℤ) (i : ℤ) :
    E'.obj (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i) ≅
      (((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).homology i) := by
  let cpx :
      ((E'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≅
      ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).app I ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ F'))
        (ComplexShape.up ℤ)).symm.app I
  exact ((Stacks.HomologicalComplex.mapHomologyIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) E' i).symm ≪≫
    (HomologicalComplex.homologyFunctor B' (ComplexShape.up ℤ) i).mapIso cpx

end HodgeAtoms.Stack
