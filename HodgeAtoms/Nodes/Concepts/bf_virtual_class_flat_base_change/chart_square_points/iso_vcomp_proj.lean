module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Associativity of vertical composition with a comparison of the second factor. -/
noncomputable def iso_vcomp_proj {A B C D : SchPseudofunctor.{u}}
    (m : A ⟶ B) (L : B ⟶ C) (f : C ⟶ D) (g : B ⟶ D) (h : A ⟶ D)
    (eL : L ≫ f ≅ g) (eA : m ≫ g ≅ h) :
    (m ≫ L) ≫ f ≅ h :=
  Bicategory.associator m L f ≪≫ Bicategory.whiskerLeftIso m eL ≪≫ eA

end HodgeAtoms.Stack
