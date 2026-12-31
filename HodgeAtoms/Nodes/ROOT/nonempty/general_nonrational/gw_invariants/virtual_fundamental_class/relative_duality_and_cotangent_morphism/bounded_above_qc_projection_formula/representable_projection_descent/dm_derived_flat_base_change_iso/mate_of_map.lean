module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Adjunction.BaseChangeSquare

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc : A ⥤ B'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

theorem isIso_mate_of_baseChangeMap (K : B)
    (h : IsIso (Stacks.CategoryTheory.BaseChange.map adjf adjf' eg ef K)) :
    IsIso ((mateEquiv adjf adjf' (eg.hom ≫ ef.inv)).app K) := h

end HodgeAtoms.SchemeEtaleZariski
