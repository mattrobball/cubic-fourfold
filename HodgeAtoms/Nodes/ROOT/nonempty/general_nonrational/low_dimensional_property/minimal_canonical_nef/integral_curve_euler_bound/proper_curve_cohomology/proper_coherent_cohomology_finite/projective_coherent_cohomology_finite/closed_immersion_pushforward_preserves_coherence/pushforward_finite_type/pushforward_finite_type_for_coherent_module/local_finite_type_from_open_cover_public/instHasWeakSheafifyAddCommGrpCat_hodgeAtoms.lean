module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

public section

universe u v

open CategoryTheory in
instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} :=
  (plusPlusAdjunction J AddCommGrpCat.{u}).isRightAdjoint


