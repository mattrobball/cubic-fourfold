module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian

public section

universe u v w t

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (G : A ⥤ Sheaf J AddCommGrpCat.{w}) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

set_option quotPrecheck false in
local notation "η(" D ")" => (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app D

/-- For an exact functor to sheaves of abelian groups, the comparison of the image of the first homology of a complex with the
first homology of the image commutes with maps of complexes, on sections. -/
theorem moduleHomologyComparison_map {D D' : DerivedCategory A} (f : D ⟶ D') (W : C)
    (u : (G.obj ((DerivedCategory.homologyFunctor A 1).obj D)).obj.obj (op W)) :
    (η(D')).hom.app (op W) ((G.map ((DerivedCategory.homologyFunctor A 1).map f)).hom.app (op W) u) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map (G.mapDerivedCategory.map f)).hom.app (op W)
        ((η(D)).hom.app (op W) u) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun q => q.hom)
    ((G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.naturality f)) (op W)) u

/-- For an exact functor to sheaves of abelian groups, the comparison of the image of the first homology of a complex with the
first homology of the image commutes with restriction of sections. -/
theorem moduleHomologyComparison_restrict (D : DerivedCategory A) {W W' : C} (g : W' ⟶ W)
    (u : (G.obj ((DerivedCategory.homologyFunctor A 1).obj D)).obj.obj (op W)) :
    (η(D)).hom.app (op W') ((G.obj ((DerivedCategory.homologyFunctor A 1).obj D)).obj.map g.op u) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (G.mapDerivedCategory.obj D)).obj.map g.op
        ((η(D)).hom.app (op W) u) :=
  ConcreteCategory.congr_hom ((η(D)).hom.naturality g.op) u

end HodgeAtoms.Stack
