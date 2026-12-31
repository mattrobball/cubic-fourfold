module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.Deformation.AlgebraExtension.BaseRestriction
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonChangeOfBase

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Deformation (AlgebraExtension)

namespace HodgeAtoms.Stack

universe u

/-- For a tower of sheaves of commutative rings `A₀ ⟶ A ⟶ B`, the class of an extension of
`A`-algebras read over `A₀` is the pullback of its class through the canonical comparison
from the cotangent complex to the naive cotangent complex, and this comparison commutes with
the tower change-of-base map on cotangent complexes. -/
public theorem affineObstruction_tower_class
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B)
    [hd : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (M : SheafOfModules.{u} (ringCatSheaf B)) {A₀ : Sheaf J CommRingCat.{u}}
    (g : A₀ ⟶ A) (P : AlgebraExtension φ M) :
    letI : HasDerivedCategory.{u}
        (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
    letI : HasDerivedCategory.{u}
        (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J B) := hd
    DerivedCategory.Q.map
        (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J (g ≫ φ)) ≫
      (P.restrictAlong g).extClass =
    DerivedCategory.Q.map
        (Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u, u, u} J g φ) ≫
      DerivedCategory.Q.map
        (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J φ) ≫
      P.extClass := by
  letI : HasDerivedCategory.{u}
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
  letI : HasDerivedCategory.{u}
      (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J B) := hd
  rw [AlgebraExtension.extClass_restrictAlong (g := g) (a := φ) (P := P)]
  rw [← Category.assoc, ← Functor.map_comp,
    ← Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase_comp_canonicalNaiveComparison
      (J := J) (A := A₀) (B := A) (D := B) (g := g) (h := φ),
    Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
