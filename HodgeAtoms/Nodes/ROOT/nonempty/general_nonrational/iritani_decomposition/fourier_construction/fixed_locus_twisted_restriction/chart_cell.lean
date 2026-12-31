module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- On a scheme chart, two prescribed projection cells lift simultaneously through a
two-Cartesian product over a scheme. -/
theorem bigJFixed_chart_cell {S U : Scheme.{u}} {P A B : StackInGroupoids.{u}}
    (x : St P ⟶ St A) (y : St P ⟶ St B)
    {a : StackInGroupoids.Hom A (schemeStack S)} {b : StackInGroupoids.Hom B (schemeStack S)}
    (xy : IsTwoCartesian x y a b)
    (f g : St (schemeStack U) ⟶ St P)
    (e : f ≫ x ≅ g ≫ x) (h : f ≫ y ≅ g ≫ y) :
    ∃ t : f ≅ g, Bicategory.whiskerRightIso t x = e ∧
      Bicategory.whiskerRightIso t y = h := by
  obtain ⟨cell, he⟩ := xy.exists_lift_isEquivalence
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u+1,u} a b x y
    cell).app ⟨op U⟩).toFunctor
  have : L.IsEquivalence := he (op U)
  let E := (StackInGroupoids.yonedaEquiv U P).functor
  let F := (StackInGroupoids.yonedaEquiv U A).functor
  let G := (StackInGroupoids.yonedaEquiv U B).functor
  have uniq (u v : (schemeStack S).toSchPseudofunctor.obj ⟨op U⟩) (a b : u ⟶ v) : a = b :=
    Subsingleton.elim (α := u.down ⟶ v.down) a b
  let m : L.obj (E.obj f) ⟶ L.obj (E.obj g) :=
    ({ fst := F.map e.hom, snd := G.map h.hom, w := uniq _ _ _ _ } :
      Limits.CategoricalPullback.Hom _ _)
  have := P.isGroupoid U
  let t := E.preimageIso (asIso (L.preimage m))
  have ht : L.map (E.map t.hom) = m := by
    simp only [t, Functor.preimageIso_hom, Functor.map_preimage, asIso_hom]
  refine ⟨t, CategoryTheory.Iso.ext (F.map_injective ?_), CategoryTheory.Iso.ext (G.map_injective ?_)⟩
  · exact congrArg Limits.CategoricalPullback.Hom.fst ht
  · exact congrArg Limits.CategoricalPullback.Hom.snd ht

end HodgeAtoms
