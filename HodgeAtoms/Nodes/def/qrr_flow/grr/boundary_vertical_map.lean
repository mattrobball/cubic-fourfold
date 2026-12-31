module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Basic.Complex.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "inc(" X "," T ")" =>
  Pseudofunctor.CoGrothendieck.ι (StackOver.X X).toSchPseudofunctor T

/-- The functor induced by a morphism of stacks over `Spec ℂ` commutes with the
fibre inclusions on morphisms. -/
theorem qrrFamilyVerticalMap {U X : StackOver B₀} (p : StackOver.Hom U X)
    (T : Scheme.{0}) {x y : U.X.toSchPseudofunctor.obj ⟨op T⟩} (h : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map p.left).map (inc(U,T).map h) =
      inc(X,T).map ((p.left.app ⟨op T⟩).toFunctor.map h) :=
  Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p.left T h

end HodgeAtoms
