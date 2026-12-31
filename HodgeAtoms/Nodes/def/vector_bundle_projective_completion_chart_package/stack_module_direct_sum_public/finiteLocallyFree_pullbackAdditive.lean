module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}





/-- Pullback of finite locally free sheaves is additive. -/
instance finiteLocallyFree_pullbackAdditive {T' T : Scheme.{u}} (f : T' ⟶ T) :
    (FiniteLocallyFreeSheaf.pullback f).Additive := by
  rw [FiniteLocallyFreeSheaf.pullback_def]
  infer_instance















end HodgeAtoms.Stack
