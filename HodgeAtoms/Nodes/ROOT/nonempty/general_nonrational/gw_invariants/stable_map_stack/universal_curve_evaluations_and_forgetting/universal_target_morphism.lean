module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

/-!
# The universal target morphism on the tautological curve

For a smooth projective complex variety `Y`, `n` markings and a curve class `β`, the
tautological curve `U` is the 2-fibre product of the degree-`β` forgetful morphism with the
universal-curve projection. Its object over a complex scheme `S` is a comma triple
`(ξ, (η, t), α)`: a stable map `ξ`, a marked curve with an extra section `t`, and an
isomorphism `α` of the forgotten curve of `ξ` with that marked curve.

The universal target morphism sends the triple to the `S`-point of `Y` given by
`f_ξ ∘ α⁻¹ ∘ t`, where `f_ξ` is the target map of `ξ`. The codomain is the scheme stack
`h_Y`, whose fibres are discrete, so a morphism of triples is sent to the equality of these
points.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The scheme stack of `Y`, restricted to schemes over `S = Spec(C)` and lifted to the hom
universe of the tautological curve.  On an object `T : Over S`, the over-S structure is forgotten
before taking the fibre, so the fibre is the discrete category on underlying scheme morphisms
`T.as.unop -> Y.scheme`; morphisms are not required to be S-morphisms. -/
def universalTargetCodomain (Y : SmoothProjectiveComplexVariety) :
    LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  let S := Spec (.of ℂ)
  ((Over.forget S).op.toPseudofunctor.comp
    (schemeStack Y.scheme).toSchPseudofunctor).comp catULift.{1}



end HodgeAtoms.Stack
