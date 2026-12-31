module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v u' v' w

section QuotientStructures

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]




end QuotientStructures

/-- A category-valued pseudofunctor with chosen symmetric monoidal fibres. -/
@[blueprint "picard_stack_diagram"]
structure PicardStackDiagram (B : Type u) [Category.{v} B] where
  diagram : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}
  monoidal : ∀ X, MonoidalCategory (diagram.obj X)
  symmetric : ∀ X, letI := monoidal X; SymmetricCategory (diagram.obj X)

namespace PicardStackDiagram









end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
