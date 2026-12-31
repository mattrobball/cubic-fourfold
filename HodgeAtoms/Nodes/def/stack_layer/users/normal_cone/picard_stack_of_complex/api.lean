module
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api
public section

universe t w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- The Picard stack of an abelian sheaf complex is a stack. -/
theorem picardStackOfComplex_isStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    (K : HomologicalComplex (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)) :
    (picardStackOfComplex J K).IsStack J := by
  unfold picardStackOfComplex
  exact abelianQuotientStack_isStack J _ _ _

/-- Each fibre of the Picard stack of a complex is a groupoid. -/
theorem picardStackOfComplex_isGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    (K : HomologicalComplex (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)) (U : C) :
    IsGroupoid ((picardStackOfComplex J K).obj ⟨Opposite.op U⟩) := by
  unfold picardStackOfComplex
  exact abelianQuotientStack_isGroupoid J _ _ _ U

/-- An object of the Picard stack of a complex over `U` has a small type of
automorphisms when the sections over `U` of the kernel of the good-truncation
differential form a small type. -/
theorem picardStackOfComplex_small_end {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    (K : HomologicalComplex (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)) (U : C)
    [Small.{t} {a : ((goodTruncationArrow _).obj K).left.obj.obj (op U) //
      ((goodTruncationArrow _).obj K).hom.hom.app (op U) a = 0}]
    (y : (picardStackOfComplex J K).obj ⟨op U⟩) : Small.{t} (y ⟶ y) := by
  unfold picardStackOfComplex at y ⊢
  exact abelianQuotientStack_small_end J _ _ _ U y

end HodgeAtoms.Stack
