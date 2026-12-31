module
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.quotientObject_small_end
public section
universe t u v w
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
/-- Every fibre of an abelian quotient stack is a groupoid. -/
theorem abelianQuotientStack_isGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C) :
    IsGroupoid ((abelianQuotientStack J A B d).obj ⟨op U⟩) := by
  unfold abelianQuotientStack
  change IsGroupoid (sliceQuotientObjects J A B d U)
  infer_instance
/-- An object of the fibre of `[B/A]` over `U` has a small type of endomorphisms when
the sections over `U` of the kernel of `d` form a small type. -/
theorem abelianQuotientStack_small_end {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    [Small.{t} {a : A.obj.obj (op U) // d.hom.app (op U) a = 0}]
    (y : (abelianQuotientStack J A B d).obj ⟨op U⟩) : Small.{t} (y ⟶ y) := by
  unfold abelianQuotientStack at y ⊢
  exact quotientObject_small_end J A B d U y
end HodgeAtoms.Stack
