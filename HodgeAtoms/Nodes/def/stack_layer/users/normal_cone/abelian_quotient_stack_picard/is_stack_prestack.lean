module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_prestack_separated
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_prestack_glued
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The quotient pseudofunctor `[B/A]` is a prestack: morphisms between quotient objects
descend uniquely along covering sieves. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.prestack"]
theorem abelianQuotientStack_isPrestack : (abelianQuotientStack J A B d).IsPrestack J := by
  refine ⟨fun {S} M N => ?_⟩
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR s hs
  obtain ⟨t, ht⟩ := abelianQuotientStack_presheafHom_glued J A B d M N R hR s hs
  exact ⟨t, ht, fun y hy =>
    abelianQuotientStack_presheafHom_isSeparated J A B d M N R hR s y t hy ht⟩

end HodgeAtoms.Stack
