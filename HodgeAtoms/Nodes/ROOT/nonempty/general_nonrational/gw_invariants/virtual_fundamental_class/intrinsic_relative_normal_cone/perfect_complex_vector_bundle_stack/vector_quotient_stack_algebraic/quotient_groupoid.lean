module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The hom-shrunk abelian quotient stack has groupoid fibres: hom-shrinking preserves
groupoids, the fibres of the abelian quotient stack are locally small on a site with
cofinal small covers, and quotient objects form a groupoid. -/
theorem abelianQuotientStack_shrinkHoms_isGroupoid {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [J.HasCofinalSmallCovers.{0}]
    {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    [∀ b, LocallySmall.{0} ((abelianQuotientStack J A B d).obj b)] (x : C) :
    IsGroupoid ((Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B d)).obj ⟨op x⟩) := by
  refine @shrinkHoms_isGroupoid_of_isGroupoid _ _ _
    (fun y => abelianQuotientStack_locallySmall J A B d y.as) ?_ ⟨op x⟩
  intro y
  show IsGroupoid (QuotientObject _ _ _ _)
  exact inferInstance

/-- The hom-shrunk abelian quotient stack is a stack: hom-shrinking preserves stackness,
the fibres are locally small on a site with cofinal small covers, and the abelian
quotient stack is a stack. -/
theorem abelianQuotientStack_shrinkHoms_isStack {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [J.HasCofinalSmallCovers.{0}]
    {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    [∀ b, LocallySmall.{0} ((abelianQuotientStack J A B d).obj b)] :
    (Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B d)).IsStack J := by
  refine @SmoothAmbientConeQuotient.shrinkHoms_isStack_of_isStack _ _ _ _
    (fun y => abelianQuotientStack_locallySmall J A B d y.as) ?_
  exact (abelianQuotientStack_picard J A B d).1

end HodgeAtoms.Stack
