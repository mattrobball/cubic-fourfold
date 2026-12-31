module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section Helpers

open Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory



/-- The composite of two étale morphisms of algebraic spaces is étale. -/
theorem isEtaleSpaceHom_comp {A B C : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (ha : IsEtaleSpaceHom a) (hb : IsEtaleSpaceHom b) : IsEtaleSpaceHom (a ≫ b) := by
  refine isEtaleSpaceHom_of_isPullback _ fun T t => ?_
  rw [isEtaleSpaceHom_iff] at ha hb
  obtain ⟨R, hR⟩ := (compositionRepresentableEtale _ _ ha hb).2.2 T
    (HodgeAtoms.Stack.ofPresheafHom t)
  obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
    (m := (HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp
      (HodgeAtoms.Stack.ofPresheafHom b.hom)) R
  exact ⟨R.space, R.isAlgebraicSpace, k, R.toBase, hk, hR⟩





end Helpers


end HodgeAtoms.Stack
