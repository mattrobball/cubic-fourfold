module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Characterization of an étale morphism of algebraic spaces as representability of the induced
morphism of stacks with projections étale on an étale presentation. -/
theorem isEtaleSpaceHom_iff {V' V : AlgSpace.{u}} (φ : V' ⟶ V) :
    IsEtaleSpaceHom φ ↔
      IsRepresentableWith (HoldsViaSome @Etale)
        (show StackInGroupoids.Hom (ofAlgSpace V') (ofAlgSpace V) from
          CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) := by
  rfl

end HodgeAtoms.Stack
