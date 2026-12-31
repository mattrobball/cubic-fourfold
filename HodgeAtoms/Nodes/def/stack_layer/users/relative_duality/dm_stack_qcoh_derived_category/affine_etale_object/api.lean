module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An étale chart is affine exactly when its source is the space of an affine scheme. -/
theorem isAffineEtaleObject_iff {X : SchPseudofunctor.{u}} (V : AlgebraicSpaceEtaleObject X) :
    IsAffineEtaleObject V ↔
      ∃ A : Scheme.{u}, IsAffine A ∧ Nonempty (V.V ≅ AlgSpace.ofScheme.obj A) := by
  rfl

end HodgeAtoms.Stack
