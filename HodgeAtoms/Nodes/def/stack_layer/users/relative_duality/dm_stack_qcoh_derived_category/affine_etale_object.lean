module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Affine objects of the small étale site

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An object `(V, v)` of `X_et` is affine when the algebraic space `V` is isomorphic to (the
algebraic space of) an affine scheme. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object"]
def IsAffineEtaleObject {X : SchPseudofunctor.{u}} (U : AlgebraicSpaceEtaleObject X) : Prop :=
  ∃ A : Scheme.{u}, IsAffine A ∧ Nonempty (U.V ≅ AlgSpace.ofScheme.obj A)

end HodgeAtoms.Stack
