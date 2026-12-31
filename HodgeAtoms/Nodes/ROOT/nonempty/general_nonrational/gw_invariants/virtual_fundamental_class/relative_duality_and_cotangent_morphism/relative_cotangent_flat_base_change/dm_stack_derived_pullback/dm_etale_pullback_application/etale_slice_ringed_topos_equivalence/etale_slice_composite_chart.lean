module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a stack in groupoids X, a chart (V,v) of X and an étale chart (W,q) of h_V, its composite chart in X_et has underlying space W and structure morphism v ∘ q. -/
@[blueprint "etale_slice_composite_chart"]
def sliceChartObj {X : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  ⟨Q.V, Q.v.vcomp U.v, compositionRepresentableEtale Q.v U.v Q.isEtale U.isEtale⟩

end HodgeAtoms.Stack
