module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- On the slice of the small étale site over any object, sheafification of abelian groups
inverts exactly the locally bijective morphisms. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.slice_w_equals_locally_bijective"]
theorem slice_w_equals_locally_bijective (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) :
    ((etaleTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  @Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1}
    (Over U) _ ((etaleTopology X).over U) inferInstance

end HodgeAtoms.Stack
