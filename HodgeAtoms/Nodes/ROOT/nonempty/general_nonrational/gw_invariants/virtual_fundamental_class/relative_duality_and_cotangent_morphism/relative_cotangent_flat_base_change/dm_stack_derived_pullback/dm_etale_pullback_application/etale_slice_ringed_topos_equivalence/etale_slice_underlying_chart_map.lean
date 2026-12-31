module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- Given an algebraic space V and an object (W,q) of the small étale site of the discrete stack h_V, define the underlying morphism of algebraic spaces W → V by taking the point of V(T) underlying q_T(x) for each point x of W(T). The naturality isomorphisms of q give naturality of this morphism of presheaves of sets. -/
@[blueprint "etale_slice_underlying_chart_map"]
def sliceMap {V : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor) : Q.V ⟶ V :=
  ⟨{ app := fun T => ↾(fun x => pt V.obj (T := T.unop)
        ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))))
     naturality := fun T T' f => by
       ext x
       exact hom_eq V.obj (T := T'.unop)
         ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) }⟩

end HodgeAtoms.Stack
