module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.comp.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Y(" X ")" => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{0}} {G : Grp (Over S)}

/-- Canonical recovery is natural on a strictly commuting action square: if the square
formed by `p`, `r`, `q` and the underlying map of `a` commutes, and recovery at `p`
followed by the map induced by `a` equals recovery at the composite, then recovery at
`p` followed by `a` also equals the recovery at `q` precomposed with `r`. -/
theorem strictRecoverySquare {Z X : FppfSliceStack S}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (a : D.action ⟶ A.action)
    {W V : StackInGroupoids.{0}} (p : StackInGroupoids.Hom W (Y(Z)).X)
    (q : StackInGroupoids.Hom V (Y(X)).X)
    (r : StackInGroupoids.Hom W V)
    (hs : p.vcomp (coherentActionUnderlyingMap G Z D X A a).left = r.vcomp q)
    (he : coherentActionRecoveryFunctor D Z.property.1
      (Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison Z.val) ⋙
      Pseudofunctor.Grothendieck.map a =
      coherentActionRecoveryFunctor A X.property.1
      (Pseudofunctor.CoGrothendieck.map (p.vcomp
        (coherentActionUnderlyingMap G Z D X A a).left) ⋙ sliceExtensionTotalComparison X.val)) :
    coherentActionRecoveryFunctor D Z.property.1
      (Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison Z.val) ⋙
      Pseudofunctor.Grothendieck.map a =
      (Pseudofunctor.CoGrothendieck.map r).op ⋙ coherentActionRecoveryFunctor A X.property.1
      (Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison X.val) := by
  have hmap : Pseudofunctor.CoGrothendieck.map (r.vcomp q) =
      Pseudofunctor.CoGrothendieck.map r ⋙ Pseudofunctor.CoGrothendieck.map q :=
    Pseudofunctor.CoGrothendieck.map_comp_eq r q
  rw [he, hs, hmap, Functor.assoc]
  exact coherentActionRecoveryFunctor_comp A X.property.1
    (Pseudofunctor.CoGrothendieck.map r)
    (Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison X.val)

end HodgeAtoms
