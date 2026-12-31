module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

universe u

namespace HodgeAtoms.Stack

/-- The product map of an equivariant morphism does not depend on the two actions: two
equivariance structures on the same morphism, for any actions on source and target, have the
same map of action products. -/
theorem bigJFixed_onProduct_eq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X Y : StackInGroupoids.{u}}
    {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
    {toBaseY : StackInGroupoids.Hom Y (schemeStack S)}
    {f : StackInGroupoids.Hom X Y}
    {a a' : DmStackGroupAction (S := S) (G := G) X toBaseX}
    {s s' : DmStackGroupAction (S := S) (G := G) Y toBaseY}
    (p : EquivariantDmStackMorphism X Y toBaseX toBaseY f a s)
    (p' : EquivariantDmStackMorphism X Y toBaseX toBaseY f a' s') :
    p.onProduct = p'.onProduct :=
  equivariantLinearization_hbq_action_product_hom_ext
    (p.onProduct_fst.trans p'.onProduct_fst.symm)
    (p.onProduct_snd.trans p'.onProduct_snd.symm)

end HodgeAtoms.Stack
