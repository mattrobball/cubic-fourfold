module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A morphism `π : X ⟶ ofAlgSpace M` from a stack in groupoids `X` to the stack of an algebraic
space `M` induces a bijection on geometric points if, for every algebraically closed field `K` in
universe `u`, evaluating at `Spec K` via the 2-Yoneda equivalence followed by `π` and `pt` induces
a bijection from isomorphism classes of morphisms `StackInGroupoids.ofScheme (Spec K) ⟶ X` to
`M(Spec K)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.geometric_point_bijection"]
def IsGeometricPointBijection (X : StackInGroupoids.{u}) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom X (ofAlgSpace M)) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    let Pts := StackInGroupoids.Hom (StackInGroupoids.ofScheme (Spec (.of K))) X
    letI : Category Pts := Pseudofunctor.StrongTrans.homCategory
    letI : Setoid Pts := CategoryTheory.isIsomorphicSetoid Pts
    let pointMap : Pts → M.obj.obj (op (Spec (.of K))) := fun p =>
      pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((StackInGroupoids.yonedaEquiv (Spec (.of K)) X).functor.obj p))
    have pointMap_respects : ∀ p q : Pts, p ≈ q → pointMap p = pointMap q := by
      intro p q h
      rcases h with ⟨e⟩
      exact hom_eq M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.map
        ((StackInGroupoids.yonedaEquiv (Spec (.of K)) X).functor.map e.hom))
    Function.Bijective (Quotient.lift pointMap pointMap_respects)

end HodgeAtoms.Stack
