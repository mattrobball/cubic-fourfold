module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Flat morphisms of stacks, tested on étale atlases after base change by schemes

A morphism `f : X ⟶ Y` of pseudofunctors on all schemes is flat when, for every scheme `T`, every
`t : h_T ⟶ Y` and every étale surjective atlas `h_U ⟶ X ×_Y h_T` by a scheme `U`, the composite
scheme morphism `U ⟶ T` is flat. On schemes this is Mathlib's flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flatness of a possibly nonrepresentable morphism `f : X ⟶ Y` of pseudofunctors on all
schemes, tested on every étale surjective scheme atlas after every scheme base change: for every
scheme `T`, every `t : h_T ⟶ Y`, every scheme `U` and every `p : h_U ⟶ X ×_Y h_T` representable by
algebraic spaces with étale and with surjective projections, the scheme morphism `U ⟶ T`
underlying `p` followed by the second projection `X ×_Y h_T ⟶ h_T` is flat. -/
@[blueprint "def.stack_layer.users.flat_pullback.native_flat_morphism"]
def IsFlatMorphismDMStacks {X Y : SchPseudofunctor.{u}} (f : X.StrongTrans Y) : Prop :=
  ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
    IsRepresentableWith (HoldsViaSome @Etale) p →
    IsRepresentableWith (HoldsViaSome @Surjective) p →
    Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))))




end HodgeAtoms.Stack
