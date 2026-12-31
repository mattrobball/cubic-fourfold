module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every scheme base change admits an étale surjective scheme atlas, and the composite
from each such atlas to the base scheme has pure relative dimension `n`. -/
@[blueprint "dm_stack_pure_relative_dimension"]
def IsPureRelativeDimensionDMStacks {X Y : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (n : ℕ) : Prop :=
  ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y),
    (∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p) ∧
    (∀ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
        PureRelativeDimension n
          (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))))

end HodgeAtoms.Stack
