module

import all HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flatness of a stack morphism implies flatness of the scheme projection
from any étale surjective test atlas after a scheme base change. -/
theorem IsFlatMorphismDMStacks.flat_of_test_atlas
    {X Y : SchPseudofunctor.{u}} {f : X.StrongTrans Y} (hf : IsFlatMorphismDMStacks f)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) := by
  exact hf T t U p hpE hpS

end HodgeAtoms.Stack
