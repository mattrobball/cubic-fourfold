module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Precomposition with a fibrewise equivalence preserves closed immersions of stacks. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion"]
theorem IsClosedImmersion.precomp_fiberwiseEquiv
    {X Y Z : StackInGroupoids.{u}} (e : StackInGroupoids.Hom X Y)
    (he : e.IsFiberwiseEquiv) (f : StackInGroupoids.Hom Y Z)
    (hf : IsClosedImmersion f) :
    IsClosedImmersion (Pseudofunctor.StrongTrans.vcomp e f) := by
  exact IsRepresentableWith.precomp_fiberwiseEquiv e he f hf

end HodgeAtoms.Stack
