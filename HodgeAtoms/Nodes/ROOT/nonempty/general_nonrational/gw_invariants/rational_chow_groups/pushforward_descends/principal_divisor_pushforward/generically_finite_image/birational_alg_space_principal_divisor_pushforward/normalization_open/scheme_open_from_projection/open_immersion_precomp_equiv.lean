module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Precomposing a representable open immersion with a fibrewise equivalence gives a
representable open immersion. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.open_immersion_precomp_equiv"]
theorem representableOpenImmersion_vcomp_of_isFiberwiseEquiv {A V Y : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom A V) (hk : k.IsFiberwiseEquiv)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j) :
    representableOpenImmersion Y.toSchPseudofunctor A.toSchPseudofunctor (k.vcomp j) := by
  refine (representableOpenImmersion_iff (k.vcomp j)).mpr ?_
  exact IsRepresentableWith.precomp_fiberwiseEquiv k hk j
    ((representableOpenImmersion_iff j).mp hj)

end HodgeAtoms.Stack
