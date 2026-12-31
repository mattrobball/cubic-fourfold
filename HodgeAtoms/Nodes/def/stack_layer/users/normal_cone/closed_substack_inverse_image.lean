module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_scheme_theoretic_inverse_image

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic inverse image, selected by its defining property on test schemes. -/
@[blueprint "closed_substack_inverse_image"]
def ClosedSubstack.inverseImage {X Y : StackInGroupoids.{u}}
    (W : ClosedSubstack Y) (f : StackInGroupoids.Hom X Y) : ClosedSubstack X :=
  (W.existsUnique_inverseImage f).exists.choose


end HodgeAtoms.Stack
