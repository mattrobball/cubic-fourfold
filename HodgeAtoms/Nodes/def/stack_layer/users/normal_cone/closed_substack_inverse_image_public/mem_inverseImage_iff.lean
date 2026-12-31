module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


theorem ClosedSubstack.mem_inverseImage_iff {X Y : StackInGroupoids.{u}}
    (W : ClosedSubstack Y) (f : StackInGroupoids.Hom X Y)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj T) :
    (W.inverseImage f).objects.prop T x ↔ W.objects.prop T ((f.app T).toFunctor.obj x) :=
  (W.existsUnique_inverseImage f).exists.choose_spec T x

end HodgeAtoms.Stack
