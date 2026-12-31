module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem SpaceRep.toBase_app {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b) :
    R.toBase.app b x =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b (R.objOf x).snd := by
  rfl

end HodgeAtoms.Stack
