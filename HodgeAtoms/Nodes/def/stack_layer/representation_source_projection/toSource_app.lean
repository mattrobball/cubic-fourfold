module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem SpaceRep.toSource_app {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a t)
    (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b) :
    R.toSource.app b x =
      Pseudofunctor.ofPresheaf.objEquiv b
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst := by
  rfl

end HodgeAtoms.Stack
