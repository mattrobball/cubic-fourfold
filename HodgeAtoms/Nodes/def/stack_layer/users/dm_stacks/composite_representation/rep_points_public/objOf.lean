module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation

/-! # Points of the algebraic space representing a 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
  {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)



/-- The object of the 2-fibre product attached to a point of the representing space. -/
def SpaceRep.objOf {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) :
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)




end HodgeAtoms.Stack
