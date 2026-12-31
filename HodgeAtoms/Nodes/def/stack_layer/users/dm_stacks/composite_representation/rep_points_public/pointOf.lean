module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

/-! # Points of the algebraic space representing a 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
  {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)


/-- The point of the representing space attached to an object of the 2-fibre product. -/
def SpaceRep.pointOf {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) : R.space.obj b :=
  have := R.isEquivalence b
  pt R.space (T := b.unop) ((R.equiv b).inv.obj c)





end HodgeAtoms.Stack
