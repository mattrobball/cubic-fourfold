module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf

/-! # Points of the algebraic space representing a 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
  {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)

include R in
/-- The fibres of a 2-fibre product represented by an algebraic space have at most one morphism
between any two objects. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.rep_points"]
theorem SpaceRep.subsingleton_hom (b : Scheme.{u}ᵒᵖ)
    (c d : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Subsingleton (c ⟶ d) := by
  have := R.isEquivalence b
  refine ⟨fun p q => (R.equiv b).inv.map_injective ?_⟩
  exact Discrete.hom_eq



theorem SpaceRep.pointOf_objOf {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) :
    R.pointOf (R.objOf x) = x := by
  have := R.isEquivalence b
  exact (hom_eq R.space (T := b.unop)
    ((R.equiv b).asEquivalence.unitIso.app
      (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).inv)



end HodgeAtoms.Stack
