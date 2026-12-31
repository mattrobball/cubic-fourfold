module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

/-! # Points of the algebraic space representing a 2-fibre product -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
  {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)






/-- The point of a restricted object is the restriction of the point. -/
theorem SpaceRep.pointOf_restrict {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c) = R.space.map v (R.pointOf c) := by
  obtain ⟨e⟩ := (R.pointOf_eq_iff (c := c) (d := R.objOf (R.pointOf c))).1
    (R.pointOf_objOf _).symm
  have e₂ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c ≅ R.objOf (R.space.map v (R.pointOf c)) :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).mapIso e ≪≫
      ((R.naturality v).app
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨R.pointOf c⟩⟩)).symm
  rw [(R.pointOf_eq_iff).2 ⟨e₂⟩, R.pointOf_objOf]

end HodgeAtoms.Stack
