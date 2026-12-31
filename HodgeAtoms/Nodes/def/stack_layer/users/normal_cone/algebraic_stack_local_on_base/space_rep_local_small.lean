module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representation of a 2-fibre product by an algebraic space has u-small sets of
isomorphism classes in its fibres. -/
@[blueprint "space_rep_local_small"]
theorem space_rep_local_small {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep f t) (b : Scheme.{u}ᵒᵖ) :
    Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  classical
  let π : Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) →
      R.space.obj b :=
    Quotient.lift (fun c => R.pointOf c)
      (fun c d h => (R.pointOf_eq_iff).2 ⟨Classical.choice (show Nonempty (c ≅ d) from h)⟩)
  exact small_of_surjective (f := fun x : R.space.obj b =>
    Quotient.mk _ (R.objOf x)) (fun q => by
    obtain ⟨a', rfl⟩ := Quotient.exists_rep q
    exact ⟨R.pointOf a', Quotient.sound ((R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf a')))⟩)

end HodgeAtoms.Stack
