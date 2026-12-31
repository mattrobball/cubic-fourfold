module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map_rep

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem spaceRep_test_of_faithful {M B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom M B) (hm : IsAlgebraicStack M) (hb : IsAlgebraicStack B)
    (faith : ∀ T : Scheme.{u}, (f.app ⟨op T⟩).toFunctor.Faithful)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) B) :
    Nonempty (SpaceRep f t) := by
  apply spaceRep_of_thin_algebraic f hm hb t
  rintro ⟨X⟩ c d
  have := faith X
  refine ⟨fun a b => ?_⟩
  have h : a.snd = b.snd := by
    let x : ULift.{u+1} (Discrete (X ⟶ T)) := c.snd
    let y : ULift.{u+1} (Discrete (X ⟶ T)) := d.snd
    exact Subsingleton.elim (α := x.down ⟶ y.down) _ _
  apply CategoricalPullback.hom_ext _ h
  apply (f.app ⟨op X⟩).toFunctor.map_injective
  apply (cancel_mono d.iso.hom).mp
  rw [a.w, b.w, h]

end HodgeAtoms.Stack
