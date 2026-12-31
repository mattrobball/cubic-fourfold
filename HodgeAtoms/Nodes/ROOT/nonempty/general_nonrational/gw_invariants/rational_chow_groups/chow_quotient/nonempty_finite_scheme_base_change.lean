module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import TauCeti.CategoryTheory.EquivalenceRelation

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nonempty scheme over a field remains nonempty after base change to a field spectrum. -/
@[blueprint "nonempty_finite_scheme_base_change"]
theorem nonempty_finite_scheme_base_change
    {F : Type u} [Field F] {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F)) {T : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of F)) (hne : Nonempty T) :
    Nonempty (CategoryTheory.Limits.pullback (C := Scheme.{u}) f s) := by
  classical
  have hspecL := HodgeAtoms.Stack.isSpecOfField_subsingleton hL
  have hspecF : IsSpecOfField (Spec (CommRingCat.of F)) :=
    ⟨CommRingCat.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩
  have hspecF' := HodgeAtoms.Stack.isSpecOfField_subsingleton hspecF
  have hs : Surjective s := by
    refine ⟨?_⟩
    intro y
    obtain ⟨x⟩ := hspecL.2
    exact ⟨x, hspecF'.1.elim _ _⟩
  have hpb : IsPullback (CategoryTheory.Limits.pullback.snd (C := Scheme.{u}) f s)
      (CategoryTheory.Limits.pullback.fst (C := Scheme.{u}) f s) s f := by
    exact (IsPullback.of_hasPullback f s).flip
  let P : MorphismProperty Scheme.{u} := @Surjective
  have hstable : P.IsStableUnderBaseChange := inferInstance
  have hfst : Surjective (CategoryTheory.Limits.pullback.fst (C := Scheme.{u}) f s) :=
    hstable.of_isPullback hpb hs
  obtain ⟨x⟩ := hne
  obtain ⟨y, _⟩ := hfst.surj x
  exact ⟨y⟩

end HodgeAtoms.Stack
