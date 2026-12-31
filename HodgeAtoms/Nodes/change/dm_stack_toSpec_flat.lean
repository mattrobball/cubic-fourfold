module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import Mathlib.RingTheory.KrullDimension.Zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

/-- The structure map of a Deligne–Mumford stack over a field to the spectrum of the field is
flat: over a field every scheme atlas is flat over the field, so the flatness criterion on
atlases applies. -/
@[blueprint "HodgeAtoms.Stack.dmStack_toSpec_flat"]
theorem dmStack_toSpec_flat {K : Type u} [Field K] (W : StackOver (Spec (CommRingCat.of K)))
    (hW : HodgeAtoms.IsDeligneMumford W.X) :
    IsFlatMorphismDMStacks W.toBase := by
  obtain ⟨U, p, hpE, hpS⟩ := hW.exists_etale_atlas
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    Ring.KrullDimLE.subsingleton_primeSpectrum _
  exact isFlatMorphismDMStacks_of_atlas W.toBase p hpE hpS (by infer_instance)

end HodgeAtoms.Stack
