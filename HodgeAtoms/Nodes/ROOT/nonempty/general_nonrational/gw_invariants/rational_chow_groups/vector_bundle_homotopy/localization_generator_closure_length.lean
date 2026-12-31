module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.smooth_flat_pullback_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic-length step of the localization lift generator: along the open complement
inclusion, the inverse image of the closure `W̄` of `W` is `W` itself, scheme-theoretically,
so its generic flat-pullback length is `1`. -/
@[blueprint "localization_generator_closure_length"]
theorem localizationGeneratorClosureLength
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1) (Wbar : IntegralClosedSubstack X)
    (hcomp : IsInverseImageComponent (Z₀.openComplement X).2 Wbar W) :
    HasFlatPullbackLength (Z₀.openComplement X).2 Wbar W 1 := by
  refine hasFlatPullbackLength_one_of_smooth (Z₀.openComplement X).2 ?_ Wbar W hcomp
  have hj := (representableOpenImmersion_iff _).mp
    (chowLocalizationOpenComplementRepresentable X Z₀)
  obtain ⟨hU, hX, hbase⟩ := (isRepresentableWith_iff _).mp hj
  refine (isRepresentableWith_iff _).mpr ⟨hU, hX, ?_⟩
  intro T t
  obtain ⟨R, U, e, hopen⟩ := hbase T t
  refine ⟨R, (holdsViaSome_iff_exists _).mpr
    ⟨⟨U, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
  haveI : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hopen
  exact inferInstanceAs (Smooth (yoneda.preimage (e.inv ≫ R.toBase)))

end HodgeAtoms.Stack
