module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_transport_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.normalization_stack_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restricting a normalization `ν̄` of the closure `W̄` to the open component `W` gives a
normalization of `W`; by uniqueness of normalizations it is identified with the given `ν`. The
resulting map `i` from the source of `ν` to the whole source of `ν̄` makes the square exhibiting
the source of `ν` as the fibre product of the source of `ν̄` with `W` over `W̄` 2-Cartesian. -/
@[blueprint "localization_normalization_restrict_cartesian"]
theorem localizationNormalizationRestrictCartesian
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    ∃ i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source),
      Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
        (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left) := by
  obtain ⟨ν', π, hcart'⟩ :=
    localizationNormalizationRestrictDatum X Z₀ W Wbar νbar r hcart
  obtain ⟨Φ, Ψ, hΦΨ, hΨΦ, hΦν, -⟩ :=
    normalization_stack_equiv (Z₀.openComplement X).1 W ν ν'
  obtain ⟨i, -, hcart⟩ := localizationNormalizationTransportCartesian X Z₀ W ν Wbar νbar r ν' π hcart'
    Φ Ψ hΦΨ hΨΦ hΦν
  exact ⟨i, hcart⟩

end HodgeAtoms.Stack
