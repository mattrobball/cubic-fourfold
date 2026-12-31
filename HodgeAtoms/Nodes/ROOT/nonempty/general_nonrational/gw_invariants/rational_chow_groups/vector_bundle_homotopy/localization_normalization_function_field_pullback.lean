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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_coarse_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_from_common_chart

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transporting the open function-field isomorphism `e` by the two normalization field
isomorphisms gives the pullback of rational functions along `i`. Both normalization
isomorphisms are themselves pullbacks over their birational opens, and on the common dense open
where the normalization maps are equivalences the three chart descriptions agree. -/
@[blueprint "localization_normalization_function_field_pullback"]
theorem localizationNormalizationFunctionFieldPullback
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source))
    (e : substackFunctionField X Wbar ≃+* substackFunctionField (Z₀.openComplement X).1 W)
    (hcart1 : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left))
    (hcart2 : Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
      (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left))
    (he : SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar W r e.toRingHom) :
    StackFunctionFieldPullback νbar.source ν.source νbar.sourceWhole ν.sourceWhole i
      (νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom := by
  obtain ⟨c, hc⟩ := localizationNormalizationCoarseMap (Z₀.openComplement X).1 W ν X Wbar νbar i
  obtain ⟨Ω, hΩ, α, β, hα, hβ, hαβ, hFM⟩ :=
    localizationNormalizationCommonChart X Z₀ W ν Wbar νbar r i e hcart1 hcart2 he c hc
  haveI : IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  haveI : IsIntegral (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νbar.source νbar.sourceWhole).2.2
  haveI : IsIntegral Ω := hΩ
  haveI : IsDominant α := hα
  haveI : IsDominant β := hβ
  exact localizationNormalizationFromCommonChart ν.source νbar.source
    ν.sourceWhole νbar.sourceWhole ν.source_is_whole νbar.source_is_whole i
    (νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom c hc Ω α β hαβ hFM

end HodgeAtoms.Stack
