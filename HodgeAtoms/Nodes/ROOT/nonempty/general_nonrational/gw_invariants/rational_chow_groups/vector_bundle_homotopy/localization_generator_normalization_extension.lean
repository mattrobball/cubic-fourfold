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
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_component_integral_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_component_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_function_field_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_function_field_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Normalize the closure and restrict back to the given normalization over the open.
The two Cartesian squares identify the actual open immersions. Restriction on function
fields commutes with both normalization maps and carries the extended unit to `f`. -/
@[blueprint "localization_generator_normalization_extension"]
theorem localizationGeneratorNormalizationExtension
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (f : (substackFunctionField (Z₀.openComplement X).1 W)ˣ)
    (Wbar : IntegralClosedSubstack X)
    (hcomp : IsInverseImageComponent (Z₀.openComplement X).2 Wbar W) :
    ∃ (νbar : normalizationDatum X Wbar) (fbar : (substackFunctionField X Wbar)ˣ),
      ∃ (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
        (i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source))
        (e : substackFunctionField X Wbar ≃+* substackFunctionField (Z₀.openComplement X).1 W),
        Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left (Z₀.openComplement X).2.left
          r.left (W.W.inclusionOver (Z₀.openComplement X).1).left) ∧
        Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
          (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left) ∧
        SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar W r e.toRingHom ∧
        StackFunctionFieldPullback νbar.source ν.source νbar.sourceWhole ν.sourceWhole i
          (νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom ∧
        e (fbar : substackFunctionField X Wbar) =
          (f : substackFunctionField (Z₀.openComplement X).1 W) := by
  obtain ⟨W', hW'⟩ := localizationComponentIntegralPreimage X Z₀ W Wbar hcomp
  have hle : W.W ≤ Wbar.W.inverseImage (Z₀.openComplement X).2.left := by
    refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    exact (ClosedSubstack.mem_inverseImage_iff Wbar.W (Z₀.openComplement X).2.left T x).mpr
      (isContainedInInverseImage_apply hcomp.1 T x hx)
  have hle' : W.W ≤ W'.W := hW' ▸ hle
  have hcont' : IsContainedInInverseImage (Z₀.openComplement X).2.left Wbar.W W'.W :=
    (isContainedInInverseImage_iff _ _ _).mpr fun T x hx => by
      rw [hW'] at hx
      exact (ClosedSubstack.mem_inverseImage_iff Wbar.W (Z₀.openComplement X).2.left T x).mp hx
  have hge : W'.W ≤ W.W := hcomp.2 W' hcont' hle'
  rw [hW'] at hge
  have hEq : W.W = Wbar.W.inverseImage (Z₀.openComplement X).2.left := le_antisymm hle hge
  obtain ⟨r, hcart1⟩ := localizationComponentCartesian X Z₀ W Wbar hEq
  obtain ⟨νbar⟩ := dmStackNormalization_exists K X Wbar
  obtain ⟨i, hcart2⟩ :=
    localizationNormalizationRestrictCartesian X Z₀ W ν Wbar νbar r hcart1
  obtain ⟨e, he⟩ := localizationOpenFunctionFieldIso X Z₀ W Wbar r hcart1
  have heS := localizationNormalizationFunctionFieldPullback X Z₀ W ν Wbar νbar r i e
    hcart1 hcart2 he
  refine ⟨νbar, Units.map (e.symm.toRingHom.toMonoidHom) f, r, i, e, hcart1, hcart2, he, heS, ?_⟩
  simp

end HodgeAtoms.Stack
