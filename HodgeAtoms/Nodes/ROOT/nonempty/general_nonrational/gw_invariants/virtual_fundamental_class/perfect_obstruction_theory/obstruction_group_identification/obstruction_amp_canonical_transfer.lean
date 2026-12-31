module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u in
/-- For a Deligne--Mumford stack, amplitude read through the canonical transfer of
`universalStableMapIndexBounds` (the universe change composed with the inverse of
`structureSheafDerivedModuleEquivalence`) agrees with amplitude read through
`etaleDerivedModuleEquivalence`: both functors are the canonical identification of
the two derived module categories, so an étale-local perfect presentation in degrees
`[a, b]` for one reading gives one for the other. -/
@[blueprint "obstruction_amp_canonical_transfer"]
theorem obstructionAmpCanonicalTransfer (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X) (E0 : Der[X]) (a b : ℤ)
    (h : let comparison := structureSheafDerivedModuleEquivalence X hX
      let changeRings := comparison.choose_spec.choose_spec.choose
      let smallQ : CochainComplex (DifferentialStackModules X) ℤ ⥤
          DerivedCategory.{u + 1} (DifferentialStackModules X) := DerivedCategory.Q
      let largeQ : CochainComplex (DifferentialStackModules X) ℤ ⥤
          @DerivedCategory.{u + 2} (DifferentialStackModules X) _ _
            (HasDerivedCategory.standard _) :=
        @DerivedCategory.Q (DifferentialStackModules X) _ _
          (HasDerivedCategory.standard _)
      let changeUniverse := Localization.uniq smallQ largeQ
        (HomologicalComplex.quasiIso (DifferentialStackModules X) (ComplexShape.up ℤ))
      let transfer := changeUniverse.functor ⋙ changeRings.inverse
      etaleLocalPerfectPresentation X.toSchPseudofunctor (transfer.obj E0) a b) :
    etaleLocalPerfectPresentation X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence X hX).inverse.obj E0) a b := by
  rw [etaleDerivedModuleEquivalence_inverse]
  exact h

/-- The `[0, 1]` case of `obstructionAmpCanonicalTransfer`, stated with
`perfectAmplitudeZeroOne` on both sides. -/
@[blueprint "obstruction_amp_canonical_transfer_zero_one"]
theorem obstructionAmpCanonicalTransferZeroOne (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hX : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (E0 : Der[(stableMapDMRealization Y n β).X])
    (h : let X := (stableMapDMRealization Y n β).X
      let comparison := structureSheafDerivedModuleEquivalence X hX
      let changeRings := comparison.choose_spec.choose_spec.choose
      let smallQ : CochainComplex (DifferentialStackModules X) ℤ ⥤
          DerivedCategory.{1} (DifferentialStackModules X) := DerivedCategory.Q
      let largeQ : CochainComplex (DifferentialStackModules X) ℤ ⥤
          @DerivedCategory.{2} (DifferentialStackModules X) _ _
            (HasDerivedCategory.standard _) :=
        @DerivedCategory.Q (DifferentialStackModules X) _ _
          (HasDerivedCategory.standard _)
      let changeUniverse := Localization.uniq smallQ largeQ
        (HomologicalComplex.quasiIso (DifferentialStackModules X) (ComplexShape.up ℤ))
      let transfer := changeUniverse.functor ⋙ changeRings.inverse
      perfectAmplitudeZeroOne X.toSchPseudofunctor (transfer.obj E0)) :
    perfectAmplitudeZeroOne (stableMapDMRealization Y n β).X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence (stableMapDMRealization Y n β).X hX).inverse.obj E0) := by
  apply (perfectAmplitudeZeroOne_iff _ _).mpr
  exact obstructionAmpCanonicalTransfer _ hX E0 0 1 ((perfectAmplitudeZeroOne_iff _ _).mp h)

end HodgeAtoms.Stack
