module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_total_space_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_representable_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_zero_section_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_flat_pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The projection of a total space with zero section has the expected stack and morphism
properties over a separated finite-type Deligne–Mumford base. -/
@[blueprint "bundle_geometry_projection_properties"]
theorem bundleGeometry_projectionProperties (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver B := bundleTotalSpace hX.1 bundle
    let π : StackOver.Hom V X := bundleProj hX.1 bundle
    ∃ hV : IsDeligneMumford V.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V,
      IsRepresentableWith
        (fun _ _ q => MorphismProperty.presheaf @IsAffineHom q) bundle.proj ∧
      IsRepresentableWith (HoldsViaSome @Smooth) bundle.proj ∧
      IsRepresentableWith (HoldsViaSome @Surjective) bundle.proj ∧
      IsClosedImmersion bundle.zero ∧
      IsFlatMorphismDMStacks π.left ∧ IsPureRelativeDimensionDMStacks π.left r := by
  have hV := bundleTotalSpace_stackProperties X hX r E bundle
  have hAff := bundleProjection_representableAffine X hX r E bundle
  have hSmooth := bundleProjection_smooth X hX r E bundle
  have hSurj := bundleProjection_surjective X.X hX.1 r E bundle
  have hZero := bundleZeroSection_closedImmersion X hX r E bundle
  obtain ⟨hFlat, hPure⟩ := bundleProjection_flatPureRelativeDimension X hX r E bundle
  refine ⟨hV, hAff, hSmooth, hSurj, hZero, hFlat, hPure⟩

end HodgeAtoms.Stack
