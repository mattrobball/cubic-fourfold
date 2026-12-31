module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.geometric_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_finite_locally_free_zariski

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- On a scheme chart use the descent system for that chart's own family.
The geometric hypotheses on the projection pass across the Cartesian square. -/
theorem nodalChart_single_trace_isIso
    {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S)
    (s : StackInGroupoids.Hom S (schemeStack (Spec (CommRingCat.of ℂ))))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hproper : IsProperStack f)
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem (@tr))
    (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (U : NodalSchemeChart f)
    (hc : hasAffineNodalSchemeCharts (schemeStackMap U.family)) :
    let D := (system.descent (schemeStackMap U.family) (DM[U.curve]) (DM[U.base]) hc).data
    IsIso (etaleNodalTraceDuality (schemeStackMap U.family) (DM[U.curve]) (DM[U.base])
      ((L(E[U.toCurve,hX,DM[U.curve]])).obj ((Single[X]).obj V))
      ((Shift[schemeStack U.curve]).obj D.line) D.trace) := by
  intro D
  have hsq : IsTwoCartesian U.toCurve (schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  have hs := isTwoCartesian_swap hsq
  have hp : IsProperStack (schemeStackMap U.family) :=
    (IsProperStack.iff_representable _).mpr
      (isRepresentableWith_fst_of_isTwoCartesian hs ((IsProperStack.iff_representable _).mp hproper))
  have hm : ∀ (T : Scheme.{0}) (a : StackInGroupoids.Hom (schemeStack T) (schemeStack U.base)),
      ∃ (R : SpaceRep (schemeStackMap U.family) a) (Z : Scheme.{0}),
        Nonempty (R.space ≅ yoneda.obj Z) := by
    intro T a
    obtain ⟨φ, rfl, -⟩ := schemeStackHom_representation a
    obtain ⟨R, e, _⟩ := spaceRep_schemePullback U.family φ
    exact ⟨R, _, ⟨e.symm⟩⟩
  have : CompactSpace U.base := U.baseCompact
  have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  have : PrestableFamily U.family := U.prestable
  have : CompactSpace U.curve :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  let W := (modulePullback (Ring[X]) (Ring[schemeStack U.curve])
    E[U.toCurve,hX,DM[U.curve]]).obj V
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack U.curve]) W :=
    etalePullback_isFiniteLocallyFree hX V hV U.curve U.toCurve
  have hcmp := singlePullbackIsIsoOfFiniteLocallyFree (Ring[X])
    (Ring[schemeStack U.curve]) E[U.toCurve,hX,DM[U.curve]] V hV
  refine etaleNodalTraceDuality_isIso_of_iso (schemeStackMap U.family) (DM[U.curve])
    (DM[U.base]) (asIso (ringedToposSinglePullbackComparison E[U.toCurve,hX,DM[U.curve]] 0 V))
    ((Shift[schemeStack U.curve]).obj D.line) D.trace ?_
  obtain ⟨_, _, _, _, _, _, _, _, hδ, _⟩ :=
    representableNodalDualityDescentCore (schemeStackMap U.family) (U.toBase.vcomp s)
      (DM[U.curve]) (DM[U.base]) schemeStackPointsCompactAux schemeStackPointsCompactAux
      schemeStackHasQuasiCompactAndQuasiSeparatedDiagonal
      schemeStackHasQuasiCompactAndQuasiSeparatedDiagonal hp
      (isRepresentableWith_fst_of_isTwoCartesian hs hflat)
      (isRepresentableWith_fst_of_isTwoCartesian hs hfp) hm
      (hasPrestableGeometricFibres_of_affineNodalCharts _ hc) hc tr htr system W hW
  exact hδ

end HodgeAtoms
