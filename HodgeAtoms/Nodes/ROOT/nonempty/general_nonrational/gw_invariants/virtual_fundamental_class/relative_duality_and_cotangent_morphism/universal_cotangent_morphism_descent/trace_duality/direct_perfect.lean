module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.chart_direct_image_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.atlas_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.normalized_scheme_nodal_trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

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
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

/-- Étale charts suffice to realize the direct image as a perfect complex. -/
theorem nodalDirectImage_perfect_of_affineCharts
    {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S)
    (s : StackInGroupoids.Hom S (schemeStack (Spec (CommRingCat.of ℂ))))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hCharts : hasAffineNodalSchemeCharts f)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    : ∃ P' : Perfect[S], Nonempty ((R(E[f,hS,hX])).obj ((Single[X]).obj V) ≅
      (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj) := by
  obtain ⟨W, p, hp, hs⟩ := hS.exists_etale_atlas
  refine etalePerfect_of_atlasRefinement hS p hp hs _ fun x => ?_
  obtain ⟨U, r, -, hr, hit, ⟨cell⟩⟩ := (hasAffineNodalSchemeCharts_iff f).mp hCharts W p x
  have het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase := by
    refine isRepresentableWith_of_iso cell ?_
    rw [schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp r p hp
  have : CompactSpace U.base := U.baseCompact
  have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  have : PrestableFamily U.family := U.prestable
  have : CompactSpace U.curve :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  obtain ⟨N, hN, ⟨a⟩⟩ := etaleBundle_pullback_native_exists hX V hV U.toCurve
  have hcmp : IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N)) :=
    nativeEtaleDerivedPushforwardComparison_isIso_single U.family N hN
  have hbc := nodalCartesianDerivedComparison_isIso_of_etale U.cartesian hX hS
    (DM[U.curve]) (DM[U.base]) hf het
    ((Single[X]).obj V)
  refine ⟨U.base, r, U.toBase, _, het, hit, ⟨cell⟩,
    (normalizedSchemeNodalTraceDuality (U.toBase.vcomp s) U.family N hN tr htr).1, ⟨?_⟩⟩
  exact asIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((Single[X]).obj V)) ≪≫
    (R(E[schemeStackMap U.family,DM[U.base],DM[U.curve]])).mapIso a.symm ≪≫
    (asIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N))).symm

end HodgeAtoms
