module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.chart_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_of_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.dual_single_shift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.scheme_perfect_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_pushforward_nodal_dualizing_line

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option synthInstance.maxSize 512

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m

set_option quotPrecheck false in
local notation "NativeLine[" U "]" =>
  Functor.obj (DerivedCategory.singleFunctor (Scheme.Modules (NodalSchemeChart.curve U)) (-1))
    (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U)) (NodalSchemeChart.family U)
      (NodalSchemeChart.family U) (Category.comp_id (NodalSchemeChart.family U)))

/-- For a descended trace datum, chart base change for bundles in degrees zero
and minus one suffices for the trace-duality square on every nodal chart. -/
theorem nodalChart_traceDualityBaseChangeSquare_of_single
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{0}} (D : NodalTraceData f hX hS tr)
    (atlas : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) atlas.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) atlas.toBase)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hzero : ∀ W : NodalSchemeChart f,
      IsIso (nodalCartesianDerivedComparison W.cartesian hX hS (DM[W.curve]) (DM[W.base])
        ((Single[X]).obj V)))
    (U : NodalSchemeChart f)
    (hshift : ∀ N : Mod[X], SheafOfModules.isFiniteLocallyFree (Oet[X]) N →
      IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((Shift[X]).obj N))) :
    letI := U.prestable
    let m := (nativeEtaleDerivedPushforwardComparison U.family).app NativeLine[U]
    ∃ hm : IsIso m,
      letI := hm
      EtaleTraceDualityBaseChangeSquare U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((Single[X]).obj V) ((Shift[X]).obj D.line) ((J[U.curve]).obj NativeLine[U])
        (D.chart U).shifted.hom D.trace (inv m ≫ U.etaleTrace (@tr)) := by
  letI := U.prestable
  letI := atlas.prestable
  have hm := nativeEtaleDerivedPushforwardComparison_isIso_of_nodalDualizingLine U
  refine ⟨hm, ?_⟩
  refine etaleTraceDualityBaseChangeSquare_of_chart U.cartesian hX hS (DM[U.curve])
    (DM[U.base]) V hV atlas het hsurj
    (schemeDerivedIsPerfect_derivedPushforward_single atlas.family) (hzero atlas)
    _ _ (D.chart U).shifted.hom D.trace _ (by infer_instance) (hzero U) ?_ ?_
  · obtain ⟨hN, ⟨e⟩⟩ := dualSingleShiftIso (X := X) V D.line hV D.invertible
    haveI := hshift _ hN
    have hn := nodalCartesianDerivedComparison_naturality U.cartesian hX hS
      (DM[U.curve]) (DM[U.base]) e.hom
    apply (isIso_comp_right_iff _
      ((R(E[schemeStackMap U.family,DM[U.base],DM[U.curve]])).map
        ((L(E[U.toCurve,hX,DM[U.curve]])).map e.hom))).mp
    rw [← hn]
    infer_instance
  · have hnorm := D.normalizedChart U
    dsimp only at hnorm
    have hi := NodalTraceChartComparison.normalizedImage_image_comp_eq
      (NodalTraceChartComparison.isNormalized_normalizedImage hnorm)
    have ht := NodalTraceChartComparison.isNormalized_transportsTrace_eq hnorm
    rw [← nodalCartesianDerivedComparison_eq_mate U.cartesian hX hS
      (DM[U.curve]) (DM[U.base]) ((Shift[X]).obj D.line), D.trace_eq,
      ← Category.assoc, ← hi, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ht.symm

end HodgeAtoms
