module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.chart_trace_proof

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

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

/-- On every nodal scheme chart `U`, the small-étale trace-duality base-change square holds
for `V[0]` and the descended shifted line and trace. -/
@[blueprint "nodal_chart_trace_duality_base_change_square"]
theorem nodalChart_traceDualityBaseChangeSquare
    {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S)
    (_s : StackInGroupoids.Hom S (schemeStack (Spec (CommRingCat.of ℂ))))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (_hScompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (_hXdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (hproper : IsProperStack f)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hscheme : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    (hfibres : HasPrestableGeometricFibres f)
    (hCharts : hasAffineNodalSchemeCharts f)
    (tr : SchemeNodalTraceFamily.{0}) (_htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem (@tr))
    (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (U : NodalSchemeChart f)
    (hm : letI := U.prestable
      IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app NativeLine[U])) :
    let D := (system.descent f hX hS hCharts).data
    let A := (Single[X]).obj V
    let H := (Shift[X]).obj D.line
    letI := U.prestable
    let Hnative := NativeLine[U]
    let m := (nativeEtaleDerivedPushforwardComparison U.family).app Hnative
    letI : IsIso m := hm
    EtaleTraceDualityBaseChangeSquare U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      A H ((J[U.curve]).obj Hnative) (D.chart U).shifted.hom D.trace
      (inv m ≫ U.etaleTrace (@tr)) := by
  exact nodalChart_traceDualityBaseChangeSquare_proved f _s hX hS _hXcompact _hScompact
    _hXdiagonal _hSdiagonal hproper hflat hfp hscheme hfibres hCharts tr _htr system V hV U hm

end HodgeAtoms
