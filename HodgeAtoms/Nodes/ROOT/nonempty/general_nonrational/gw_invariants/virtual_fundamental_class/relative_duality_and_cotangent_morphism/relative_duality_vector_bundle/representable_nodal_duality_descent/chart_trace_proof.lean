module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.chart_duality_of_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single_deg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_presentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)

set_option quotPrecheck false in
local notation "NativeLine[" U "]" =>
  Functor.obj (DerivedCategory.singleFunctor (Scheme.Modules (NodalSchemeChart.curve U)) (-1))
    (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U)) (NodalSchemeChart.family U)
      (NodalSchemeChart.family U) (Category.comp_id (NodalSchemeChart.family U)))


/-- A prestable family of schemes has affine nodal charts over every scheme test. -/
theorem hasAffineNodalSchemeCharts_of_prestableFamily
    {C B : Scheme.{0}} (p : C ⟶ B) [PrestableFamily p] :
    hasAffineNodalSchemeCharts (schemeStackMap p) := by
  rw [hasAffineNodalSchemeCharts_iff]
  intro T a x
  obtain ⟨R, i, hi, hit, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := T) (x := x) (U := ⊤) (by simp)
  obtain ⟨u, e⟩ := exists_schemeStackMap_iso (S := B) (U := Spec R) ((schemeStackMap i).vcomp a)
  obtain ⟨Q, ha, hf, hs⟩ := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback p u)
  refine ⟨{ base := Spec R
            baseCompact := inferInstance
            baseQuasiSeparated := inferInstance
            curve := pullback p u
            toBase := schemeStackMap u
            toCurve := schemeStackMap (pullback.fst p u)
            family := pullback.snd p u
            prestable := PrestableFamily.pullback_snd p u
            cartesian := TwoCartesianSquareAt.mk Q ha hf hs },
          i, inferInstance, inferInstance, hit, e⟩

/-- Single finite locally free coefficients satisfy base change on every nodal chart. -/
theorem nodalChart_single_isIso
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hc : hasAffineNodalSchemeCharts f) (U : NodalSchemeChart f)
    (n : ℤ) (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) :
    IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((DerivedCategory.singleFunctor (Mod[X]) n).obj V)) := by
  let := U.prestable
  have hq : IsRepresentableWith (fun _ _ _ => True) (schemeStackMap U.family) := by
    have h := schemeStackMap_representableFlat U.family
    exact ⟨h.1, h.2.1, fun T t => ⟨(h.2.2 T t).choose, trivial⟩⟩
  refine nodalCartesianDerivedComparison_isIso_of_etalePresentations U.cartesian
    hX hS (DM[U.curve]) (DM[U.base]) hf hc hq
    (hasAffineNodalSchemeCharts_of_prestableFamily U.family) _ ?_
  intro W _
  obtain ⟨N, hN, ⟨e⟩⟩ := etaleBundle_pullback_native_exists_deg hX V hV W.toCurve n
  rw [dmStackDerivedPullback_eq]
  exact ⟨n, N, hN, ⟨e.symm⟩⟩

/-- On every nodal scheme chart `U`, the small-étale trace-duality base-change square holds
for `V[0]` and the descended shifted line and trace. -/
theorem nodalChart_traceDualityBaseChangeSquare_proved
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
  obtain ⟨atlas, het, hsurj⟩ :=
    existsNodalDualityAtlas f hS _hScompact _hSdiagonal hproper hflat hfp hscheme hfibres
  have hf : IsRepresentableWith (fun _ _ _ => True) f :=
    ⟨hflat.1, hflat.2.1, fun T t => ⟨(hflat.2.2 T t).choose, trivial⟩⟩
  obtain ⟨_, hsquare⟩ := nodalChart_traceDualityBaseChangeSquare_of_single
    (system.descent f hX hS hCharts).data atlas het hsurj V hV
    (fun W => nodalChart_single_isIso hX hS hf hCharts W 0 V hV) U
    (nodalChart_single_isIso hX hS hf hCharts U (-1))
  exact hsquare

end HodgeAtoms
