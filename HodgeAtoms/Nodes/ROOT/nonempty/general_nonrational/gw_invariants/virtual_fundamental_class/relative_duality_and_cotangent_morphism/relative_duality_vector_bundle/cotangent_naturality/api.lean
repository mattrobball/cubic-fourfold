module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.cartesian_duality_of_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineTraceAtlasDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.cotangent_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.trace_criterion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option synthInstance.maxSize 512


/-- The single-complex comparisons and duality square for a further pullback
of a finite locally free coefficient from a scheme. -/
theorem pullbackCotangentDual_further
    {U : StackInGroupoids.{u}} (hU : IsDeligneMumford U)
    {Y : Scheme.{u}} (F : StackInGroupoids.Hom U (schemeStack Y))
    (ΩY : Mod[schemeStack Y]) (hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y]) ΩY) :
  letI := derivedSheafMonoidalClosedData (Ring[U])
  let TY : Mod[schemeStack Y] := (ihom ΩY).obj (𝟙_ (Mod[schemeStack Y]))
  let PF := modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[U]) E[F, DM[Y], hU]
  let ΩU : Mod[U] := PF.obj ΩY
  let TU : Mod[U] := PF.obj TY
  SheafOfModules.isFiniteLocallyFree (Oet[U]) ΩU →
  SheafOfModules.isFiniteLocallyFree (Oet[U]) TU →
  ∀ (hTUFlat : _root_.Flat.{u + 1} (Ring[U]) TU)
    (hTUDualFlat : _root_.Flat.{u + 1} (Ring[U]) ((ihom TU).obj (𝟙_ (Mod[U])))),
    let cotangentDual := pullbackCotangentDual F (DM[Y]) hU ΩY hTUFlat hTUDualFlat
  ∀ {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
      (k : StackInGroupoids.Hom Z U),
      let FZ : StackInGroupoids.Hom Z (schemeStack Y) := k.vcomp F
      let PFZ := modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[Z]) E[FZ, DM[Y], hZ]
      let ΩZ : Mod[Z] := PFZ.obj ΩY
      let TZ : Mod[Z] := PFZ.obj TY
      let kE := E[k, hU, hZ]
      let K := L(kE)
      letI := derivedSheafMonoidalClosedData (Ring[Z])
      letI : K.Braided := pullback_symmetric_monoidal _ _ kE
      let pΩ : K.obj ((Single[U]).obj ΩU) ⟶ (Single[Z]).obj ΩZ :=
        ringedToposSinglePullbackComparison kE 0 ΩU ≫
          (Single[Z]).map ((etaleModuleCompIso F k DM[Y] hU hZ).inv.app ΩY)
      let pT : K.obj ((Single[U]).obj TU) ⟶ (Single[Z]).obj TZ :=
        ringedToposSinglePullbackComparison kE 0 TU ≫
          (Single[Z]).map ((etaleModuleCompIso F k DM[Y] hU hZ).inv.app TY)
      SheafOfModules.isFiniteLocallyFree (Oet[Z]) ΩZ ∧
      SheafOfModules.isFiniteLocallyFree (Oet[Z]) TZ ∧
      IsIso pΩ ∧ IsIso pT ∧
      ∃ (hTZFlat : _root_.Flat.{u + 1} (Ring[Z]) TZ)
        (hTZDualFlat : _root_.Flat.{u + 1} (Ring[Z]) ((ihom TZ).obj (𝟙_ (Mod[Z])))),
        let cotangentDualZ := pullbackCotangentDual FZ (DM[Y]) hZ ΩY hTZFlat hTZDualFlat
        IsIso cotangentDualZ ∧
        pΩ ≫ cotangentDualZ ≫ (MonoidalClosed.pre pT).app (𝟙_ _) =
          K.map cotangentDual ≫
            monoidalInternalDualComparison K ((Single[U]).obj TU) := by
  intro TY PF ΩU TU hΩU hTU ht hd cotangentDual Z hZ k
  obtain ⟨hΩZ, hTZ, ht', hd', e'⟩ := pullbackCotangentDual_isIso (k.vcomp F) (DM[Y]) hZ ΩY hΩ
  refine ⟨hΩZ, hTZ, etaleSingleComposite_isIso F k (DM[Y]) hU hZ ΩY hΩU,
    etaleSingleComposite_isIso F k (DM[Y]) hU hZ TY hTU, ht', hd', e', ?_⟩
  exact Stack.pullbackCotangentDual_comp F k (DM[Y]) hU hZ ΩY
    (Sheaf.isFiniteLocallyFree_flat (Ring[U]) ΩU hΩU)
    (Sheaf.isFiniteLocallyFree_flat (Ring[Z]) _ hΩZ) ht ht' hd hd'

/-- The full pullback comparison for any finite locally free coefficient
on a scheme, given duality on finite locally free modules on the source. -/
theorem pullbackTraceDuality_of_bundle
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr)
    {Y : Scheme.{u}} (ΩY : Mod[schemeStack Y])
    (hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y]) ΩY)
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (hδ : ∀ V : Mod[U], SheafOfModules.isFiniteLocallyFree (Oet[U]) V →
      let D := (system.descent π hU hM hc).data
      IsIso (etaleNodalTraceDuality π hU hM ((Single[U]).obj V)
        ((Shift[U]).obj D.line) D.trace)) :
  let D := (system.descent π hU hM hc).data
  let H := (Shift[U]).obj D.line
  letI := derivedSheafMonoidalClosedData (Ring[U])
  letI := derivedSheafMonoidalClosedData (Ring[M])
  let TY : Mod[schemeStack Y] := (ihom ΩY).obj (𝟙_ (Mod[schemeStack Y]))
  let PF := modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[U]) E[F, DM[Y], hU]
  let ΩU : Mod[U] := PF.obj ΩY
  let TU : Mod[U] := PF.obj TY
  SheafOfModules.isFiniteLocallyFree (Oet[U]) ΩU ∧
  SheafOfModules.isFiniteLocallyFree (Oet[U]) TU ∧
  ∃ (hTUFlat : _root_.Flat.{u + 1} (Ring[U]) TU)
    (hTUDualFlat : _root_.Flat.{u + 1} (Ring[U]) ((ihom TU).obj (𝟙_ (Mod[U])))),
    let cotangentDual := pullbackCotangentDual F (DM[Y]) hU ΩY hTUFlat hTUDualFlat
    let δΩ := (R(E[π, hM, hU])).map (cotangentDual ▷ H) ≫
      etaleNodalTraceDuality π hU hM ((Single[U]).obj TU) H D.trace
    IsIso cotangentDual ∧ IsIso δΩ ∧
    ∀ {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
      (k : StackInGroupoids.Hom Z U),
      let FZ : StackInGroupoids.Hom Z (schemeStack Y) := k.vcomp F
      let PFZ := modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[Z]) E[FZ, DM[Y], hZ]
      let ΩZ : Mod[Z] := PFZ.obj ΩY
      let TZ : Mod[Z] := PFZ.obj TY
      let kE := E[k, hU, hZ]
      let K := L(kE)
      letI := derivedSheafMonoidalClosedData (Ring[Z])
      letI : K.Braided := pullback_symmetric_monoidal _ _ kE
      let pΩ : K.obj ((Single[U]).obj ΩU) ⟶ (Single[Z]).obj ΩZ :=
        ringedToposSinglePullbackComparison kE 0 ΩU ≫
          (Single[Z]).map ((etaleModuleCompIso F k DM[Y] hU hZ).inv.app ΩY)
      let pT : K.obj ((Single[U]).obj TU) ⟶ (Single[Z]).obj TZ :=
        ringedToposSinglePullbackComparison kE 0 TU ≫
          (Single[Z]).map ((etaleModuleCompIso F k DM[Y] hU hZ).inv.app TY)
      SheafOfModules.isFiniteLocallyFree (Oet[Z]) ΩZ ∧
      SheafOfModules.isFiniteLocallyFree (Oet[Z]) TZ ∧
      IsIso pΩ ∧ IsIso pT ∧
      ∃ (hTZFlat : _root_.Flat.{u + 1} (Ring[Z]) TZ)
        (hTZDualFlat : _root_.Flat.{u + 1} (Ring[Z]) ((ihom TZ).obj (𝟙_ (Mod[Z])))),
        let cotangentDualZ := pullbackCotangentDual FZ (DM[Y]) hZ ΩY hTZFlat hTZDualFlat
        IsIso cotangentDualZ ∧
        pΩ ≫ cotangentDualZ ≫ (MonoidalClosed.pre pT).app (𝟙_ _) =
          K.map cotangentDual ≫
            monoidalInternalDualComparison K ((Single[U]).obj TU) := by
  intro D H TY PF ΩU TU
  obtain ⟨hΩU, hTU, ht, hd, iso⟩ := pullbackCotangentDual_isIso F (DM[Y]) hU ΩY hΩ
  have nat := @pullbackCotangentDual_further U hU Y F ΩY hΩ hΩU hTU ht hd
  have triso := hδ TU hTU
  refine ⟨hΩU, hTU, ht, hd, iso, ?_, @nat⟩
  exact IsIso.comp_isIso


end HodgeAtoms
