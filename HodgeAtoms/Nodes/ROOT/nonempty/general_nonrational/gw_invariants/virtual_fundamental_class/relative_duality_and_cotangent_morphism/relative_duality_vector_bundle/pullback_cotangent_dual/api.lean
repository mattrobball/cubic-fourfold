module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])

/-- A finite locally free étale module has the internal Hom into the unit
as a left dual. -/
theorem etaleBundle_exactPairing {X : StackInGroupoids.{u}} (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) :
    Nonempty (ExactPairing ((ihom V).obj (𝟙_ (Mod[X]))) V) := by
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  have : V.IsLocallyFree := hV.1
  have : V.IsFinitePresentation := hV.2
  have : V.IsFiniteType := inferInstance
  exact ⟨TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := V)⟩

/-- The cotangent comparison for chosen flatness proofs is an isomorphism
by ordinary biduality and the derived single-dual comparison. -/
theorem pullbackCotangentDual_isIso_of_flat
    {X Y : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (Ω : Mod[Y]) (hΩ : SheafOfModules.isFiniteLocallyFree (Oet[Y]) Ω) :
    let PF := modulePullback.{u+1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
    let TX : Mod[X] := PF.obj ((ihom Ω).obj (𝟙_ (Mod[Y])))
    SheafOfModules.isFiniteLocallyFree (Oet[X]) (PF.obj Ω) →
    SheafOfModules.isFiniteLocallyFree (Oet[X]) TX →
    ∀ (ht : _root_.Flat.{u+1} (Ring[X]) TX)
      (hd : _root_.Flat.{u+1} (Ring[X]) ((ihom TX).obj (𝟙_ (Mod[X])))),
      IsIso (pullbackCotangentDual F hY hX Ω ht hd) := by
  refine fun hΩX hTX ht hd => ?_
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  let PF := modulePullback.{u+1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
  letI : PF.Monoidal := modulePullbackMonoidal _ _ E[F,hY,hX]
  letI := derivedSheafMonoidalClosedData (Ring[X])
  let T : Mod[Y] := (ihom Ω).obj (𝟙_ (Mod[Y]))
  let TX : Mod[X] := PF.obj T
  obtain ⟨e⟩ := etaleBundle_exactPairing (X := Y) Ω hΩ
  obtain ⟨eX⟩ := etaleBundle_exactPairing (X := X) (PF.obj Ω) hΩX
  letI := e
  letI := eX
  have hbid : IsIso (TauCeti.doubleDualMap (PF.obj Ω)) :=
    TauCeti.isIso_doubleDualMap_of_exactPairing ((ihom (PF.obj Ω)).obj (𝟙_ (Mod[X])))
  have hcmp := monoidalInternalDualComparison_isIso PF Ω T
  have hsingle := ringedSiteDerivedSingleDual_isIso (Ring[X]) TX hTX ht hd
  let bidual : PF.obj Ω ⟶ (ihom TX).obj (𝟙_ (Mod[X])) :=
    TauCeti.doubleDualMap (PF.obj Ω) ≫
      (MonoidalClosed.pre (monoidalInternalDualComparison PF Ω)).app (𝟙_ (Mod[X]))
  have hb : IsIso bidual := by
    dsimp only [bidual]
    exact IsIso.comp_isIso
  change IsIso ((Single[X]).map bidual ≫ ringedSiteDerivedSingleDual (Ring[X]) TX ht hd)
  exact IsIso.comp_isIso


/-- Pullback of a finite locally free cotangent module is canonically
the derived dual of the pulled-back tangent module in degree zero. -/
theorem pullbackCotangentDual_isIso
    {X Y : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (Ω : Mod[Y]) (hΩ : SheafOfModules.isFiniteLocallyFree (Oet[Y]) Ω) :
    let PF := modulePullback.{u+1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
    let TX : Mod[X] := PF.obj ((ihom Ω).obj (𝟙_ (Mod[Y])))
    SheafOfModules.isFiniteLocallyFree (Oet[X]) (PF.obj Ω) ∧
    SheafOfModules.isFiniteLocallyFree (Oet[X]) TX ∧
    ∃ (ht : _root_.Flat.{u+1} (Ring[X]) TX)
      (hd : _root_.Flat.{u+1} (Ring[X]) ((ihom TX).obj (𝟙_ (Mod[X])))),
      IsIso (pullbackCotangentDual F hY hX Ω ht hd) := by
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  letI := etaleSite_hasPullbacks Y.toSchPseudofunctor
  let PF := modulePullback.{u+1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
  let T : Mod[Y] := (ihom Ω).obj (𝟙_ (Mod[Y]))
  let TX : Mod[X] := PF.obj T
  have hΩX := modulePullback_preserves_isFiniteLocallyFree (Ring[Y]) (Ring[X]) E[F,hY,hX] Ω hΩ
  have hT : SheafOfModules.isFiniteLocallyFree (Oet[Y]) T := by
    have : Ω.IsLocallyFree := hΩ.1
    have : Ω.IsFinitePresentation := hΩ.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit Ω
  have hTX := modulePullback_preserves_isFiniteLocallyFree (Ring[Y]) (Ring[X]) E[F,hY,hX] T hT
  have hDX : SheafOfModules.isFiniteLocallyFree (Oet[X]) ((ihom TX).obj (𝟙_ (Mod[X]))) := by
    have : TX.IsLocallyFree := hTX.1
    have : TX.IsFinitePresentation := hTX.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit TX
  have ht := Sheaf.isFiniteLocallyFree_flat (Ring[X]) TX hTX
  have hd := Sheaf.isFiniteLocallyFree_flat (Ring[X]) _ hDX
  refine ⟨hΩX, hTX, ht, hd, ?_⟩
  exact pullbackCotangentDual_isIso_of_flat F hY hX Ω hΩ hΩX hTX ht hd

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- For a smooth target the trace comparison with cotangent coefficients
is invertible as soon as trace duality holds for finite locally free modules. -/
theorem pullbackCotangentTrace_isIso_of_smooth
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr)
    {Y S₀ : Scheme.{u}} (pY : Y ⟶ S₀) [Smooth pY]
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (hδ : ∀ V : Mod[U], SheafOfModules.isFiniteLocallyFree (Oet[U]) V →
      let D := (system.descent π hU hM hc).data
      IsIso (etaleNodalTraceDuality π hU hM ((Single[U]).obj V)
        ((Shift[U]).obj D.line) D.trace)) :
  let D := (system.descent π hU hM hc).data
  let H := (Shift[U]).obj D.line
  letI := derivedSheafMonoidalClosedData (Ring[U])
  letI := derivedSheafMonoidalClosedData (Ring[M])
  let ΩY : Mod[schemeStack Y] :=
    (sheafDifferentialPair (E[schemeStackMap pY, DM[S₀], DM[Y]]).structureMap).1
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
    IsIso cotangentDual ∧ IsIso δΩ := by
  let ΩY : Mod[schemeStack Y] :=
    (sheafDifferentialPair (E[schemeStackMap pY, DM[S₀], DM[Y]]).structureMap).1
  have hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y]) ΩY := by
    obtain ⟨q, hq, hfin⟩ :=
      smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree pY (DM[Y]) (DM[S₀])
    have : q.IsLocallyFreeData := hq
    have : q.IsFiniteType := by
      constructor
      intro i
      have := hfin i
      constructor
      infer_instance
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  obtain ⟨hΩU, hTU, ht, hd, e⟩ := pullbackCotangentDual_isIso F (DM[Y]) hU ΩY hΩ
  refine ⟨hΩU, hTU, ht, hd, e, ?_⟩
  have h := hδ _ hTU
  exact IsIso.comp_isIso

end HodgeAtoms
