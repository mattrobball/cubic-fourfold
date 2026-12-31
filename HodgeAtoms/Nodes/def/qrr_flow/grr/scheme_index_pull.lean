module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison

import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_derived

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance 2000] Stacks.SheafOfModules.hasDerivedCategory
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)

/-- Derived direct image of a generated summand after base change to a scheme. -/
theorem qrrFlowGRRScheme_indexPull
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (A : NodalSchemeChart U.proj)
    (het : IsRepresentableWith (HoldsViaSome @Etale) A.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) A.toBase)
    {Z : Scheme.{0}} {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    {g : StackInGroupoids.Hom (schemeStack Z) (stableMapDMRealization Y n β).X}
    {k : StackInGroupoids.Hom D U.curve} {q : StackInGroupoids.Hom D (schemeStack Z)}
    (sq : TwoCartesianSquareAt (Y := D.toSchPseudofunctor) U.proj g k q)
    (f : StackInGroupoids.Hom D (schemeStack Y.scheme))
    (compat : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor)) (k.vcomp U.f) f)
    (F : ModEt[schemeStack Y.scheme])
    (hF : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType)
    (E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull (stableMapDMRealization_dm Y n β).1 F) :
    Nonempty ((J[Z]).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj
      ((stackFiniteLocallyFree_pullback g E).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) ≅
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q
        (schemeStack_isDeligneMumford Z) hD)).obj
          ((DerivedCategory.singleFunctor.{1} (ModEt[D]) 0).obj
            ((modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f
              (schemeStack_isDeligneMumford Y.scheme) hD)).obj F))) := by
  let hT := schemeStack_isDeligneMumford Z
  let hM := (stableMapDMRealization_dm Y n β).1
  let M := stableMapDMRealization Y n β
  let C : StackOver (Spec (.of ℂ)) := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let π : StackOver.Hom C M := StackOver.Hom.mk' U.proj (fun _ _ => rfl)
  let hC := U.isDeligneMumford
  let hY := schemeStack_isDeligneMumford Y.scheme
  let G := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism U.f hY hC)).obj F
  have hG : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing C.X.toSchPseudofunctor)) G :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism U.f hY hC) hF
  obtain ⟨s, hs⟩ := hg
  have hv : StackFibreAcyclic π hC hM G :=
    (stackFibreAcyclic_iff π hC hM G).mpr
      ((exists_generatingSections_modulePullback _ _
        (inducedEtaleRingedToposMorphism U.f hY hC) s hs).elim
          (fibreAcyclic_of_generatingSections π hC G hG))
  obtain ⟨data⟩ := stackAcyclicPushforwardBaseChange π hC hM
    U.isProper U.isFlat (universalCurvePushforwardResolution_fibre Y n β U)
  have hf : IsRepresentableWith (fun _ _ _ => True) U.proj := by
    obtain ⟨u,v,h⟩ := (isRepresentableWith_iff U.proj).mp U.isFlat
    refine (isRepresentableWith_iff U.proj).mpr ⟨u,v,?_⟩
    intro Z z
    obtain ⟨R,_⟩ := h Z z
    exact ⟨R,trivial⟩
  obtain ⟨i⟩ := qrrFlowGRRRepresentative hM hT g E _ e
  rw [U.pushPull_def] at i
  let φ := inducedEtaleRingedToposMorphism g hM hT
  let δ := inducedEtaleRingedToposMorphism q hT hD
  let P : ModEt[C.X] ⥤ ModEt[M.X] := moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM hC)
  let L := modulePullback.{1} _ _ φ
  have hP := data.finite G hG hv
  obtain ⟨base⟩ := qrrFlowGRRScheme_indexDerived π hC hM data hf A het hsurj hD hT sq G hG hv
  have hL := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _ φ hP
  obtain ⟨N, hN, ⟨a⟩⟩ := exists_nativeModel_of_etaleFiniteLocallyFree (L.obj (P.obj G)) hL
  obtain ⟨d⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule Z hT
    (stackFiniteLocallyFree_pullback g E) N hN (i ≪≫ a.symm)
  have : IsIso (nativeEtaleSingleComparison Z 0 N) :=
    nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree N
      (nativeZariskiModuleLift_isFiniteLocallyFree N hN)
  let c := ((etaleModuleCompIso U.f k hY hC hD).symm ≪≫ etaleModuleTwoIso compat hY hD).app F
  exact ⟨(J[Z]).mapIso ((DerivedCategory.singleFunctor Z.Modules 0).mapIso d) ≪≫
    asIso (nativeEtaleSingleComparison Z 0 N) ≪≫
    (DerivedCategory.singleFunctor (ModEt[schemeStack Z]) 0).mapIso a ≪≫
    base ≪≫ (unboundedTotalDirectImage.{1,1,1} δ).mapIso
      ((DerivedCategory.singleFunctor.{1} (ModEt[D]) 0).mapIso c)⟩

end HodgeAtoms
