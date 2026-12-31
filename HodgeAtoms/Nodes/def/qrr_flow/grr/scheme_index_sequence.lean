module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_character
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TriangleAdditivity
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.ConeChern
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSum
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.CategoryTheory.Triangulated.TriangleIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.etale_reflects_bundle_epi
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.short_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import TauCeti.CategoryTheory.Adjunction.Additive

/-! # The index of a bundle on a scheme over the stable maps -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
open Stacks.Chow (HasDefinedChernClasses)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

open Stack
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance 10000] HasDerivedCategory.standard

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- The bundle `E` on the target at the extra marking of a family of curves. -/
noncomputable abbrev qrrFlowGRRExtraBundle {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {C : StackOver B₀} (φ : StackOver.Hom C M(F,n+1,β))
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) : StackFiniteLocallyFreeModule C.X :=
  stackFiniteLocallyFree_pullback φ.left (stackFiniteLocallyFree_pullback
    (evaluationProductMorphism F (n+1) β).left (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)) E))
/-- The pulled-back resolution of the index on the scheme `C`: a short exact sequence
of finite locally free modules on `C` whose first term is the pulled-back bundle `N`. -/
theorem schemeIndex_sequence {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (e : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj))
    {U : StableMapUniversalCurve F n β}
    (R : StableMapIndexResolution U (hM(F,n,β)).1 ((normalChartEtaleModule F.scheme).obj V.obj))
    (C : Over B₀)
    (φ : StackOver.Hom (schemeOverStack C) M(F,n+1,β))
    (N : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle φ E).pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N)) :
    let ψ : StackInGroupoids.Hom (schemeStack C.left) (schemeStack F.scheme) :=
      φ.left ≫ (evaluationProductMorphism F (n + 1) β).left ≫
        schemeStackMap (WidePullback.π (fun _ : Fin (n + 1) => F.over.hom) 0)
    let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ψ
      (schemeStack_isDeligneMumford F.scheme) (schemeStack_isDeligneMumford C.left))
    let L := SchemeEtaleZariski.nativeZariskiModuleLift C.left
    let D := Sheaf.moduleDirectImage.{1} (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C.left)
    ∃ (S : ShortComplex C.left.Modules), S.ShortExact ∧ Nonempty (S.X₁ ≅ N) ∧
    IsFiniteLocallyFree.{0, 0, 0} S.X₂ ∧ IsFiniteLocallyFree.{0, 0, 0} S.X₃ ∧
    Scheme.Modules.isFiniteLocallyFree C.left S.X₂ ∧ Scheme.Modules.isFiniteLocallyFree C.left S.X₃ ∧
    Nonempty (L.obj S.X₂ ≅ D.obj (P.obj R.A)) ∧ Nonempty (L.obj S.X₃ ≅ D.obj (P.obj R.B)) := by
  dsimp only
  letI := smallEtaleHasDerivedCategory (schemeStack F.scheme)
  letI := smallEtaleHasDerivedCategory (schemeStack C.left)
  set ψ : StackInGroupoids.Hom (schemeStack C.left) (schemeStack F.scheme) :=
    φ.left ≫ (evaluationProductMorphism F (n + 1) β).left ≫
      schemeStackMap (WidePullback.π (fun _ : Fin (n + 1) => F.over.hom) 0) with hψdef
  set ψEt := inducedEtaleRingedToposMorphism ψ (schemeStack_isDeligneMumford F.scheme)
    (schemeStack_isDeligneMumford C.left) with hψEtdef
  set Pψ := Sheaf.modulePullback _ _ ψEt with hPψdef
  have hAet : SheafOfModules.isFiniteLocallyFree _
      (Pψ.obj R.A) :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _ ψEt
      R.finiteLocallyFree_A
  have hBet : SheafOfModules.isFiniteLocallyFree _
      (Pψ.obj R.B) :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _ ψEt
      R.finiteLocallyFree_B
  have hVet : SheafOfModules.isFiniteLocallyFree _
      (Pψ.obj ((normalChartEtaleModule F.scheme).obj V.obj)) :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _ ψEt
      (isFiniteLocallyFree_of_stableMapIndexResolution U _ R)
  obtain ⟨AC, hAC, ⟨eAC⟩⟩ :=
    etaleFiniteLocallyFree_zariskiDirectImageIso C.left (Pψ.obj R.A) hAet
  obtain ⟨BC, hBC, ⟨eBC⟩⟩ :=
    etaleFiniteLocallyFree_zariskiDirectImageIso C.left (Pψ.obj R.B) hBet
  obtain ⟨VC, hVC, ⟨eVC0⟩⟩ := etaleFiniteLocallyFree_zariskiDirectImageIso C.left
    (Pψ.obj ((normalChartEtaleModule F.scheme).obj V.obj)) hVet
  haveI : Pψ.Additive := modulePullback_additive _ _ ψEt
  have hsEt : ((ShortComplex.mk R.a R.b R.w).map Pψ).ShortExact := by
    exact modulePullback_shortExact_of_finiteLocallyFree _ _ ψEt
      (ShortComplex.mk R.a R.b R.w) R.shortExact
      (isFiniteLocallyFree_of_stableMapIndexResolution U _ R)
      R.finiteLocallyFree_A R.finiteLocallyFree_B
  set F := SchemeEtaleZariski.nativeZariskiModuleLift C.left with hFdef
  set FC := Sheaf.moduleDirectImage
    (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C.left) with hFCdef
  set G := Sheaf.modulePullback _ _
    (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C.left) with hGdef
  haveI : FC.IsRightAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction
      (SchemeEtaleZariski.zariskiLiftedCommRingSheaf C.left).1
      (structureSheafCommRing (schemeStack C.left).toSchPseudofunctor)
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C.left)).isRightAdjoint
  haveI : FC.Additive := by infer_instance
  have hFF := SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful C.left
  haveI : F.Full := hFF.1
  haveI : F.Faithful := hFF.2
  set aL : F.obj VC ⟶ F.obj AC := eVC0.hom ≫ FC.map (Pψ.map R.a) ≫ eAC.inv with haLdef
  set bL : F.obj AC ⟶ F.obj BC := eAC.hom ≫ FC.map (Pψ.map R.b) ≫ eBC.inv with hbLdef
  have hwL : aL ≫ bL = 0 := by
    have h1 : FC.map (Pψ.map R.a) ≫ FC.map (Pψ.map R.b) = 0 := by
      rw [← FC.map_comp, ← Pψ.map_comp, R.w, Functor.map_zero, Functor.map_zero]
    calc aL ≫ bL = eVC0.hom ≫ (FC.map (Pψ.map R.a) ≫ FC.map (Pψ.map R.b)) ≫ eBC.inv := by
          simp [haLdef, hbLdef]
      _ = 0 := by rw [h1]; simp
  set fS : VC ⟶ AC := F.preimage aL with hfSdef
  set gS : AC ⟶ BC := F.preimage bL with hgSdef
  have hfS : F.map fS = aL := F.map_preimage aL
  have hgS : F.map gS = bL := F.map_preimage bL
  have hwS : fS ≫ gS = 0 := by
    apply F.map_injective
    rw [Functor.map_comp, hfS, hgS, hwL, Functor.map_zero]
  have hexactS : (ShortComplex.mk fS gS hwS).Exact :=
    schemeIndex_exact_of_lift_conj (S := ShortComplex.mk fS gS hwS)
      (S' := (ShortComplex.mk R.a R.b R.w).map Pψ) eVC0 eAC eBC hfS hgS hsEt
  have hfmono : Mono fS :=
    schemeIndex_mono_of_lift_conj eVC0 eAC (Pψ.map R.a) (by
      haveI : Mono (Pψ.map R.a) := hsEt.mono_f
      infer_instance) hfS
  have hepi : Epi gS :=
    schemeIndex_epi_of_lift_conj hAC hBC eAC eBC (Pψ.map R.b) hsEt.epi_g
      (schemeIndex_isQuasicoherent_of_isFiniteLocallyFree hAet)
      (schemeIndex_isQuasicoherent_of_isFiniteLocallyFree hBet) hgS
  have hisoN : Nonempty (VC ≅ N) := by
    obtain ⟨i⟩ := qrrFlowGRRRepresentative (schemeStack_isDeligneMumford _)
      (schemeStack_isDeligneMumford _) ψ E _ e.some
    let W := Pψ.obj ((normalChartEtaleModule _).obj V.obj)
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C.left)
    haveI : IsIso (adj.counit.app W) := SchemeEtaleZariski.etaleZariskiQcCounitIsIso C.left W
      (schemeIndex_isQuasicoherent_of_isFiniteLocallyFree hVet)
    let a := G.mapIso eVC0 ≪≫ asIso (adj.counit.app W)
    obtain ⟨j⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule C.left
      (schemeStack_isDeligneMumford _) (stackFiniteLocallyFree_pullback ψ E) VC hVC (i ≪≫ a.symm)
    exact ⟨j.symm ≪≫ eN.some⟩
  refine ⟨ShortComplex.mk fS gS hwS, ShortComplex.ShortExact.mk' hexactS hfmono hepi,
    hisoN, ?_, ?_, hAC, hBC, ⟨eAC⟩, ⟨eBC⟩⟩
  · haveI := hAC.2
    exact Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType AC
      ((Stacks.AlgebraicGeometry.Scheme.Modules.isLocallyFree_iff_pointwise AC).mp hAC.1)
  · haveI := hBC.2
    exact Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType BC
      ((Stacks.AlgebraicGeometry.Scheme.Modules.isLocallyFree_iff_pointwise BC).mp hBC.1)
end HodgeAtoms
