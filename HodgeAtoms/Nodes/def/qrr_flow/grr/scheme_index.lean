module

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
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_sequence
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_push
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_triangle
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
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

/-- The index of a bundle on the target, pulled back to a scheme `T` over the stable maps, is the
Chern character of the derived direct image of the bundle on the curve over `T`. -/
theorem qrrFlowGRRScheme_index {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (e : Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj))
    {U : StableMapUniversalCurve F n β}
    (R : StableMapIndexResolution U (hM(F,n,β)).1 ((normalChartEtaleModule F.scheme).obj V.obj))
    (C T : Over B₀) [IsLocallyNoetherian T.left] (sT : T.left ⟶ B₀) [LocallyOfFiniteType sT]
    (eT : T.hom = sT) (hT : IsSeparatedDMFiniteType (schemeOverStack T)) (q : C.left ⟶ T.left)
    [IsProper q] [Flat q] (φ : StackOver.Hom (schemeOverStack C) M(F,n+1,β))
    (τ : StackOver.Hom (schemeOverStack T) M(F,n,β))
    (sq : IsTwoCartesian φ.left (schemeStackMap q) fg(F,n,β,stable).left τ.left)
    (N : C.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (eN : Nonempty (((qrrFlowGRRExtraBundle φ E).pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N)) :
    ∃ hN : HasDefinedChernClasses ((derivedPushforwardModules q).obj
        ((DerivedCategory.singleFunctor C.left.Modules 0).obj N)),
      ∀ (t : ℕ) (y : CH[schemeOverStack T]),
        qrrFlowGRRScheme T sT eT (qrrFlowGRRIndexAlong R hT τ t y) =
          Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) sT t
            (Stacks.Chow.perfectChernCharacterComponent C₀ sT hN t) (qrrFlowGRRScheme T sT eT y) := by
  classical
  set NA := ((stackFiniteLocallyFree_pullback τ.left R.EA).pullback
    ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).obj with hNAdef
  set NB := ((stackFiniteLocallyFree_pullback τ.left R.EB).pullback
    ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).obj with hNBdef
  haveI : NA.IsFiniteType :=
    inferInstanceAs (((stackFiniteLocallyFree_pullback τ.left R.EA).pullback
      ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).obj.IsFiniteType)
  haveI : NB.IsFiniteType :=
    inferInstanceAs (((stackFiniteLocallyFree_pullback τ.left R.EB).pullback
      ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).obj.IsFiniteType)
  haveI : IsFiniteLocallyFree.{0, 0, 0} NA :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType NA
      ((Stacks.AlgebraicGeometry.Scheme.Modules.isLocallyFree_iff_pointwise NA).mp
        (((stackFiniteLocallyFree_pullback τ.left R.EA).pullback
          ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).property.1))
  haveI : IsFiniteLocallyFree.{0, 0, 0} NB :=
    Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType NB
      ((Stacks.AlgebraicGeometry.Scheme.Modules.isLocallyFree_iff_pointwise NB).mp
        (((stackFiniteLocallyFree_pullback τ.left R.EB).pullback
          ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).property.1))
  have hcharA : ∀ (t : ℕ) (y : CH[schemeOverStack T]),
      qrrFlowGRRScheme T sT eT
          (qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EA) R.rankA
            (stackFiniteLocallyFree_pullback_rank τ.left R.EA R.rankA R.rank_A) t y) =
        Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) sT t
          (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ sT NA t)
          (qrrFlowGRRScheme T sT eT y) :=
    fun t y => qrrFlowGRRScheme_character T sT eT hT
      (stackFiniteLocallyFree_pullback τ.left R.EA) R.rankA
      (stackFiniteLocallyFree_pullback_rank τ.left R.EA R.rankA R.rank_A) NA
      ⟨eqToIso hNAdef.symm⟩ t y
  have hcharB : ∀ (t : ℕ) (y : CH[schemeOverStack T]),
      qrrFlowGRRScheme T sT eT
          (qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EB) R.rankB
            (stackFiniteLocallyFree_pullback_rank τ.left R.EB R.rankB R.rank_B) t y) =
        Stacks.Chow.rationalChowCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) sT t
          (Stacks.Chow.chernCharacterOfFiniteLocallyFree C₀ sT NB t)
          (qrrFlowGRRScheme T sT eT y) :=
    fun t y => qrrFlowGRRScheme_character T sT eT hT
      (stackFiniteLocallyFree_pullback τ.left R.EB) R.rankB
      (stackFiniteLocallyFree_pullback_rank τ.left R.EB R.rankB R.rank_B) NB
      ⟨eqToIso hNBdef.symm⟩ t y
  -- The pulled-back resolution on the scheme `C`, and its acyclicity identifications on `T`.
  have hSES := schemeIndex_sequence stable V E e R C φ N eN
  obtain ⟨S, hsS, ⟨eVC⟩, -, -, hA, hB, ⟨iA⟩, ⟨iB⟩⟩ := hSES
  obtain ⟨eA⟩ := qrrFlowGRRScheme_indexPush stable U C T hT q φ τ sq R.A
    R.finiteLocallyFree_A R.generated_A R.EA R.represents_A.some S.X₂ hA iA
  obtain ⟨eB⟩ := qrrFlowGRRScheme_indexPush stable U C T hT q φ τ sq R.B
    R.finiteLocallyFree_B R.generated_B R.EB R.represents_B.some S.X₃ hB iB
  have hmain := qrrFlowGRRScheme_indexTriangle C T sT q N NA NB S hsS eVC eA eB
  obtain ⟨hN, hNch⟩ := hmain
  refine ⟨hN, fun t y => ?_⟩
  have hidx := congrArg (fun (f : Module.End ℚ CH[schemeOverStack T]) =>
    qrrFlowGRRScheme T sT eT (f y)) (qrrFlowGRRIndexAlong_eq R hT τ t)
  simp only [LinearMap.sub_apply] at hidx
  rw [hidx, map_sub, hcharA t y, hcharB t y, hNch t, map_sub, LinearMap.sub_apply]

end HodgeAtoms
