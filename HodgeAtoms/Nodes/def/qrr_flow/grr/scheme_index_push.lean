module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_next
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_reflect

import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_index_pull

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
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- Transport a scheme model along an equivalence over the base. -/
theorem qrrFlowGRRScheme_indexPaste {U V M : StackInGroupoids.{0}} {D T : Scheme.{0}}
    {f : StackInGroupoids.Hom U M} {π : StackInGroupoids.Hom V M}
    {t : StackInGroupoids.Hom (schemeStack T) M} {p : D ⟶ T}
    {a : StackInGroupoids.Hom (schemeStack D) U}
    (sq : IsTwoCartesian a (schemeStackMap p) f t)
    (e : StackInGroupoids.Hom U V) (he : e.IsFiberwiseEquiv)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := M.toSchPseudofunctor)) (e.vcomp π) f)
    : IsTwoCartesian (a.vcomp e) (schemeStackMap p) π t := by
  let idM := 𝟙 M.toSchPseudofunctor
  let w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := M.toSchPseudofunctor)) (e.vcomp π) (f.vcomp idM) := i ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have h : IsTwoCartesian e f π idM := by
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id M)
      w.hom.as ?_
    intro S
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  have hh : IsTwoCartesian (a.vcomp e) (schemeStackMap p) π (t.vcomp idM) :=
    isTwoCartesian_paste_left h sq rfl rfl
  exact
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t) hh

/-- Transfer the marked curve atlas to the given universal curve. -/
theorem qrrFlowGRRScheme_indexAtlas {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (U : StableMapUniversalCurve F n β)
    (k : StackInGroupoids.Hom M(F,n+1,β).X U.curve) (hk : k.IsFiberwiseEquiv)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(F,n+1,β).X.toSchPseudofunctor) (G := M(F,n,β).X.toSchPseudofunctor))
        (k.vcomp U.proj) fg(F,n,β,stable).left) :
    ∃ A : NodalSchemeChart U.proj, IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) A.toBase := by
  let W := chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1
  obtain ⟨e, he, ⟨l⟩⟩ := exists_equiv_markedCurve F n β stable W
  obtain ⟨v, hv, ⟨j⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.U.toSchPseudofunctor)
      (G := M(F,n,β).X.toSchPseudofunctor)) (v.left.vcomp fg(F,n,β,stable).left) W.π :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v.left l.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) v.left e.left W.π).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) j W.π ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) W.π
  obtain ⟨A, et, sur⟩ := qrrMarkedChart W
  obtain ⟨C, p, a, hp, h⟩ := qrrMarkedSchemeModel W A.base A.toBase
  have h' := qrrFlowGRRScheme_indexPaste h v.left hv w
  obtain ⟨Q, ha, hb, hc⟩ := qrrFlowGRRScheme_indexPaste h' k hk i
  exact ⟨⟨A.base, A.baseCompact, A.baseQuasiSeparated, C, A.toBase, (a.vcomp v.left).vcomp k,
    p, hp, TwoCartesianSquareAt.mk Q ha hb hc⟩, et, sur⟩

/-- On a scheme model of the forgetful morphism the direct image of a generated
target bundle at marking zero is its index representative placed in degree zero. -/
theorem qrrFlowGRRScheme_indexPush {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (U : StableMapUniversalCurve F n β)
    (C T : Over B₀) [IsLocallyNoetherian T.left] (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (q : C.left ⟶ T.left) [IsProper q] [Flat q] (φ : StackOver.Hom (schemeOverStack C) M(F,n+1,β))
    (τ : StackOver.Hom (schemeOverStack T) M(F,n,β))
    (sq : IsTwoCartesian φ.left (schemeStackMap q) fg(F,n,β,stable).left τ.left)
    (A : ModEt[schemeStack F.scheme])
    (ha : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack F.scheme]) A)
    (hg : ∃ s : A.GeneratingSections, s.IsFiniteType)
    (E : StackFiniteLocallyFreeModule M(F,n,β).X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull (hM(F,n,β)).1 A)
    (N : C.left.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C.left N)
    (eN : (nativeZariskiModuleLift C.left).obj N ≅
      (moduleDirectImage (etaleZariskiRingedToposMorphism C.left)).obj
        ((modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism
          (φ.left ≫ (evaluationProductMorphism F (n+1) β).left ≫
            schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0))
          (schemeStack_isDeligneMumford F.scheme) (schemeStack_isDeligneMumford C.left))).obj A)) :
    Nonempty ((derivedPushforwardModules q).obj ((DerivedCategory.singleFunctor C.left.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor T.left.Modules 0).obj
        ((stackFiniteLocallyFree_pullback τ.left E).pullback ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).obj) := by
  obtain ⟨k, hk, ⟨i⟩, ⟨j⟩⟩ := qrrFlowGRRScheme_indexCurve stable U
  obtain ⟨B, het, hsur⟩ := qrrFlowGRRScheme_indexAtlas stable U k hk i
  obtain ⟨Q, h₁, h₂, h₃⟩ := qrrFlowGRRScheme_indexPaste sq k hk i
  let f : StackInGroupoids.Hom (schemeStack C.left) (schemeStack F.scheme) :=
    φ.left ≫ (evaluationProductMorphism F (n+1) β).left ≫
      schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
  let hC := schemeStack_isDeligneMumford C.left
  obtain ⟨a⟩ := qrrFlowGRRScheme_indexPull U B het hsur hC (g := τ.left) (k := φ.left.vcomp k)
    (q := schemeStackMap q) (TwoCartesianSquareAt.mk Q h₁ h₂ h₃) f
    (Bicategory.associator (B := SchPseudofunctor.{0}) φ.left k U.f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ.left j) A ha hg E e
  have : QuasiCompact T.hom := schemeStack_quasiCompact_of_isFiniteTypeStack T hT.2.2
  have : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace T.hom
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace q
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian q
  refine qrrFlowGRRScheme_indexReflect q N hN _
    ((stackFiniteLocallyFree_pullback τ.left E).pullback ⟨T.left, ⟨⟨𝟙 T.left⟩⟩⟩).property ?_
  let ψ := inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford F.scheme) hC
  let W := (modulePullback.{1} _ _ ψ).obj A
  have hW := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _ ψ ha
  have hqc : SheafOfModules.isQuasicoherent (Oet[schemeStack C.left]) W := by
    have : W.IsLocallyFree := hW.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree W
  have := (etaleZariskiQcEquivalenceData C.left).2.1 W hqc
  let b := (modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism C.left)).mapIso eN ≪≫
    asIso ((modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism C.left)).counit.app W)
  have : IsIso (nativeEtaleSingleComparison C.left 0 N) :=
    nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree N
      (nativeZariskiModuleLift_isFiniteLocallyFree N hN)
  have := nativeEtaleDerivedPushforwardComparison_isIso_single q N hN
  rw [← Stacks.Duality.derivedPushforward_eq_derivedPushforwardModules]
  exact asIso ((nativeEtaleDerivedPushforwardComparison q).app
    ((DerivedCategory.singleFunctor C.left.Modules 0).obj N)) ≪≫
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap q)
      (schemeStack_isDeligneMumford T.left) hC)).mapIso
        (asIso (nativeEtaleSingleComparison C.left 0 N) ≪≫
          (DerivedCategory.singleFunctor (ModEt[schemeStack C.left]) 0).mapIso b) ≪≫ a.symm

end HodgeAtoms
