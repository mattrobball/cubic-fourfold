module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.chow_pushforward_range_of_field_points_mem
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
public import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.slice_extension_point_over_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms

/-- In degree zero, for `n ≥ 1`, the descendant evaluation cycle of the psi-capped virtual class
of `M_{0,n}(Y,0)` is the push-forward along the small diagonal `Y → Y^n` of a rational Chow
class on `Y`. -/
theorem degreeZero_descendantCycle_diagonal
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : 1 ≤ n) (b : Fin n → ℕ) :
    let S := Spec (CommRingCat.of ℂ)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let M := stableMapDMRealization Y n 0
    let Yn := schemePower Y.over n
    let YnStack : StackOver S := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let hP := schemePower_projective_integral Y n
    letI : Yn.left.Over S := ⟨Yn.hom⟩
    letI : IsLocallyNoetherian Yn.left := hP.2.1
    letI : LocallyOfFiniteType Yn.hom := hP.2.2.2.1
    letI : LocallyOfFiniteType (Yn.left ↘ S) := hP.2.2.2.1
    letI : IsSeparated Yn.hom := hP.2.2.2.2.1
    letI : QuasiCompact Yn.hom := hP.2.2.2.2.2
    let diagonal := schemePowerLift Y.over n (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack YnStack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let hYn : IsSeparatedDMFiniteType YnStack := schemeStackOver_dm_ft Yn
    let hY : IsSeparatedDMFiniteType YStack := schemeStackOver_dm_ft Y.over
    let hYproper : dmFiniteTypeProperStacks.IsProperStack YStack :=
      schemeStackOver_isProper Y.over
    let hDiag : IsProperMorphismDMStacks hY hYn diagonalStack :=
      properDMStack_hom_isProper hY hYn hYproper diagonalStack
    let Mdata := stableMapDMRealization_properties.{0} Y n 0
    let hM : IsSeparatedDMFiniteType M :=
      ⟨Mdata.2.2.2.1, Mdata.2.2.2.2.1, Mdata.2.2.1⟩
    let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n 0
    let hEv : IsProperMorphismDMStacks hM hYn ev :=
      properDMStack_hom_isProper hM hYn Mdata.2.2.2.2.2 ev
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let k : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 0 +
      (n : ℤ) - 3 - ∑ i, (b i : ℤ)
    let eChow := (@HodgeAtoms.Stack.exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
      ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 k).choose
    ∃ z : rationalChowGroup YStack.X k,
      LinearMap.lTensor ℚ eChow.toAddMonoidHom.toIntLinearMap
        (chowProperPushforward ℂ k hY hYn diagonalStack hDiag z) =
        descendantEvaluationCycle Y n 0 b := by
  classical
  intro S YStack M Yn YnStack hP
  letI : Yn.left.Over S := ⟨Yn.hom⟩
  letI : IsLocallyNoetherian Yn.left := hP.2.1
  letI : LocallyOfFiniteType Yn.hom := hP.2.2.2.1
  letI : LocallyOfFiniteType (Yn.left ↘ S) := hP.2.2.2.1
  letI : IsSeparated Yn.hom := hP.2.2.2.2.1
  letI : QuasiCompact Yn.hom := hP.2.2.2.2.2
  let diagonal := schemePowerLift Y.over n (fun _ => 𝟙 Y.over)
  let diagonalStack : StackOver.Hom YStack YnStack :=
    StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
      change _ ≫ diagonal.left ≫ Yn.hom = _ ≫ Y.over.hom
      rw [Over.w diagonal])
  let hYn : IsSeparatedDMFiniteType YnStack := schemeStackOver_dm_ft Yn
  let hY : IsSeparatedDMFiniteType YStack := schemeStackOver_dm_ft Y.over
  let hYproper : dmFiniteTypeProperStacks.IsProperStack YStack :=
    schemeStackOver_isProper Y.over
  let hDiag : IsProperMorphismDMStacks hY hYn diagonalStack :=
    properDMStack_hom_isProper hY hYn hYproper diagonalStack
  let Mdata := stableMapDMRealization_properties.{0} Y n 0
  let hM : IsSeparatedDMFiniteType M :=
    ⟨Mdata.2.2.2.1, Mdata.2.2.2.2.1, Mdata.2.2.1⟩
  let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n 0
  let hEv : IsProperMorphismDMStacks hM hYn ev :=
    properDMStack_hom_isProper hM hYn Mdata.2.2.2.2.2 ev
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  let k : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 0 +
    (n : ℤ) - 3 - ∑ i, (b i : ℤ)
  letI : (degreeStableMapProperty Y n 0).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n 0
  -- The small diagonal is a closed immersion (as a section of a projection).
  let i0 : Fin n := ⟨0, by omega⟩
  have hcompd : diagonal.left ≫ WidePullback.π (fun _ : Fin n => Y.over.hom) i0 = 𝟙 Y.scheme := by
    change WidePullback.lift Y.over.hom (fun _ : Fin n => 𝟙 Y.scheme) _ ≫
      WidePullback.π (fun _ : Fin n => Y.over.hom) i0 = 𝟙 Y.scheme
    rw [WidePullback.lift_π]
  have hbaseSep : IsSeparated
      (WidePullback.π (fun _ : Fin n => Y.over.hom) i0 ≫ Y.over.hom) := by
    rw [WidePullback.π_arrow]
    change IsSeparated Yn.hom
    infer_instance
  haveI hsepProj : IsSeparated (WidePullback.π (fun _ : Fin n => Y.over.hom) i0) := by
    letI : IsSeparated
        (WidePullback.π (fun _ : Fin n => Y.over.hom) i0 ≫ Y.over.hom) := hbaseSep
    exact IsSeparated.of_comp
      (f := WidePullback.π (fun _ : Fin n => Y.over.hom) i0) (g := Y.over.hom)
  have hdiagClosed : IsClosedImmersion diagonal.left :=
    isClosedImmersion_of_isSeparated_section
      (WidePullback.π (fun _ : Fin n => Y.over.hom) i0) diagonal.left hcompd
  have hfDiag : HodgeAtoms.Stack.IsClosedImmersion (X := YStack.X) (Y := YnStack.X)
      diagonalStack.left :=
    schemeStackMap_isClosedImmersion diagonal.left
  obtain ⟨Ssub, e, heEquiv, hcompDiag, hchar⟩ :=
    closedSubstack_of_stackClosedImmersion diagonalStack hfDiag
  have hSsub : IsSeparatedDMFiniteType (Ssub.toStackOver YnStack) :=
    isSeparatedDMFiniteType_closedSubstack YnStack hYn Ssub
  -- Every integral closed substack of the stable-map stack maps into the diagonal.
  have himg : ∀ (a : StackFieldPoint M.X.toSchPseudofunctor),
      Ssub.objects.prop ⟨op a.S⟩ ((ev.left.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    let F := (degreeStableMapProperty Y n 0).fullsubcategory
    let x' : (sliceExtension F).obj ⟨op a.S⟩ := a.x
    obtain ⟨c, η, ⟨eSl⟩⟩ := sliceExtension_point_over_mk a.S x'
    let y0 : Over.mk c ⟶ Y.over := degreeEvaluationOver Y n 0 (Over.mk c) i0 η
    have hy : ∀ j : Fin n, degreeEvaluationOver Y n 0 (Over.mk c) j η = y0 :=
      fun j => degreeEvaluationOver_eq_of_class_zero Y n (Over.mk c) j i0 η
    have hfun : (fun j : Fin n => degreeEvaluationOver Y n 0 (Over.mk c) j η) =
        (fun _ : Fin n => y0) := funext hy
    have hlift : (schemePowerLift Y.over n
          (fun j : Fin n => degreeEvaluationOver Y n 0 (Over.mk c) j η)).left =
        y0.left ≫ diagonal.left := by
      rw [hfun]
      have h := congrArg (fun φ : Over.mk c ⟶ schemePower Y.over n => φ.left)
        (schemePowerLift_comp Y.over n y0 (fun _ : Fin n => (𝟙 Y.over)))
      simpa [diagonal, Category.comp_id] using h.symm
    have hpt_ev : pt (yoneda.obj Yn.left)
        ((ev.left.app ⟨op a.S⟩).toFunctor.obj a.x) =
        (schemePowerLift Y.over n
          (fun j : Fin n => degreeEvaluationOver Y n 0 (Over.mk c) j η)).left := by
      have hpt_iso : pt (yoneda.obj Yn.left)
          ((ev.left.app ⟨op a.S⟩).toFunctor.obj x') =
          pt (yoneda.obj Yn.left)
            ((ev.left.app ⟨op a.S⟩).toFunctor.obj ((inclFibre (F := F) a.S c).obj η)) := by
        let eImg := ((ev.left.app ⟨op a.S⟩).toFunctor).mapIso eSl
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Yn.left) eImg.hom
      exact hpt_iso.trans (evaluationProductMorphism_onFamily Y n 0 a.S c η)
    let yOver : YStack.X.toSchPseudofunctor.obj ⟨op a.S⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y.scheme) (op a.S)).symm y0.left
    have hpt_diag : pt (yoneda.obj Yn.left)
        ((diagonalStack.left.app ⟨op a.S⟩).toFunctor.obj yOver) =
        y0.left ≫ diagonal.left := by
      change pt (yoneda.obj Yn.left)
        (((schemeStackMap diagonal.left).app ⟨op a.S⟩).toFunctor.obj yOver) = _
      rw [schemeStackMap_app_obj_point diagonal.left y0.left]
      exact Equiv.apply_symm_apply _ _
    have hobj : (diagonalStack.left.app ⟨op a.S⟩).toFunctor.obj yOver =
        (ev.left.app ⟨op a.S⟩).toFunctor.obj a.x := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Yn.left)
        (op a.S)).injective
      exact hpt_diag.trans (hlift.symm.trans hpt_ev.symm)
    exact (hchar a.S ((ev.left.app ⟨op a.S⟩).toFunctor.obj a.x)).2
      ⟨yOver, ⟨eqToIso hobj⟩⟩
  obtain ⟨zS, hzS⟩ := HodgeAtoms.chowProperPushforward_range_of_fieldPoints_mem
    hM hYn ev hEv Ssub hSsub himg k (descendantPsiCapClass Y n 0 b k)
  -- Transfer the class from the closed substack to `Y` along the inverse equivalence.
  obtain ⟨e', he'Equiv, ⟨hcell₁⟩, ⟨hcell₂⟩⟩ :=
    HodgeAtoms.Stack.StackOver.exists_inverse_of_isFiberwiseEquiv e heEquiv
  have he'Props := equiv_isProper_flat_pureDimensionZero hSsub hY e' he'Equiv
  have he'Proper : IsProperMorphismDMStacks hSsub hY e' := he'Props.1
  have heProps := equiv_isProper_flat_pureDimensionZero hY hSsub e heEquiv
  have heProper : IsProperMorphismDMStacks hY hSsub e := heProps.1
  let z : rationalChowGroup YStack.X k :=
    chowProperPushforward ℂ k hSsub hY e' he'Proper zS
  have hidProper : IsProperMorphismDMStacks hY hY (𝟙 (StackOver.toOver YStack)) :=
    dmStackProperIdentity YStack hY
  have hidProperS : IsProperMorphismDMStacks hSsub hSsub
      (𝟙 (StackOver.toOver (Ssub.toStackOver YnStack))) :=
    dmStackProperIdentity (Ssub.toStackOver YnStack) hSsub
  have hePush : chowProperPushforward ℂ k hY hSsub e heProper z = zS := by
    have hcompEq := chowProperPushforward_comp_eq_of_iso hSsub hY hSsub
      e' e (𝟙 (StackOver.toOver (Ssub.toStackOver YnStack))) he'Proper heProper hidProperS
      ⟨hcell₁⟩ k
    have hidEq : chowProperPushforward ℂ k hSsub hSsub
        (𝟙 (StackOver.toOver (Ssub.toStackOver YnStack))) hidProperS = LinearMap.id :=
      (chowProperPushforward_id ℂ k hSsub).2
    have h1 := LinearMap.congr_fun (hcompEq.symm.trans hidEq) zS
    exact h1
  have hDiagComp :
      chowProperPushforward ℂ k hY hYn diagonalStack hDiag =
        (chowProperPushforward ℂ k hSsub hYn (Ssub.inclusionOver YnStack)
          (closedSubstack_inclusionOver_isProper hYn Ssub hSsub)).comp
          (chowProperPushforward ℂ k hY hSsub e heProper) := by
    refine chowProperPushforward_comp_eq_of_iso hY hSsub hYn
      e (Ssub.inclusionOver YnStack) diagonalStack heProper
      (closedSubstack_inclusionOver_isProper hYn Ssub hSsub) hDiag ?_ k
    exact ⟨eqToIso (congrArg (fun φ : StackOver.Hom YStack YnStack => φ.left) hcompDiag)⟩
  refine ⟨z, ?_⟩
  have hpushDiag :
      chowProperPushforward ℂ k hY hYn diagonalStack hDiag z =
        chowProperPushforward ℂ k hM hYn ev hEv
          (descendantPsiCapClass Y n 0 b k) := by
    rw [hDiagComp, LinearMap.comp_apply]
    rw [show chowProperPushforward ℂ k hY hSsub e heProper z = zS from hePush]
    exact hzS
  rw [hpushDiag, descendantEvaluationCycle_eq Y n 0 b]

end HodgeAtoms
