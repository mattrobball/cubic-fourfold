module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- An étale comparison with a section cotangent module determines the line
on the identity test of a scheme stack. -/
private theorem schemeStack_line_of_section_iso {T P : Scheme.{0}} (π : P ⟶ T) (σ : T ⟶ P)
    (B : StackFiniteLocallyFreeModule (schemeStack T))
    (hN : TauCeti.SheafOfModules.IsInvertible
      (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine π σ))
    (e : stackFiniteLocallyFree_toEtale B ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack T)).inv).obj
        (stackSectionCotangentModule (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford P) (schemeStackMap π) (schemeStackMap σ))) :
    Nonempty ((B.pullback ⟨T, ⟨⟨𝟙 T⟩⟩⟩).obj ≅
      HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine π σ) := by
  obtain ⟨a⟩ := stackSectionCotangent_iso_normalChartEtaleModule π σ
  refine stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule T
    (schemeStack_isDeligneMumford T) B _ ⟨inferInstance, inferInstance⟩ ?_
  let S := schemeStack T
  have hcomp : SheafOfModules.restrictScalars.{1} (structureSheafComparison S).inv ⋙
      SheafOfModules.restrictScalars.{1} (structureSheafComparison S).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have c := (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison S).hom).mapIso e
  rw [← Functor.comp_obj, hcomp, Functor.id_obj] at c
  exact c ≪≫ a

set_option backward.isDefEq.respectTransparency false in
/-- The pulled back first cotangent module is represented by the marked scheme cotangent line. -/
@[blueprint "psi_line_scheme_comparison"]
theorem psiLineSchemeComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let X : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
    let M := stableMapDMRealization Y (n + 1) β
    ∀ (hX : IsSeparatedDMFiniteType X) (hM : IsSeparatedDMFiniteType M)
      (L : StackOver.Hom X M)
      (η : (degreeStableMapProperty Y (n + 1) β).fullsubcategory.obj ⟨op C⟩),
      Nonempty ((L.left.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
          HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
            (F := (degreeStableMapProperty Y (n + 1) β).fullsubcategory) C.hom η) →
      ∃ B : StackFiniteLocallyFreeModule (schemeStack C.left),
      (∀ (x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (B.pullback x).rank t = 1) ∧
      TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (schemeStack C.left).toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B) ∧
      Nonempty ((B.pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅
        HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine η.obj.of.obj.curve.toBase
          (η.obj.of.obj.curve.marking 0)) ∧
      Nonempty (rationalSectionPullbackTarget L.left hX.1 hM.1
        (stableMapPsiPowerCotangentModule Y (n + 1) β hM.1
          (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM.1) 0) ≅
        stackFiniteLocallyFree_toEtale B) := by
  intro X M hX hM L η hL
  let p := chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM.1
  let curve := η.obj.of.obj.curve
  obtain ⟨g, cart, sections⟩ :=
    stableMap_curve_twoCartesian_and_section Y (n + 1) β C hM.1 p L.left η hL
  obtain ⟨ht⟩ := sections 0
  obtain ⟨e⟩ := section_pullback_cotangent p 0 hX.1
    (schemeStack_isDeligneMumford curve.total) L.left (schemeStackMap curve.toBase)
    g cart (schemeStackMap (curve.marking 0)) ht
  let F := stableMapPsiPowerCotangentModule Y (n + 1) β hM.1 p 0
  have hi := isInvertible_rationalSectionPullbackTarget L.left hX.1 hM.1 F
    (stableMapPsiPowerCotangentModule_isInvertible Y (n + 1) β hM.1 p 0)
  obtain ⟨B, hB, ⟨b⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hX.1
    (rationalSectionPullbackTarget L.left hX.1 hM.1 F) 1
    (etaleModuleHasRank_one_of_isInvertible _ (hMInv := hi))
  refine ⟨B, hB, TauCeti.SheafOfModules.IsInvertible.of_iso b.symm (h := hi), ?_, ⟨b.symm⟩⟩
  exact schemeStack_line_of_section_iso curve.toBase (curve.marking 0) B
    (gwMarkedSectionCotangentLine_isInvertible_ofPointed curve 0) (b ≪≫ e)

end HodgeAtoms.Stack
