module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.inverse_image_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.direct_image_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)

set_option quotPrecheck false in
local notation "Jet" T:max =>
  etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

/-- A square-zero thickening of schemes induces an equivalence on the direct-image functor
of the associated geometric morphism of small étale topoi. -/
theorem affineObstruction_thickening_equivalence {U W : Scheme.{u}} (i : U ⟶ W)
    (hi : IsSquareZeroThickening i) :
    (Morph i).geometric.R.IsEquivalence := by
  haveI hci : IsClosedImmersion i := hi.1
  have hsurj : Function.Surjective i.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker i ⟨2, hi.2⟩).surj
  rw [inducedEtaleRingedToposMorphism_geometric]
  let geom := inducedEtaleGeometricMorphism (schemeStackMap i)
    (schemeStack_isDeligneMumford W) (schemeStack_isDeligneMumford U)
  haveI hUH := Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective i hsurj
  haveI : (Scheme.Hom.smallEtaleBaseChange i).IsDenseSubsite W.smallEtaleTopology
      U.smallEtaleTopology :=
    Stacks.EtaleCohomology.isDenseSubsite_of_universalHomeomorphism i
  let F : (T : Scheme.{u}) → T.Etale ⥤
      AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor := fun T =>
    schemeEtaleComparisonFunctor T ⋙ inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)
  have hdense : ∀ T : Scheme.{u}, (F T).IsDenseSubsite T.smallEtaleTopology (Jet T) := by
    intro T
    have : (schemeEtaleComparisonFunctor T).IsDenseSubsite T.smallEtaleTopology
        (schemeObjectSite (schemeStack T).toSchPseudofunctor) :=
      schemeEtaleComparison_denseSubsite T
    have : (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
          Q.object)).IsDenseSubsite (schemeObjectSite (schemeStack T).toSchPseudofunctor)
        (Jet T) :=
      schemeChartsDense (AlgSpace.ofScheme.obj T)
    exact Stacks.CategoryTheory.Functor.isDenseSubsite_comp T.smallEtaleTopology
      (schemeObjectSite (schemeStack T).toSchPseudofunctor) (Jet T)
      (schemeEtaleComparisonFunctor T)
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
        Q.object))
  have := hdense U
  have := hdense W
  have : (F U).IsContinuous U.smallEtaleTopology (Jet U) := inferInstance
  have : (F W).IsContinuous W.smallEtaleTopology (Jet W) := inferInstance
  have hF : ((F U).sheafPushforwardContinuous (Type (u + 1)) U.smallEtaleTopology
      (Jet U)).IsEquivalence := inferInstance
  have hF' : ((F W).sheafPushforwardContinuous (Type (u + 1)) W.smallEtaleTopology
      (Jet W)).IsEquivalence := inferInstance
  have hR : geom.R.IsEquivalence := by
    obtain ⟨pt, hpt, -, hbij⟩ :=
      inducedEtaleInverseImage_points (schemeStackMap i)
        (schemeStack_isDeligneMumford W) (schemeStack_isDeligneMumford U)
    have hs : ∀ E : W.Etale, ∃ s : (sectionPairPresheaf (schemeStackMap i) ((F W).obj E)
          (schemeStack_isDeligneMumford W) (schemeStack_isDeligneMumford U)).obj
            (op ((F U).obj (i.smallEtaleBaseChange.obj E))),
        s.1 = AlgSpace.ofScheme.map (pullback.fst E.hom i) ∧
          ∀ V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor,
            Function.Bijective (fun a : V ⟶ (F U).obj (i.smallEtaleBaseChange.obj E) =>
              (sectionPairPresheaf (schemeStackMap i) ((F W).obj E)
                (schemeStack_isDeligneMumford W)
                (schemeStack_isDeligneMumford U)).map a.op s) := by
      intro E
      obtain ⟨⟨s, hs⟩, huniv⟩ := schemeChart_sectionPair_universal i E
        (i.smallEtaleBaseChange.obj E) (pullback.fst E.hom i) (IsPullback.of_hasPullback E.hom i)
      exact ⟨s, hs, huniv s hs⟩
    choose s hs hu using hs
    have hp : ∀ {E₁ E₂ : W.Etale} (k : E₁ ⟶ E₂),
        (geom.L.obj ((presheafToSheaf (Jet W) (Type (u + 1))).obj
            (yoneda.obj ((F W).obj E₂)))).obj.map
            ((F U).map (i.smallEtaleBaseChange.map k)).op (pt _ _ (s E₂)) =
          (geom.L.map ((presheafToSheaf (Jet W) (Type (u + 1))).map
            (yoneda.map ((F W).map k)))).hom.app
              (op ((F U).obj (i.smallEtaleBaseChange.obj E₁))) (pt _ _ (s E₁)) := by
      intro E₁ E₂ k
      have hpair : (sectionPairPresheaf (schemeStackMap i) ((F W).obj E₂)
            (schemeStack_isDeligneMumford W) (schemeStack_isDeligneMumford U)).map
              ((F U).map (i.smallEtaleBaseChange.map k)).op (s E₂) =
          ((sectionPairFunctor (schemeStackMap i) (schemeStack_isDeligneMumford W)
            (schemeStack_isDeligneMumford U)).map ((F W).map k)).hom.app _ (s E₁) := by
        refine schemeSectionPair_ext i _ _ _ _ ?_
        refine (sectionPairPresheaf_map_fst _ _ _ _ _ _).trans
          (Eq.trans ?_ (sectionPairFunctor_map_fst _ _ _ _ _ _).symm)
        rw [hs, hs]
        change AlgSpace.ofScheme.map (i.smallEtaleBaseChange.map k).left ≫
            AlgSpace.ofScheme.map (pullback.fst E₂.hom i) =
          AlgSpace.ofScheme.map (pullback.fst E₁.hom i) ≫ AlgSpace.ofScheme.map k.left
        exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
          ((congrArg AlgSpace.ofScheme.map (i.smallEtaleBaseChange_map_left_fst k)).trans
            (AlgSpace.ofScheme.map_comp _ _))
      exact hpt _ _ _ _ ((F W).map k) ((F U).map (i.smallEtaleBaseChange.map k))
        (s E₂) (s E₁) hpair
    exact geometricMorphism_directImage_isEquivalence_of_points
      (J₀ := W.smallEtaleTopology) (K₀ := U.smallEtaleTopology) geom (F W) (F U)
      i.smallEtaleBaseChange (fun E => pt _ _ (s E)) hp
      (fun E G => hbij _ _ (s E) (hu E) G)
  exact hR

end HodgeAtoms.Stack
