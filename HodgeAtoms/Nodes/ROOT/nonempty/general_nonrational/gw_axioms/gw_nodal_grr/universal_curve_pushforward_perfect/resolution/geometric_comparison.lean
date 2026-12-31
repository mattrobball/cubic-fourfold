module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_iso_of_point_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.ordinary_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.yoneda_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.geometric_fibre.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public section

open CategoryTheory Opposite Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false in
/-- On any geometric point, the push-pull of a generated bundle is the
ordinary direct image on a stable curve of the prescribed class. -/
theorem universalCurvePushPull_geometricPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K] [IsAlgClosed K]
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X)
    (F : SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType) :
    ∃ (g : Spec (.of K) ⟶ Spec (.of ℂ))
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩),
      homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β ∧
      let D := ξ.of.obj.curve.total
      let d : ξ.of.obj.curve.total ⟶ Spec (.of K) := ξ.of.obj.curve.toBase
      let f : ξ.of.obj.curve.total ⟶ Y.scheme := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
      let hM := (stableMapDMRealization_dm Y n β).1
      let hD := schemeStack_isDeligneMumford D
      let hT := schemeStack_isDeligneMumford (Spec (.of K))
      Nonempty ((modulePullback _ _ (inducedEtaleRingedToposMorphism x hM hT)).obj
        (U.pushPull hM F) ≅
        (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap d) hT hD)).obj
          ((modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford Y.scheme) hD)).obj F)) := by
  let z : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := (schemePointObject x).fiber
  let g := (stableMapDMRealization Y n β).str z
  obtain ⟨v, hv⟩ := (((stableMapDMRealization_properties.{0} Y n β).1 (Spec (.of K)) g).2 z).mp rfl
  have := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let ξ := v.obj
  refine ⟨g, ξ, (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n
    (Over.mk g) ξ β).mpr (degreeStableMapProperty_degree v.property), ?_⟩
  obtain ⟨Rel, ex, uniq, congr, inj, res, surj, hov, eval⟩ :=
    exists_pointRelation_of_geometricPoint Y n β U K g ξ x v rfl hv
  obtain ⟨R, _⟩ := U.geometricFibre K x
  let d : ξ.of.obj.curve.total ⟶ Spec (.of K) := ξ.of.obj.curve.toBase
  let f : ξ.of.obj.curve.total ⟶ Y.scheme := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
  obtain ⟨i, _, hi⟩ := R.exists_iso_yoneda_of_pointRelation d Rel ex uniq congr inj res surj hov
  obtain ⟨e, ⟨hd⟩, ⟨hf⟩⟩ := SpaceRep.exists_equivalent_fibre_of_yoneda
    (U := U.curve) (M := (stableMapDMRealization Y n β).X) R U.f d f i
    (fun W t => hov W _ _ (hi W t)) (fun W t => eval W _ _ (hi W t))
  exact universalCurvePushPull_of_equivalent_fibre U x d f e hd hf F hF hg

end HodgeAtoms.Stack
