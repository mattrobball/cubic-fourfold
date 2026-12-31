module

import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.general.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A bundle chart over an étale atlas and the induced charts of two closed immersions. -/
theorem coneSpecialization_towerAtlas {S : Scheme.{u}} {W Z : StackOver S}
    {w : StackOver.Hom W Z} (hZ : IsSeparatedDMFiniteType Z)
    {r : ℕ} {Q : StackFiniteLocallyFreeModule Z.X}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection Z.X hZ.1 r Q)
    {z : StackInGroupoids.Hom W.X D.total}
    (hw : IsClosedImmersion w.left) (hz : IsClosedImmersion z) :
    ∃ (B : ClosedBaseChangeChart w.left) (A : ClosedBaseChangeChart z)
      (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
      (j₁ : StackInGroupoids.Hom (schemeStack A.u.base) W.X),
      IsRepresentableWith (HoldsViaSome @Etale) B.t ∧
      IsRepresentableWith (HoldsViaSome @Smooth) B.t ∧
      IsRepresentableWith (HoldsViaSome @Etale) A.t ∧
      IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
      IsRepresentableWith (HoldsViaSome @Etale) j₁ ∧
      IsRepresentableWith (HoldsViaSome @Surjective) j₁ ∧
      (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber ∧
      (j₁.app ⟨op A.u.base⟩).toFunctor.obj ⟨⟨𝟙 A.u.base⟩⟩ = A.u.fiber ∧
      Nonempty ((map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t) := by
  have sm {X : StackInGroupoids.{u}} {Q : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack Q) X}
      (h : IsRepresentableWith (HoldsViaSome @Etale) t) :
      IsRepresentableWith (HoldsViaSome @Smooth) t := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, ρ, hρ⟩ := h₃ T t
    have := hρ
    exact ⟨R, ρ, inferInstance⟩
  obtain ⟨T, t₀, ht₀, hs₀⟩ := hZ.1.exists_etale_atlas
  obtain ⟨U, i, j, hi, hT⟩ := exists_scheme_closed_chart w.left hw t₀
  obtain ⟨c₀, hc₀, hc₀t⟩ := hT.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c₀.base) := hc₀ ▸ hi
  let B : ClosedBaseChangeChart w.left :=
    { T := T, t := t₀, u := schemePointObject j, arrow := c₀, closed := hcl, cartesian := hc₀t }
  obtain ⟨R, hR, -⟩ := bundle_spaceRep D.toBundleTotalGeography B.T B.t
  let Y := (MorphismProperty.Over.forget _ _ B.T).obj
    ((totalSpaceScheme B.T).obj (Q.pullback (schemePointObject B.t)))
  let a : yoneda.obj Y.left ⟶ R.space := eqToHom hR.symm
  have : IsIso a := by unfold a; infer_instance
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let p₀ : StackInGroupoids.Hom (schemeStack Y.left) (ofAlgSpace V) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp₀ := atlas_isRepresentable_public V a (Spaces.EtaleAtlas.of_isIso a)
  let eR := R.bicategoricalEquivalence
  have hpE := (isRepresentableWith_vcomp_equivalence_hom_iff _ eR p₀).1 hp₀.1
  have hpS := (isRepresentableWith_vcomp_equivalence_hom_iff _ eR p₀).1 hp₀.2
  let pP : StackInGroupoids.Hom (schemeStack Y.left) (twoFibreProductStack D.proj B.t) := p₀.vcomp eR.hom
  let fst : StackInGroupoids.Hom (twoFibreProductStack D.proj B.t) D.total :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} D.proj B.t
  let snd : StackInGroupoids.Hom (twoFibreProductStack D.proj B.t) (schemeStack B.T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} D.proj B.t
  let t₁ : StackInGroupoids.Hom (schemeStack Y.left) D.total := pP.vcomp fst
  have ht₁_et : IsRepresentableWith (HoldsViaSome @Etale) t₁ :=
    compositionRepresentableEtale pP fst hpE
      (isRepresentableEtale_twoFiberProduct_fst ht₀ D.total.isGroupoid D.proj)
  have ht₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) t₁ :=
    compositionRepresentableSurjective pP fst hpE hpS
      (twoFiberProductFst_isRepresentableWith_gen D.proj B.t D.total.isGroupoid
        (schemeStack B.T).isGroupoid hs₀)
  obtain ⟨r_sch, hr_sch, -⟩ := schemeStackHom_representation (pP.vcomp snd)
  obtain ⟨θ_PB⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian D.proj B.t).twoCell
  let eZ : @Iso ((schemeStack Y.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t₁.vcomp D.proj) ((schemeStackMap r_sch).vcomp B.t) :=
    eqToIso (strongTrans_vcomp_assoc pP fst D.proj) ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack Y.left).toSchPseudofunctor
        (twoFibreProductStack D.proj B.t).toSchPseudofunctor Z.X.toSchPseudofunctor pP _ _ θ_PB ≪≫
      eqToIso (strongTrans_vcomp_assoc pP snd B.t).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack Y.left).toSchPseudofunctor
        (schemeStack B.T).toSchPseudofunctor Z.X.toSchPseudofunctor _ _ (eqToIso hr_sch) B.t
  let pt : ∀ (P : Scheme.{u}), (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
    fun P => ⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩
  let gZ : (map D.proj).obj (schemePointObject t₁) ⟶ schemePointObject B.t :=
    (coGrothendieckMapIso eZ).hom.app (pt Y.left) ≫ evalArrow B.t r_sch
  obtain ⟨U₁, i₁, j₁, hi₁, hT₁⟩ := exists_scheme_closed_chart z hz t₁
  obtain ⟨c₁, hc₁, hc₁t⟩ := hT₁.exists_terminal_arrow
  have hcl₁ : AlgebraicGeometry.IsClosedImmersion (show U₁ ⟶ Y.left from c₁.base) := hc₁ ▸ hi₁
  let B₁ : ClosedBaseChangeChart z :=
    { T := Y.left, t := t₁, u := schemePointObject j₁, arrow := c₁, closed := hcl₁, cartesian := hc₁t }
  have hj₁_et : IsRepresentableWith (HoldsViaSome @Etale) j₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₁ ht₁_et
  have hj₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) j₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₁ ht₁_surj
  exact ⟨B, B₁, j, j₁, ht₀, sm ht₀, ht₁_et, sm ht₁_et, hj₁_et, hj₁_surj, rfl, rfl, ⟨gZ⟩⟩
end HodgeAtoms.Stack
