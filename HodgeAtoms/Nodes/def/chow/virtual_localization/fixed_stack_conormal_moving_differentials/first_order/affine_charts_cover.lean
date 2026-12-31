module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.charts_cover_component
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

/-- A closed substack of a Deligne-Mumford stack is covered by the sources of Cartesian charts with
affine targets. -/
@[blueprint "HodgeAtoms.exists_affine_cartesianCharts_cover"]
theorem exists_affine_cartesianCharts_cover {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hi : Stack.IsClosedImmersion i) (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) :
    ∃ (J : Type u) (c : J → RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)),
      (etaleTopology F.toSchPseudofunctor).CoversTop (fun a : J => (c a).source.object) ∧
      ∀ a, IsDmCartesianChart (c a) ∧ IsAffine (c a).target.U := by
  obtain ⟨UX, tX, htX_et, htX_surj⟩ := hX.exists_etale_atlas
  obtain ⟨UF, tF, htF_et, htF_surj⟩ := hF.exists_etale_atlas
  -- affine opens of the atlas of X
  let ι : Type u := UX.affineOpens
  let W : ι → Scheme.{u} := fun V => V.1.toScheme
  let f : ∀ V : ι, W V ⟶ UX := fun V => V.1.ι
  let p : ∀ V : ι, StackInGroupoids.Hom (schemeStack (W V)) X := fun V =>
    (schemeStackMap (f V)).vcomp tX
  have hf_et : ∀ V : ι, Etale (f V) := fun V => inferInstance
  have hp_rep : ∀ V : ι, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (f V)) := by
    intro V
    have hpre : MorphismProperty.presheaf @Etale (yoneda.map (f V)) :=
      MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableEtale_of_presheaf
      (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj UX) (yoneda.map (f V)) hpre
  have hp : ∀ V : ι, IsRepresentableWith (HoldsViaSome @Etale) (p V) := fun V =>
    compositionRepresentableEtale (schemeStackMap (f V)) tX (hp_rep V) htX_et
  let Wt : ∀ V : ι, SchemeChartEtaleObjectData X.toSchPseudofunctor := fun V =>
    ⟨⟨AlgSpace.ofScheme.obj (W V), p V, hp V⟩, W V, Iso.refl _⟩
  have hex : ∀ V : ι, ∃ c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX),
      c.target = Wt V ∧ IsDmCartesianChart c := fun V =>
    (isClosedImmersion_dmCartesianChart (i := i) (hF := hF) (hX := hX) hi).1 (Wt V)
  choose c hc_tgt hc_cart using hex
  -- joint point lifting for the affine charts p V of X
  have hjointX : ∀ (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (V : ι) (R : SpaceRep (p V) s) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T s x
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) tX :=
      ⟨htX_et.1, htX_et.2.1, fun T' t' => by
        obtain ⟨R', π', hπ'⟩ := htX_et.2.2 T' t'
        haveI := hπ'
        exact ⟨R', π', inferInstance⟩⟩
    let AX : SmoothAtlas X.toSchPseudofunctor := ⟨UX, tX, hsmooth, htX_surj⟩
    obtain ⟨a, ha⟩ := smoothAtlas_pointOfScheme_surjective X AX (StackPoints.ofScheme s x)
    have ha' : StackPoints.ofScheme tX a = StackPoints.ofScheme s x := by
      simpa [dmFiniteTypeProperStacks_pointOfScheme] using ha
    obtain ⟨_, ⟨W0, hW0, rfl⟩, haW0, -⟩ :=
      UX.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ a) isOpen_univ
    let V : ι := ⟨W0, hW0⟩
    obtain ⟨L, hL, ga, gb, hga, hgb, ⟨e⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint tX s a x ha'
    have hrange : Set.range ga ⊆ Set.range (f V) := by
      rintro _ ⟨l, rfl⟩
      rw [hga l]
      exact ⟨⟨a, haW0⟩, rfl⟩
    let lift1 : L ⟶ W V := IsOpenImmersion.lift (f V) ga hrange
    have hlift : lift1 ≫ f V = ga := IsOpenImmersion.lift_fac (f V) ga hrange
    obtain ⟨R0, -⟩ := (hp V).2.2 T s
    have hpt : ((p V).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk lift1)) =
        (tX.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk ga)) := by
      show (tX.app ⟨op L⟩).toFunctor.obj
          (((schemeStackMap (f V)).app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk lift1))) = _
      rw [show (ULift.up (Discrete.mk lift1) :
            (schemeStack (W V)).toSchPseudofunctor.obj ⟨op L⟩) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (W V)) (op L)).symm lift1 from rfl,
        schemeStackMap_app_obj_point,
        show (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UX) (op L)).symm
            (lift1 ≫ f V) = ULift.up (Discrete.mk (lift1 ≫ f V)) from rfl, hlift]
    let c : CategoricalPullback ((p V).app ⟨op L⟩).toFunctor (s.app ⟨op L⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk lift1), ULift.up (Discrete.mk gb), eqToIso hpt ≪≫ e⟩
    refine ⟨V, R0, Points.mk ⟨L, hL, R0.pointOf c⟩, ?_⟩
    show Points.map R0.toBase (Points.mk ⟨L, hL, R0.pointOf c⟩) = schemePoint T x
    rw [Points.map_mk, SpaceRep.toBase_pointOf]
    have hc_snd : c.snd = ULift.up (Discrete.mk gb) := rfl
    rw [hc_snd]
    have hobjEquiv : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L)
        (ULift.up (Discrete.mk gb)) = gb := rfl
    rw [hobjEquiv, schemePoint_eq, points_mk_eq_iff]
    have hL' := hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    letI := hK.toField
    have hsub := isSpecOfField_subsingleton hL'
    haveI := hsub.1
    obtain ⟨l0⟩ := hsub.2
    have ht' : (eK.inv ≫ gb) (IsLocalRing.closedPoint K) = x := by
      have h1 : eK.inv (IsLocalRing.closedPoint K) = l0 := Subsingleton.elim _ _
      show gb (eK.inv (IsLocalRing.closedPoint K)) = x
      rw [h1, hgb l0]
    subst ht'
    have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T
      (eK.inv ≫ gb)
    refine ⟨L, hL', 𝟙 L,
      eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ gb))), ?_⟩
    have hcomp : (eK.hom ≫ Spec.map
          (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ gb)))) ≫
          T.fromSpecResidueField ((eK.inv ≫ gb) (IsLocalRing.closedPoint K)) = gb := by
      calc (eK.hom ≫ Spec.map
              (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ gb)))) ≫
              T.fromSpecResidueField ((eK.inv ≫ gb) (IsLocalRing.closedPoint K))
          = eK.hom ≫ (Spec.map
              (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ gb))) ≫
              T.fromSpecResidueField ((eK.inv ≫ gb) (IsLocalRing.closedPoint K))) :=
            CategoryTheory.Category.assoc _ _ _
        _ = eK.hom ≫ (eK.inv ≫ gb) := congrArg (fun φ => eK.hom ≫ φ) hdesc
        _ = gb := by rw [← CategoryTheory.Category.assoc, eK.hom_inv_id, CategoryTheory.Category.id_comp]
    show (𝟙 L) ≫ gb =
      (eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ gb)))) ≫
        T.fromSpecResidueField ((eK.inv ≫ gb) (IsLocalRing.closedPoint K))
    rw [CategoryTheory.Category.id_comp, hcomp]
  -- pullback schemes B V over UF
  let sF : StackInGroupoids.Hom (schemeStack UF) X := tF.vcomp i
  have hrep : ∀ V : ι, ∃ (R : SpaceRep (p V) sF) (π : EtalePresentation R.space),
      Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro V
    obtain ⟨R, hR⟩ := (hp V).2.2 UF sF
    obtain ⟨π, hπ⟩ := hR
    exact ⟨R, π, hπ⟩
  choose R π hπ using hrep
  let B : ι → Scheme.{u} := fun V => (π V).U
  let e : ∀ V : ι, B V ⟶ UF := fun V => yoneda.preimage ((π V).a ≫ (R V).toBase)
  let q0 : ∀ V : ι, B V ⟶ W V := fun V => yoneda.preimage ((π V).a ≫ (R V).toSource)
  have he : ∀ V : ι, Etale (e V) := fun V => hπ V
  have hq0 : ∀ V : ι, Nonempty (((tF.vcomp i).app ⟨op (B V)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (e V))) ≅
      ((p V).app ⟨op (B V)⟩).toFunctor.obj (ULift.up (Discrete.mk (q0 V)))) := by
    intro V
    let r : (R V).space.obj (op (B V)) :=
      (π V).a.app (op (B V)) (𝟙 (B V))
    have hsrc : (R V).toSource.app (op (B V)) r = q0 V := by
      have h1 : (π V).a ≫ (R V).toSource = yoneda.map (q0 V) := (yoneda.map_preimage _).symm
      show ((π V).a ≫ (R V).toSource).app (op (B V)) (𝟙 (B V)) = _
      rw [h1]
      exact congrArg (fun φ : B V ⟶ W V => φ) (CategoryTheory.Category.id_comp (q0 V))
    have hbase : (R V).toBase.app (op (B V)) r = e V := by
      have h1 : (π V).a ≫ (R V).toBase = yoneda.map (e V) := (yoneda.map_preimage _).symm
      show ((π V).a ≫ (R V).toBase).app (op (B V)) (𝟙 (B V)) = _
      rw [h1]
      exact congrArg (fun φ : B V ⟶ UF => φ) (CategoryTheory.Category.id_comp (e V))
    have hfst : ((R V).objOf r).fst = ULift.up (Discrete.mk (q0 V)) := by
      rw [SpaceRep.objOf_fst, schemePt_ext hsrc, schemePt_eq_mk]
    have hsnd : ((R V).objOf r).snd = ULift.up (Discrete.mk (e V)) := by
      rw [SpaceRep.objOf_snd, schemePt_ext hbase, schemePt_eq_mk]
    exact ⟨((sF.app ⟨op (B V)⟩).toFunctor.mapIso (eqToIso hsnd)).symm ≪≫
      ((R V).objOf r).iso.symm ≪≫
      ((p V).app ⟨op (B V)⟩).toFunctor.mapIso (eqToIso hfst)⟩
  have hqex : ∀ V : ι, ∃ qq : B V ⟶ (c V).target.U,
      Nonempty (((tF.vcomp i).app ⟨op (B V)⟩).toFunctor.obj (ULift.up (Discrete.mk (e V))) ≅
        (((c V).target.toX).app ⟨op (B V)⟩).toFunctor.obj (ULift.up (Discrete.mk qq))) := by
    intro V
    rw [hc_tgt V]
    exact ⟨q0 V, hq0 V⟩
  choose q hq using hqex
  have hmem : ∀ x : UF, ∃ V : ι, x ∈ Set.range (e V) := by
    intro x0
    obtain ⟨V, R', y', hy'⟩ := hjointX UF sF x0
    obtain ⟨eiso, heiso⟩ := space_representation_iso_over_base (R V) R'
    have hy0 : Points.map (R V).toBase (Points.map eiso.inv y') = schemePoint UF x0 := by
      rw [← pointsMap_comp]
      have h1 : eiso.inv ≫ (R V).toBase = R'.toBase := by
        rw [← heiso, ← CategoryTheory.Category.assoc, eiso.inv_hom_id,
          CategoryTheory.Category.id_comp]
      rw [h1]
      exact hy'
    obtain ⟨u, hu⟩ := etaleAtlas_points_surjective (π V).a (π V).isEtaleAtlas
      (Points.map eiso.inv y')
    refine ⟨V, u, ?_⟩
    have hgR_eq : yoneda.map (e V) = (π V).a ≫ (R V).toBase := yoneda.map_preimage _
    apply schemePoint_injective UF
    rw [← schemePoint_map, hgR_eq, pointsMap_comp,
      show Points.map (π V).a (schemePoint (B V) u) = Points.map eiso.inv y' from hu]
    exact hy0
  refine ⟨ι, c, cartesianCharts_coversTop_of_atlas (i := i) (hF := hF) (hX := hX)
    tF htF_et htF_surj B e he hmem c hc_cart q hq, fun V => ⟨hc_cart V, ?_⟩⟩
  rw [hc_tgt V]
  exact V.2

end HodgeAtoms
