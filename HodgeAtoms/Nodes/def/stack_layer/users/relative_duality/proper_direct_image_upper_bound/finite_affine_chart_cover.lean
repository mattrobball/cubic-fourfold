module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A quasi-compact Deligne--Mumford stack has a finite covering family of affine objects of
its small étale site. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.finite_affine_chart_cover"]
theorem dmStack_finiteAffineEtaleCoversTop {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    (hSqc : ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → AlgebraicSpaceEtaleObject S.toSchPseudofunctor),
      (etaleTopology S.toSchPseudofunctor).CoversTop U ∧ ∀ i, IsAffineEtaleObject (U i) := by
  classical
  obtain ⟨A, hAcomp⟩ := hSqc
  haveI := hAcomp
  have hAprops := points_atlas_and_space_agreement.2 A
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points S) :=
    dmFiniteTypeProperStacks.pointsTopology S
  haveI : CompactSpace (dmFiniteTypeProperStacks.points S) := by
    refine ⟨?_⟩
    have hc := isCompact_univ.image hAprops.1
    rwa [Set.image_univ, Set.range_eq_univ.mpr hAprops.2.2] at hc
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hS.exists_etale_atlas
  have hSm₀ : IsRepresentableWith (HoldsViaSome @Smooth) p₀ := by
    refine ⟨hEt₀.1, hEt₀.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt₀.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A₀ : SmoothAtlas S.toSchPseudofunctor := ⟨U₀, p₀, hSm₀, hSurj₀⟩
  have hp₀_props := points_atlas_and_space_agreement.2 A₀
  have hopen_i : ∀ V : U₀.affineOpens,
      IsOpen (dmFiniteTypeProperStacks.pointOfScheme S U₀ p₀ '' (V : Set U₀)) :=
    fun V => hp₀_props.2.1 _ V.1.isOpen
  have hcov_univ : (Set.univ : Set (dmFiniteTypeProperStacks.points S)) ⊆
      ⋃ V : U₀.affineOpens, dmFiniteTypeProperStacks.pointOfScheme S U₀ p₀ '' (V : Set U₀) := by
    intro y _
    obtain ⟨u, rfl⟩ := hp₀_props.2.2 y
    obtain ⟨_, ⟨W, hW, rfl⟩, huW, -⟩ :=
      U₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, u, huW, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen_i hcov_univ
  -- The union of the finitely many affine opens is an open subscheme `U₁` of `U₀`.
  let U₁open : U₀.Opens := ⨆ V : s, V.1.1
  let U₁ : Scheme.{u} := U₁open.toScheme
  let ι₁ : U₁ ⟶ U₀ := U₁open.ι
  have hι₁ : IsOpenImmersion ι₁ := inferInstance
  haveI : IsOpenImmersion ι₁ := hι₁
  let p₁ : StackInGroupoids.Hom (schemeStack U₁) S :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap ι₁) p₀
  have hιrep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap ι₁) := by
    have hpre : MorphismProperty.presheaf @Etale (yoneda.map ι₁) :=
      MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableEtale_of_presheaf
      (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀) (yoneda.map ι₁) hpre
  have hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁ :=
    compositionRepresentableEtale (schemeStackMap ι₁) p₀ hιrep hEt₀
  -- The restricted atlas `p₁` is surjective: every scheme point of `S` has the same stack
  -- point as a point of some `V_i` in the finite subcover.
  have hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁ := by
    refine ⟨hEt₁.1, hEt₁.2.1, fun T t => ?_⟩
    obtain ⟨R, π, -⟩ := hEt₁.2.2 T t
    refine ⟨R, π, ⟨fun x => ?_⟩⟩
    have hxmem := hs (Set.mem_univ (dmFiniteTypeProperStacks.pointOfScheme S T t x))
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hxmem
    obtain ⟨V, hVs, uu, huV, hu_eq⟩ := hxmem
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme] at hu_eq
    obtain ⟨L, hL, a, b, ha, hb, ⟨e⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint p₀ t uu x hu_eq
    have hmemU₁ : uu ∈ U₁open :=
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hVs⟩, huV⟩
    have haU₁ : Set.range a ⊆ Set.range ι₁ := by
      rintro _ ⟨l, rfl⟩
      rw [ha l]
      exact ⟨⟨uu, hmemU₁⟩, rfl⟩
    let a₁ : L ⟶ U₁ := IsOpenImmersion.lift ι₁ a haU₁
    have ha₁ : a₁ ≫ ι₁ = a := IsOpenImmersion.lift_fac ι₁ a haU₁
    have hup : ∀ {S' : Scheme.{u}} (ψ : L ⟶ S'), (ULift.up (Discrete.mk ψ) :
        ULift.{u + 1} (Discrete (L ⟶ S'))) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S') (op L)).symm ψ := fun ψ => rfl
    have hobj : (p₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk a₁)) =
        (p₀.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk a)) := by
      have h1 : (p₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk a₁)) =
          (p₀.app ⟨op L⟩).toFunctor.obj
            (((schemeStackMap ι₁).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk a₁))) := rfl
      rw [h1, hup a₁, schemeStackMap_app_obj_point, ← hup (a₁ ≫ ι₁), ha₁]
    let c : Limits.CategoricalPullback (p₁.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk a₁), ULift.up (Discrete.mk b), eqToIso hobj ≪≫ e⟩
    let ypt : Points R.space := Points.mk ⟨L, hL, R.pointOf c⟩
    obtain ⟨uR, huR⟩ := etaleAtlas_points_surjective π.a π.isEtaleAtlas ypt
    refine ⟨uR, ?_⟩
    have hgR_eq : yoneda.map (yoneda.preimage (π.a ≫ R.toBase)) = π.a ≫ R.toBase :=
      yoneda.map_preimage _
    have hpt : Points.map R.toBase ypt = schemePoint T x := by
      show Points.map R.toBase (Points.mk ⟨L, hL, R.pointOf c⟩) = schemePoint T x
      rw [Points.map_mk, SpaceRep.toBase_pointOf]
      have hc_snd : c.snd = ULift.up (Discrete.mk b) := rfl
      rw [hc_snd]
      have hobjEquiv : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L)
          (ULift.up (Discrete.mk b)) = b := rfl
      rw [hobjEquiv, schemePoint_eq, points_mk_eq_iff]
      have hL' := hL
      obtain ⟨K, hK, ⟨eK⟩⟩ := hL
      letI := hK.toField
      have hsub := isSpecOfField_subsingleton hL'
      haveI := hsub.1
      obtain ⟨l0⟩ := hsub.2
      have ht' : (eK.inv ≫ b) (IsLocalRing.closedPoint K) = x := by
        have h1 : eK.inv (IsLocalRing.closedPoint K) = l0 := Subsingleton.elim _ _
        show b (eK.inv (IsLocalRing.closedPoint K)) = x
        rw [h1, hb l0]
      subst ht'
      have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T
        (eK.inv ≫ b)
      refine ⟨L, hL', 𝟙 L,
        eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ b))), ?_⟩
      have hcomp : (eK.hom ≫ Spec.map
            (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ b)))) ≫
            T.fromSpecResidueField ((eK.inv ≫ b) (IsLocalRing.closedPoint K)) = b := by
        calc (eK.hom ≫ Spec.map
              (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ b)))) ≫
              T.fromSpecResidueField ((eK.inv ≫ b) (IsLocalRing.closedPoint K))
            = eK.hom ≫ (Spec.map
                (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ b))) ≫
                T.fromSpecResidueField ((eK.inv ≫ b) (IsLocalRing.closedPoint K))) :=
              Category.assoc _ _ _
          _ = eK.hom ≫ (eK.inv ≫ b) := by rw [hdesc]
          _ = b := by rw [← Category.assoc, eK.hom_inv_id, Category.id_comp]
      show (𝟙 L) ≫ b =
        (eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK.inv ≫ b)))) ≫
          T.fromSpecResidueField ((eK.inv ≫ b) (IsLocalRing.closedPoint K))
      rw [Category.id_comp, hcomp]
    have huR' : Points.map π.a (schemePoint π.U uR) = ypt := huR
    apply schemePoint_injective T
    rw [← schemePoint_map, hgR_eq, pointsMap_comp, huR']
    exact hpt
  -- The charts over the finitely many affine opens, indexed by the finite type `↥s`.
  let W' : s → Scheme.{u} := fun V => V.1.1.toScheme
  let f' : ∀ V : s, W' V ⟶ U₁ := fun V =>
    IsOpenImmersion.lift ι₁ V.1.1.ι (by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨w.1, TopologicalSpace.Opens.mem_iSup.mpr ⟨V, w.2⟩⟩, rfl⟩)
  have hfac : ∀ (V : s) (w : W' V), ι₁ (f' V w) = V.1.1.ι w := fun V w =>
    congrArg (fun g : W' V ⟶ U₀ => g w) (IsOpenImmersion.lift_fac ι₁ V.1.1.ι _)
  have hf' : ∀ V : s, IsOpenImmersion (f' V) := fun V => by
    have hfac' : f' V ≫ ι₁ = V.1.1.ι := IsOpenImmersion.lift_fac ι₁ _ _
    haveI : IsOpenImmersion (f' V ≫ ι₁) :=
      hfac'.symm ▸ inferInstanceAs (IsOpenImmersion (V.1.1.ι))
    exact IsOpenImmersion.of_comp (f' V) ι₁
  have hcov₁ : ∀ t : U₁, ∃ j : ULift.{u + 1} s, ∃ w : W' j.down, f' j.down w = t := by
    intro t
    obtain ⟨V, htV⟩ := TopologicalSpace.Opens.mem_iSup.mp t.2
    refine ⟨ULift.up V, ⟨t.1, htV⟩, ?_⟩
    apply Subtype.ext
    exact hfac V ⟨t.1, htV⟩
  have hCoversTopULift := atlas_open_charts_coversTop hS U₁ p₁ hEt₁ hSurj₁
    (ULift.{u + 1} s) (fun j => W' j.down) (fun j => f' j.down) (fun j => hf' j.down) hcov₁
  refine ⟨s, inferInstance,
    fun V => atlasOpenChart U₁ p₁ hEt₁ (W' V) (f' V) (hf' V), fun W => ?_, fun V => ?_⟩
  · refine (etaleTopology S.toSchPseudofunctor).superset_covering ?_ (hCoversTopULift W)
    rintro Z f ⟨j, ⟨g⟩⟩
    exact ⟨j.down, ⟨g⟩⟩
  · refine (isAffineEtaleObject_iff _).mpr ⟨W' V, ?_, ⟨eqToIso
      (atlasOpenChart_V U₁ p₁ hEt₁ (W' V) (f' V) (hf' V))⟩⟩
    exact V.1.2

end HodgeAtoms.Stack
