module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_disjoint_unit_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.exists_pointed_pullback_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.sectionOrder_zero_of_pointed_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_local_unit_section
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism

/-- Transport a global section `σ : 𝒪_Z ⟶ M` over the commutative structure sheaf
`ringCatSheaf (structureSheafCommRing Z)` to a global section over `structureSheaf Z` via
`structureSheafComparison Z`. -/
noncomputable def restrictScalarsSection
    (Z : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶ M) :
    SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor) ⟶
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj M :=
  let φ := structureSheafComparison Z
  let eUnitPre : (SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor)).val ≅
      ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))).val :=
    PresheafOfModules.isoMk
      (fun U =>
        let R := (structureSheaf Z.toSchPseudofunctor).obj.obj U
        let S := (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)).obj.obj U
        { hom := ModuleCat.ofHom
            (X := (SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor)).val.obj U)
            (Y := ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
              (SheafOfModules.unit
                (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))).val.obj U)
            { toFun := fun (x : R) => ((φ.inv.hom.app U).hom x : S)
              map_add' := fun (x y : R) => map_add (φ.inv.hom.app U).hom x y
              map_smul' := fun (r : R) (x : R) => by
                change (φ.inv.hom.app U).hom (r * x) =
                  (φ.inv.hom.app U).hom r * (φ.inv.hom.app U).hom x
                exact map_mul (φ.inv.hom.app U).hom r x }
          inv := ModuleCat.ofHom
            (X := ((SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
              (SheafOfModules.unit
                (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))).val.obj U)
            (Y := (SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor)).val.obj U)
            { toFun := fun (y : S) => ((φ.hom.hom.app U).hom y : R)
              map_add' := fun (x y : S) => map_add (φ.hom.hom.app U).hom x y
              map_smul' := fun (r : R) (y : S) => by
                change (φ.hom.hom.app U).hom ((φ.inv.hom.app U).hom r * y) =
                  r * (φ.hom.hom.app U).hom y
                rw [map_mul]
                congr 1
                change ((φ.inv.hom.app U ≫ φ.hom.hom.app U).hom r) = r
                exact congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom r) φ.inv_hom_id }
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : R)
            change ((φ.inv.hom.app U ≫ φ.hom.hom.app U).hom x) = x
            exact congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom x) φ.inv_hom_id
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro (y : S)
            change ((φ.hom.hom.app U ≫ φ.inv.hom.app U).hom y) = y
            exact congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom y) φ.hom_inv_id })
      (fun {U V} i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change (((structureSheaf Z.toSchPseudofunctor).obj.map i ≫ φ.inv.hom.app V).hom x) =
          ((φ.inv.hom.app U ≫ (ringCatSheaf
            (structureSheafCommRing Z.toSchPseudofunctor)).obj.map i).hom x)
        rw [φ.inv.hom.naturality i])
  let eUnit : SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor) ≅
      (SheafOfModules.restrictScalars.{u + 1} φ.inv).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))) :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso eUnitPre
  eUnit.hom ≫ (SheafOfModules.restrictScalars.{u + 1} φ.inv).map σ

/-- The rational-section representative on the whole point space given by the image of `1`
under a global section `σ : 𝒪_X ⟶ M`. -/
noncomputable def rationalSectionRepresentativeOfHom
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (σ : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ⟶ M) :
    rationalSectionRepresentative X M :=
  let dense : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
    ⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩
  let prop := fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
        dense.val
  let t : M.sections := M.unitHomEquiv σ
  let data : ((ObjectProperty.ι prop).op ⋙ M.val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat).sections :=
    (ObjectProperty.ι prop).op.sectionsPrecomp t
  rationalSectionRepresentative.mk dense data

/-- The rational section represented on the whole space by a global section `σ : 𝒪_X ⟶ M`. -/
noncomputable def rationalSectionOfHom
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (σ : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ⟶ M) :
    rationalSection X M :=
  rationalSection.mk (rationalSectionRepresentativeOfHom M σ)

/-- If a global section `σ : 𝒪_Z ⟶ M` pulls back to an isomorphism on an étale scheme chart
`q₀ : h_{U₀} ⟶ Z`, then its induced rational-section representative is a frame over every étale
object mapping into `U₀`. -/
theorem frame_of_etalePullback_isIso
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶ M)
    (U₀ : Scheme.{u}) (q₀ : StackInGroupoids.Hom (schemeStack U₀) Z)
    (hq₀ : IsRepresentableWith (HoldsViaSome @Etale) q₀)
    (hIso : IsIso ((Sheaf.modulePullback.{u + 1}
      (structureSheafCommRing Z.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism q₀ hZ (schemeStack_isDeligneMumford U₀))).map σ))
    {A : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor}
    (k : A ⟶ ⟨AlgSpace.ofScheme.obj U₀, q₀, hq₀⟩)
    (hmem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Z T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t ∈
        (rationalSectionRepresentativeOfHom
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj M)
          (restrictScalarsSection Z M σ)).denseOpen.val)
    (m : ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Z).inv).obj M).val.obj (op A)) :
    let M_st := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj M
    let r := rationalSectionRepresentativeOfHom M_st (restrictScalarsSection Z M σ)
    let z : M_st.val.obj (op A) := r.sectionData.val (op ⟨A, hmem⟩)
    ∃! b : (structureSheaf Z.toSchPseudofunctor).obj.obj (op A), b • z = m := by
  classical
  have hU₀DM : IsDeligneMumford (schemeStack U₀) := schemeStack_isDeligneMumford U₀
  let : (etalePostcompFunctor q₀ hq₀).IsContinuous
      (etaleTopology (schemeStack U₀).toSchPseudofunctor)
      (etaleTopology Z.toSchPseudofunctor) :=
    etalePostcomp_isContinuous hZ hU₀DM q₀ hq₀
  let Fq₀ := etalePostcompFunctor q₀ hq₀
  let ringIso := etalePostcompRingCatIso hZ hU₀DM q₀ hq₀
  let R_Z := ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)
  let R_U₀ := ringCatSheaf (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor)
  obtain ⟨ePull⟩ := etaleModulePullback_iso_pushforward hZ hU₀DM q₀ hq₀
  have hPush_iso : IsIso ((SheafOfModules.pushforward.{u + 1} (F := Fq₀) ringIso.hom).map σ) := by
    have hnat := ePull.inv.naturality σ
    have heq : (SheafOfModules.pushforward.{u + 1} (F := Fq₀) ringIso.hom).map σ =
        ePull.inv.app (SheafOfModules.unit R_Z) ≫
          (Sheaf.modulePullback.{u + 1}
            (structureSheafCommRing Z.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism q₀ hZ hU₀DM)).map σ ≫
          ePull.hom.app M := by
      rw [← Category.assoc, ← hnat, Category.assoc]
      have hid : ePull.inv.app M ≫ ePull.hom.app M = 𝟙 _ := (ePull.app M).inv_hom_id
      rw [hid, Category.comp_id]
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hIso inferInstance)
  have hk_et : IsRepresentableWith (HoldsViaSome @Etale)
      (show StackInGroupoids.Hom (ofAlgSpace A.V) (schemeStack U₀) from
        Pseudofunctor.ofPresheafMap k.φ.hom) :=
    (isEtaleSpaceHom_iff k.φ).mp
      (isEtaleSpaceHom_of_stackMaps_repEtale k.φ A.v q₀ k.iso A.isEtale hq₀)
  let B' : AlgebraicSpaceEtaleObject (schemeStack U₀).toSchPseudofunctor :=
    ⟨A.V, Pseudofunctor.ofPresheafMap k.φ.hom, hk_et⟩
  let B_obj : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    ⟨A.V, (Pseudofunctor.ofPresheafMap k.φ.hom).vcomp q₀,
      compositionRepresentableEtale (Pseudofunctor.ofPresheafMap k.φ.hom) q₀ hk_et hq₀⟩
  let eB_hom : A ⟶ B_obj :=
    ⟨𝟙 A.V, k.iso ≪≫ (show EtaleSiteHom B_obj B_obj from 𝟙 B_obj).iso⟩
  let eB : A ≅ Fq₀.obj B' :=
    @asIso _ _ _ _ eB_hom (etaleSiteHom_isIso_of_underlying_isIso eB_hom) ≪≫
      eqToIso (etalePostcompFunctor_obj q₀ hq₀ B').symm
  have hAppB'_iso : IsIso
      (((SheafOfModules.pushforward.{u + 1} (F := Fq₀) ringIso.hom).map σ).val.app (op B')) :=
    ((SheafOfModules.evaluation R_U₀ (op B')).mapIso
      (@asIso _ _ _ _ ((SheafOfModules.pushforward.{u + 1} (F := Fq₀) ringIso.hom).map σ)
        hPush_iso)).isIso_hom
  have hAppB'_bij : Function.Bijective (σ.val.app (op (Fq₀.obj B'))) :=
    @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _
      (((SheafOfModules.pushforward.{u + 1} (F := Fq₀) ringIso.hom).map σ).val.app (op B'))
      hAppB'_iso
  have hR_bij : Function.Bijective (R_Z.obj.map eB.hom.op) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(R_Z.obj.map eB.inv.op).hom y, ?_⟩⟩
    · have h := congrArg (R_Z.obj.map eB.inv.op).hom hxy
      change (R_Z.obj.map eB.hom.op ≫ R_Z.obj.map eB.inv.op).hom x =
        (R_Z.obj.map eB.hom.op ≫ R_Z.obj.map eB.inv.op).hom y at h
      rw [← R_Z.obj.map_comp, ← op_comp, eB.inv_hom_id, op_id, R_Z.obj.map_id] at h
      exact h
    · change (R_Z.obj.map eB.inv.op ≫ R_Z.obj.map eB.hom.op).hom y = y
      rw [← R_Z.obj.map_comp, ← op_comp, eB.hom_inv_id, op_id, R_Z.obj.map_id]
      rfl
  have hM_bij : Function.Bijective (M.val.map eB.hom.op) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨M.val.map eB.inv.op y, ?_⟩⟩
    · have h := congrArg (M.val.map eB.inv.op) hxy
      rw [← PresheafOfModules.map_comp_apply M.val eB.hom.op eB.inv.op x,
        ← PresheafOfModules.map_comp_apply M.val eB.hom.op eB.inv.op y,
        ← op_comp, eB.inv_hom_id, op_id, M.val.map_id] at h
      exact h
    · rw [← PresheafOfModules.map_comp_apply M.val eB.inv.op eB.hom.op y,
        ← op_comp, eB.hom_inv_id, op_id, M.val.map_id]
      rfl
  have hAppA_bij : Function.Bijective (σ.val.app (op A)) := by
    have hcomp_eq : (fun r : R_Z.obj.obj (op (Fq₀.obj B')) =>
        (σ.val.app (op A)).hom ((R_Z.obj.map eB.hom.op).hom r)) =
        (fun r : R_Z.obj.obj (op (Fq₀.obj B')) =>
          M.val.map eB.hom.op ((σ.val.app (op (Fq₀.obj B'))).hom r)) := by
      funext r
      exact congrArg
        (fun f : (SheafOfModules.unit R_Z).val.obj (op (Fq₀.obj B')) ⟶
          (ModuleCat.restrictScalars (R_Z.obj.map eB.hom.op).hom).obj (M.val.obj (op A)) =>
          f.hom r)
        (σ.val.naturality eB.hom.op)
    have hcomp_bij : Function.Bijective (fun r : R_Z.obj.obj (op (Fq₀.obj B')) =>
        (σ.val.app (op A)).hom ((R_Z.obj.map eB.hom.op).hom r)) := by
      rw [hcomp_eq]
      exact hM_bij.comp hAppB'_bij
    exact (Function.Bijective.of_comp_iff (σ.val.app (op A)) hR_bij).mp hcomp_bij
  let φ := structureSheafComparison Z
  have hφ_bij : Function.Bijective ((φ.inv.hom.app (op A)).hom) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(φ.hom.hom.app (op A)).hom y, ?_⟩⟩
    · have h := congrArg (φ.hom.hom.app (op A)).hom hxy
      have hx : ((φ.inv.hom.app (op A) ≫ φ.hom.hom.app (op A)).hom x) = x :=
        congrArg (fun f : _ ⟶ _ => (f.hom.app (op A)).hom x) φ.inv_hom_id
      have hy : ((φ.inv.hom.app (op A) ≫ φ.hom.hom.app (op A)).hom y) = y :=
        congrArg (fun f : _ ⟶ _ => (f.hom.app (op A)).hom y) φ.inv_hom_id
      exact hx.symm.trans (h.trans hy)
    · exact congrArg (fun f : _ ⟶ _ => (f.hom.app (op A)).hom y) φ.hom_inv_id
  let M_st := (SheafOfModules.restrictScalars.{u + 1} φ.inv).obj M
  let σ_st : SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor) ⟶ M_st :=
    restrictScalarsSection Z M σ
  have hσst_eq : ∀ b : (structureSheaf Z.toSchPseudofunctor).obj.obj (op A),
      (σ_st.val.app (op A)).hom b = (σ.val.app (op A)).hom ((φ.inv.hom.app (op A)).hom b) :=
    fun _ => rfl
  have hσst_bij : Function.Bijective (fun b : (structureSheaf Z.toSchPseudofunctor).obj.obj (op A) =>
      (σ_st.val.app (op A)).hom b) := by
    have hfn : (fun b : (structureSheaf Z.toSchPseudofunctor).obj.obj (op A) =>
        (σ_st.val.app (op A)).hom b) =
        (fun b => (σ.val.app (op A)).hom ((φ.inv.hom.app (op A)).hom b)) := funext hσst_eq
    rw [hfn]
    exact hAppA_bij.comp hφ_bij
  dsimp only
  let z : M_st.val.obj (op A) :=
    (rationalSectionRepresentativeOfHom M_st σ_st).sectionData.val (op ⟨A, hmem⟩)
  let oneU : (SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor)).val.obj (op A) :=
    (show (structureSheaf Z.toSchPseudofunctor).obj.obj (op A) from 1)
  have hz : z = (σ_st.val.app (op A)).hom oneU :=
    SheafOfModules.unitHomEquiv_apply_coe M_st σ_st (op A)
  have hsmul : ∀ b : (structureSheaf Z.toSchPseudofunctor).obj.obj (op A),
      b • z = (σ_st.val.app (op A)).hom b := by
    intro b
    have hlin := (σ_st.val.app (op A)).hom.map_smul b oneU
    rw [hz, ← hlin]
    exact congrArg (σ_st.val.app (op A)).hom (mul_one b)
  refine (Function.bijective_iff_existsUnique _).mp hσst_bij m |>.imp fun b hb => ?_
  dsimp only at hb ⊢
  exact ⟨(hsmul b).trans hb.1, fun b' hb' => hb.2 b' ((hsmul b').symm.trans hb')⟩

/-- Pull back a global section `s : 𝒪_X ⟶ F` on a Deligne–Mumford stack `X` over `B` to a global
section of `restrictLineBundleToSubstack` on an integral closed substack `V` of `X`. -/
noncomputable def restrictSectionToSubstack
    {B : Scheme.{u}}
    (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X) :
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing V.W.toStack.toSchPseudofunctor)) ⟶
      restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX
        (wholeIntegralClosedSubstack X V).isDeligneMumford L :=
  let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
  let hVDM : IsDeligneMumford V.W.toStack := (wholeIntegralClosedSubstack X V).isDeligneMumford
  let ιV : StackInGroupoids.Hom V.W.toStack X.X := (ClosedSubstack.inclusionOver X V.W).left
  let rV := inducedEtaleRingedToposMorphism ιV hX hVDM
  let L_Vfun := Sheaf.modulePullback.{u + 1}
    (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing V.W.toStack.toSchPseudofunctor) rV
  letI : L_Vfun.Monoidal := Sheaf.modulePullbackMonoidal.{u + 1} _ _ rV
  let φ := structureSheafComparison X.X
  let eFPre : F.val ≅ ((SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L).val :=
    PresheafOfModules.isoMk
      (fun U =>
        { hom := ModuleCat.ofHom
            (X := F.val.obj U)
            (Y := ((SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => by
                change r • x = ((φ.hom.hom.app U ≫ φ.inv.hom.app U).hom r) • x
                have h := congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom r) φ.hom_inv_id
                exact congrArg (· • x) h.symm }
          inv := ModuleCat.ofHom
            (X := ((SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L).val.obj U)
            (Y := F.val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => by
                let y : F.val.obj U := x
                change ((φ.hom.hom.app U ≫ φ.inv.hom.app U).hom r) • y = r • y
                have h := congrArg (fun f : _ ⟶ _ => (f.hom.app U).hom r) φ.hom_inv_id
                exact congrArg (· • y) h }
          hom_inv_id := by ext; rfl
          inv_hom_id := by ext; rfl })
      (fun {_ _} _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl)
  let eF : F ≅ (SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso eFPre
  (Functor.Monoidal.εIso L_Vfun).hom ≫ L_Vfun.map s ≫ L_Vfun.map eF.hom ≫
    eqToHom (by
      unfold restrictLineBundleToSubstack
      change L_Vfun.obj ((SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L) =
        (HodgeAtoms.dmModulePullback ιV hX hVDM).obj
          ((SheafOfModules.restrictScalars.{u + 1} φ.hom).obj L)
      rw [HodgeAtoms.dmModulePullback_def])

/-- If a point `u` on an étale chart `q : h_U ⟶ V` of an integral closed substack `V` of `X`
maps outside the zero substack of a global section `s : 𝒪_X ⟶ F` of an invertible module `F`,
then there is an open neighbourhood `U₀ ⊆ U` of `u` on which the pulled-back section
`restrictSectionToSubstack X hX F s V` is an isomorphism. -/
theorem exists_disjoint_etale_chart_of_notMem_zeroSubstack
    {B : Scheme.{u}}
    (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (_hq : IsRepresentableWith (HoldsViaSome @Etale) q) (u : U)
    (hu : V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u) ∉
      Set.range (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).pointsMap) :
    ∃ (U₀ : U.Opens), u ∈ U₀ ∧
      IsIso ((Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U₀.toScheme).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          ((ofPresheafHom (yoneda.map U₀.ι)).vcomp q)
          (wholeIntegralClosedSubstack X V).isDeligneMumford
          (schemeStack_isDeligneMumford U₀.toScheme))).map
        (restrictSectionToSubstack X hX F s V)) := by
  classical
  let Z₀ : ClosedSubstack X.X :=
    locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s
  let ιV : StackInGroupoids.Hom V.W.toStack X.X := (ClosedSubstack.inclusionOver X V.W).left
  let hVDM : IsDeligneMumford V.W.toStack := (wholeIntegralClosedSubstack X V).isDeligneMumford
  let t : StackInGroupoids.Hom (schemeStack U) X.X := q.vcomp ιV
  obtain ⟨J, hJ⟩ := locallyFreeSectionZero_fiberRepresentation hX F ⟨inferInstance, inferInstance⟩ s U t
  let U₀ : U.Opens := J.support.compl
  have huU₀ : u ∈ U₀ := by
    intro huJ
    have hrange : Set.range J.subschemeι = (J.support : Set U) := J.range_subschemeι
    rw [← hrange] at huJ
    obtain ⟨w, hw⟩ := huJ
    let S : Scheme.{u} := Spec (J.subscheme.residueField w)
    let g : S ⟶ J.subscheme := J.subscheme.fromSpecResidueField w
    let f : S ⟶ U := g ≫ J.subschemeι
    have hxZ₀ : Z₀.objects.prop ⟨op S⟩
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))) :=
      (locallyFreeSectionZeroSubstack_objects_prop hX F ⟨inferInstance, inferInstance⟩ s S _).mpr
        ((hJ S f).mp ⟨g, rfl⟩)
    let x_S : X.X.toSchPseudofunctor.obj ⟨op S⟩ :=
      (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))
    let hSfield : IsSpecOfField S :=
      ⟨J.subscheme.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let p_Z : dmFiniteTypeProperStacks.points Z₀.toStack :=
      Quot.mk _ ⟨S, hSfield, ⟨x_S, hxZ₀⟩⟩
    have hpt_eq : Z₀.pointsMap p_Z = V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u) := by
      have hVeq : V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U t u := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver X V.W]
        exact stackPointsMap_pointOfScheme q ιV u
      rw [hVeq]
      let s₀ : S := IsLocalRing.closedPoint (J.subscheme.residueField w)
      have hfs₀ : f s₀ = u := by
        change J.subschemeι (J.subscheme.fromSpecResidueField w s₀) = u
        rw [Scheme.fromSpecResidueField_apply, hw]
      have hpre := StackPoints.ofScheme_precomp t f s₀
      rw [hfs₀] at hpre
      change (Quot.mk _ ⟨S, hSfield, x_S⟩ : dmFiniteTypeProperStacks.points X.X) =
        StackPoints.ofScheme t u
      rw [← hpre]
      let g_res : Spec (S.residueField s₀) ⟶ S := S.fromSpecResidueField s₀
      have hidf : (((ofPresheafHom (yoneda.map f)).vcomp t).app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) = x_S := by
        change (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ f))) = x_S
        rw [Category.id_comp]
      refine Quot.sound ⟨Spec (S.residueField s₀),
        ⟨S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, g_res, 𝟙 _, ⟨?_⟩⟩
      exact (X.X.toSchPseudofunctor.map g_res.op.toLoc).toFunctor.mapIso (eqToIso hidf.symm) ≪≫
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (S.residueField s₀)))))).app _).symm
    exact hu ⟨p_Z, hpt_eq⟩
  refine ⟨U₀, huU₀, ?_⟩
  let q₀ : StackInGroupoids.Hom (schemeStack U₀.toScheme) V.W.toStack :=
    (ofPresheafHom (yoneda.map U₀.ι)).vcomp q
  let hU₀DM : IsDeligneMumford (schemeStack U₀.toScheme) :=
    schemeStack_isDeligneMumford U₀.toScheme
  have hdisj : ∀ (k : Type u) [Field k]
      (z : (schemeStack U₀.toScheme).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of k))⟩),
      ¬ Z₀.objects.prop ⟨op (Spec (CommRingCat.of k))⟩
        (((q₀.vcomp ιV).app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj z) := by
    intro k _ z hz
    let f₀ : Spec (CommRingCat.of k) ⟶ U₀.toScheme := z.down.as
    have hz' : Z₀.objects.prop ⟨op (Spec (CommRingCat.of k))⟩
        ((t.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (f₀ ≫ U₀.ι)))) := hz
    obtain ⟨g, hg⟩ := (hJ (Spec (CommRingCat.of k)) (f₀ ≫ U₀.ι)).mpr
      ((locallyFreeSectionZeroSubstack_objects_prop hX F ⟨inferInstance, inferInstance⟩ s
        (Spec (CommRingCat.of k)) _).mp hz')
    let pt : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    have hin : (f₀ ≫ U₀.ι) pt ∈ (J.support : Set U) := by
      rw [← J.range_subschemeι, ← hg]
      exact ⟨g pt, rfl⟩
    have hout : (f₀ ≫ U₀.ι) pt ∈ (U₀ : Set U) := (f₀ pt).property
    exact hout hin
  have hs_comp_iso : IsIso ((Sheaf.modulePullback.{u + 1}
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U₀.toScheme).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (q₀.vcomp ιV) hX hU₀DM)).map s) :=
    restrictSection_isIso_of_disjoint_zeroSubstack hX hU₀DM (q₀.vcomp ιV) F s hdisj
  let rV := inducedEtaleRingedToposMorphism ιV hX hVDM
  let rq₀ := inducedEtaleRingedToposMorphism q₀ hVDM hU₀DM
  let L_Vfun := Sheaf.modulePullback.{u + 1}
    (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing V.W.toStack.toSchPseudofunctor) rV
  let L_q₀ := Sheaf.modulePullback.{u + 1}
    (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack U₀.toScheme).toSchPseudofunctor) rq₀
  let isoComp :=
    Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso ιV q₀ hX hVDM hU₀DM) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} rV rq₀
  have hLq₀_LV_s_iso : IsIso (L_q₀.map (L_Vfun.map s)) := by
    have hnat := isoComp.inv.naturality s
    dsimp only [Functor.comp_map] at hnat
    have heq : L_q₀.map (L_Vfun.map s) =
        isoComp.inv.app _ ≫
          (Sheaf.modulePullback.{u + 1}
            (structureSheafCommRing X.X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack U₀.toScheme).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism (q₀.vcomp ιV) hX hU₀DM)).map s ≫
          isoComp.hom.app F := by
      rw [← Category.assoc, ← hnat, Category.assoc]
      have hid : isoComp.inv.app F ≫ isoComp.hom.app F = 𝟙 _ := (isoComp.app F).inv_hom_id
      rw [hid, Category.comp_id]
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hs_comp_iso inferInstance)
  unfold restrictSectionToSubstack
  dsimp only
  simp only [Functor.map_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hLq₀_LV_s_iso
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance inferInstance))

/-- If a global section `s : 𝒪_X ⟶ F` of an invertible module `F` on `X` does not vanish at every
point of an integral closed substack `V`, then its restriction induces a nonzero rational section
of the `N = 1` line bundle `LN` on `V`. -/
theorem section_case_global_section_ne_zero
    {B : Scheme.{u}}
    (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X)
    (hpt : ∃ pt : dmFiniteTypeProperStacks.points V.W.toStack,
      V.W.pointsMap pt ∉
        Set.range (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).pointsMap) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM := hV.isDeligneMumford
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
    let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX hVDM L
    let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
    rationalSectionOfHom LN
        (restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX F s V)) ≠
      zeroRationalSection V.W.toStack LN := by
  classical
  dsimp only
  let hV := wholeIntegralClosedSubstack X V
  let hVDM := hV.isDeligneMumford
  let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
  let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX hVDM L
  let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
  let σV := restrictSectionToSubstack X hX F s V
  let σLN := restrictScalarsSection V.W.toStack LV σV
  obtain ⟨pt, hpt_out⟩ := hpt
  obtain ⟨U, q, hqE, hqS⟩ := V.etaleAtlas_exists
  have hqSmooth : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqE.1, hqE.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hqE.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let atlas : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := U, map := q, isSmooth := hqSmooth, isSurjective := hqS }
  obtain ⟨u, hu⟩ := (points_atlas_and_space_agreement.2 atlas).2.2 pt
  have hu_out : V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u) ∉
      Set.range (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).pointsMap := by
    rw [hu]
    exact hpt_out
  obtain ⟨U₀, huU₀, hIso⟩ :=
    exists_disjoint_etale_chart_of_notMem_zeroSubstack X hX F s V U q hqE u hu_out
  let q₀ : StackInGroupoids.Hom (schemeStack U₀.toScheme) V.W.toStack :=
    (ofPresheafHom (yoneda.map U₀.ι)).vcomp q
  have hq₀E : IsRepresentableWith (HoldsViaSome @Etale) q₀ :=
    openRestriction_isEtale V.W.toStack.toSchPseudofunctor U q hqE U₀
  have hU₀ : ∀ (T : Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ AlgSpace.ofScheme.obj U₀.toScheme) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
        ((ofPresheafHom g.hom).vcomp q₀) t ∈
        (rationalSectionRepresentativeOfHom LN σLN).denseOpen.val := fun _ _ _ => trivial
  refine rationalSection_mk_ne_zero_of_chart_frame (V.W.toStackOver X) hV LN
    (rationalSectionRepresentativeOfHom LN σLN) U₀.toScheme q₀ hq₀E ⟨u, huU₀⟩ hU₀ ?_
  intro A k m
  exact frame_of_etalePullback_isIso hVDM LV σV U₀.toScheme q₀ hq₀E hIso k
    (denseOpenEtale_mem_of_hom (rationalSectionRepresentativeOfHom LN σLN).denseOpen.val k hU₀) m

/-- For a global section `s : 𝒪_X ⟶ F` of an invertible module `F` on `X` whose restriction to an
integral closed substack `V` is nonzero, its pulled-back rational section on a normalization
`a : normalizationDatum X V` has section order zero along every integral closed substack `D` of
`a.source` whose generic point maps outside `locallyFreeSectionZeroSubstack`. -/
theorem section_case_global_section_order_zero_of_notMem_zeroSubstack
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X)
    (a : normalizationDatum X V)
    (D : IntegralClosedSubstack a.source) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM := hV.isDeligneMumford
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
    have hLInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
    let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX hVDM L
    let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
    have hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
        (hM := @isInvertible_restrictLineBundleToSubstack _ X hX L hLInv V)
    let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX F s V)
    let fPts := (points_map_continuous_existsUnique a.nu.left).choose
    let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
    let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
    let hPullDense := fun A hOpen hDense =>
      normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
    let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
    let sPull := rationalSectionPullback a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      fPts hfPts hfPtsEq hPullDense (rationalSectionOfHom LN σLN)
    ∀ (hsPull : sPull ≠ zeroRationalSection a.source.X Mq)
      (_hD_out : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ →
        V.W.pointsMap (fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (t.vcomp (D.W.inclusionOver a.source).left) x)) ∉
          Set.range (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).pointsMap),
      @sectionOrder _ _ _ _ X V a Mq
        (isInvertible_rationalSectionPullbackTarget a.nu.left
          a.sourceWhole.isDeligneMumford hVDM LN hLNInv)
        sPull hsPull D = 0 := by
  classical
  dsimp only
  intro hsPull hD_out
  let hV := wholeIntegralClosedSubstack X V
  let hVDM := hV.isDeligneMumford
  let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
  have hLInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) L :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
  let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX hVDM L
  let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
  have hLNInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
      (hM := @isInvertible_restrictLineBundleToSubstack _ X hX L hLInv V)
  let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX F s V)
  let fPts := (points_map_continuous_existsUnique a.nu.left).choose
  let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
  let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
  let hPullDense := fun A hOpen hDense =>
    normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
  let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
  let sPull := rationalSectionPullback a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
    fPts hfPts hfPtsEq hPullDense (rationalSectionOfHom LN σLN)
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) Mq :=
    isInvertible_rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN hLNInv
  let σV := restrictSectionToSubstack X hX F s V
  let r : rationalSectionRepresentative V.W.toStack LN :=
    rationalSectionRepresentativeOfHom LN σLN
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X V a D
  obtain ⟨T, t, x, hx, hgen⟩ := c.hGeneric
  let x₀ : dmFiniteTypeProperStacks.points a.source.X :=
    dmFiniteTypeProperStacks.pointOfScheme a.source.X c.U c.p c.u
  obtain ⟨U, q, hqE, hqS⟩ := V.etaleAtlas_exists
  have hqSmooth : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqE.1, hqE.2.1, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := hqE.2.2 T' t'
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A₀ : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := U, map := q, isSmooth := hqSmooth, isSurjective := hqS }
  obtain ⟨u, hu⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack A₀ (fPts x₀)
  have hu_out : V.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u) ∉
      Set.range (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).pointsMap := by
    have hu' : dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u = fPts x₀ := hu
    rw [hu']
    have hx₀_eq : x₀ = dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (t.vcomp (D.W.inclusionOver a.source).left) x := hgen
    rw [hx₀_eq]
    exact hD_out T t x hx
  obtain ⟨U₀, huU₀, hIso⟩ :=
    exists_disjoint_etale_chart_of_notMem_zeroSubstack X hX F s V U q hqE u hu_out
  let q₀ : StackInGroupoids.Hom (schemeStack U₀.toScheme) V.W.toStack :=
    (ofPresheafHom (yoneda.map U₀.ι)).vcomp q
  have hq₀E : IsRepresentableWith (HoldsViaSome @Etale) q₀ :=
    openRestriction_isEtale V.W.toStack.toSchPseudofunctor U q hqE U₀
  have hU₀ : ∀ (L' : Scheme.{u})
      (g : AlgSpace.ofScheme.obj L' ⟶
        (⟨AlgSpace.ofScheme.obj U₀.toScheme, q₀, hq₀E⟩ :
          AlgebraicSpaceEtaleObject V.W.toStack.toSchPseudofunctor).V) (l : L'),
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack L'
        ((ofPresheafHom g.hom).vcomp q₀) l ∈ r.denseOpen.val := fun _ _ _ => trivial
  have hframeU₀ : ∀ {A : AlgebraicSpaceEtaleObject V.W.toStack.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj U₀.toScheme, q₀, hq₀E⟩) (m : LN.val.obj (op A)),
      let z : LN.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU₀⟩)
      ∃! b : (structureSheaf V.W.toStack.toSchPseudofunctor).obj.obj (op A), b • z = m := by
    intro A k m
    exact frame_of_etalePullback_isIso hVDM LV σV U₀.toScheme q₀ hq₀E hIso k
      (denseOpenEtale_mem_of_hom r.denseOpen.val k hU₀) m
  have hx₀_range : fPts x₀ ∈ Set.range (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U₀.toScheme q₀) :=
    ⟨⟨u, huU₀⟩, (StackPoints.ofScheme_precomp q U₀.ι ⟨u, huU₀⟩).trans hu⟩
  obtain ⟨v, P, p, hp, y, hP, hvEq, hyx, hvframe⟩ :=
    exists_pointed_pullback_frame a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      fPts hfPts hfPtsEq hPullDense r U₀.toScheme q₀ hq₀E hU₀ hframeU₀
      (rationalSectionOfHom LN σLN) rfl x₀ hx₀_range
  have hy : dmFiniteTypeProperStacks.pointOfScheme a.source.X P p y =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (t.vcomp (D.W.inclusionOver a.source).left) x := hyx.trans hgen
  refine sectionOrder_zero_of_pointed_frame X V a Mq sPull hsPull v ?_ D T t x hx P p hp y hy hP ?_
  · exact hvEq
  · intro A k m
    exact hvframe k m

end HodgeAtoms.Stack
