module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_2iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_smooth_section_component
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans Topology

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Given `uT : U ⟶ T`, `j : W_chart ⟶ U`, and `i_W : W_S ⟶ W_chart` with `j ≫ uT` étale, the
diagonal section `s_Q_lift : W_S ⟶ pullback j (pullback.fst uT (i_W ≫ j ≫ uT))` is an open
immersion (as the base change of the open diagonal of the étale morphism `j ≫ uT`). -/
theorem section_case_pullback_diagonal_open_immersion
    {U T W_chart W_S : Scheme.{u}}
    (uT : U ⟶ T) (j : W_chart ⟶ U) (i_W : W_S ⟶ W_chart)
    [Etale (j ≫ uT)] :
    let v : W_chart ⟶ T := j ≫ uT
    let π_U : pullback uT (i_W ≫ v) ⟶ U := pullback.fst uT (i_W ≫ v)
    let s_Q : W_S ⟶ pullback uT (i_W ≫ v) :=
      pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [v, Category.assoc])
    let s_Q_lift : W_S ⟶ pullback j π_U :=
      pullback.lift i_W s_Q (by simp [s_Q, π_U])
    IsOpenImmersion s_Q_lift := by
  dsimp only
  let v : W_chart ⟶ T := j ≫ uT
  let Q := pullback uT (i_W ≫ v)
  let π_U : Q ⟶ U := pullback.fst uT (i_W ≫ v)
  let q_Q : Q ⟶ W_S := pullback.snd uT (i_W ≫ v)
  let s_Q : W_S ⟶ Q := pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [v, Category.assoc])
  let s_Q_lift : W_S ⟶ pullback j π_U := pullback.lift i_W s_Q (by simp [s_Q, π_U])
  have hα_cond : pullback.fst j π_U ≫ v = (pullback.snd j π_U ≫ q_Q ≫ i_W) ≫ v := by
    calc pullback.fst j π_U ≫ v
        = (pullback.fst j π_U ≫ j) ≫ uT := by simp [v, Category.assoc]
      _ = (pullback.snd j π_U ≫ π_U) ≫ uT := by rw [pullback.condition]
      _ = pullback.snd j π_U ≫ (π_U ≫ uT) := Category.assoc _ _ _
      _ = pullback.snd j π_U ≫ (q_Q ≫ i_W ≫ v) := by rw [pullback.condition]
      _ = (pullback.snd j π_U ≫ q_Q ≫ i_W) ≫ v := by simp [Category.assoc]
  let α : pullback j π_U ⟶ pullback v v :=
    pullback.lift (pullback.fst j π_U) (pullback.snd j π_U ≫ q_Q ≫ i_W) hα_cond
  have hsq : IsPullback i_W s_Q_lift (pullback.diagonal v) α := by
    have hcomm : i_W ≫ pullback.diagonal v = s_Q_lift ≫ α := by
      apply pullback.hom_ext
      · simp [α, s_Q_lift, pullback.diagonal]
      · simp [α, s_Q_lift, s_Q, q_Q, pullback.diagonal]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk i_W s_Q_lift hcomm) fun c => ?_)
    have hfst : c.fst = c.snd ≫ pullback.fst j π_U := by
      have h := congrArg (fun φ : c.pt ⟶ pullback v v => φ ≫ pullback.fst v v) c.condition
      simpa [α, pullback.diagonal] using h
    have hsnd : c.fst = c.snd ≫ pullback.snd j π_U ≫ q_Q ≫ i_W := by
      have h := congrArg (fun φ : c.pt ⟶ pullback v v => φ ≫ pullback.snd v v) c.condition
      simpa [α, pullback.diagonal] using h
    refine ⟨c.snd ≫ pullback.snd j π_U ≫ q_Q, ?_, ?_, ?_⟩
    · simpa [Category.assoc] using hsnd.symm
    · change (c.snd ≫ pullback.snd j π_U ≫ q_Q) ≫ s_Q_lift = c.snd
      apply pullback.hom_ext
      · simp only [Category.assoc, s_Q_lift, pullback.lift_fst]
        exact hsnd.symm.trans hfst
      · simp only [Category.assoc, s_Q_lift, pullback.lift_snd]
        apply pullback.hom_ext
        · simp only [Category.assoc, s_Q, pullback.lift_fst]
          calc c.snd ≫ pullback.snd j π_U ≫ q_Q ≫ i_W ≫ j
              = (c.snd ≫ pullback.snd j π_U ≫ q_Q ≫ i_W) ≫ j := by simp only [Category.assoc]
            _ = c.fst ≫ j := congrArg (· ≫ j) hsnd.symm
            _ = c.snd ≫ pullback.fst j π_U ≫ j := by rw [hfst, Category.assoc]
            _ = c.snd ≫ pullback.snd j π_U ≫ pullback.fst uT (i_W ≫ v) := by
              rw [pullback.condition]
        · simp only [Category.assoc, s_Q, pullback.lift_snd, Category.comp_id]
          rfl
    · intro m _ hm2
      change m ≫ s_Q_lift = c.snd at hm2
      have h := congrArg (· ≫ pullback.snd j π_U ≫ q_Q) hm2
      simpa [s_Q_lift, s_Q, q_Q, Category.assoc] using h
  have : IsOpenImmersion (pullback.diagonal v) :=
    AlgebraicGeometry.FormallyUnramified.isOpenImmersion_diagonal (f := v)
  exact MorphismProperty.of_isPullback hsq inferInstance

/-- An integral scheme chart `p_int : h_{U_int} ⟶ q⁻¹(W)` that is representable étale and maps
`genericPoint U_int` into a closed substack `V₀ ⊆ q⁻¹(W)` lifts to a representable étale chart
`q_int : h_{U_int} ⟶ V₀`. -/
theorem etaleChart_lift_to_inverseImageComponent
    {B : Scheme.{u}} {X Y : StackOver B}
    (q : StackOver.Hom X Y) (W : IntegralClosedSubstack Y)
    (V₀ : IntegralClosedSubstack X) (hIn : IsContainedInInverseImage q.left W.W V₀.W)
    (U_int : Scheme.{u}) [IsIntegral U_int]
    (p_int : StackInGroupoids.Hom (schemeStack U_int) (W.W.inverseImage q.left).toStack)
    (hp_int : IsRepresentableWith (HoldsViaSome @Etale) p_int)
    (hgen_mem : dmFiniteTypeProperStacks.pointOfScheme X.X U_int
        (p_int.vcomp ((W.W.inverseImage q.left).inclusionOver X).left) (genericPoint U_int) ∈
      Set.range V₀.W.pointsMap) :
    ∃ (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q_int ∧
      q_int.vcomp (V₀.W.inclusionOver X).left =
        p_int.vcomp ((W.W.inverseImage q.left).inclusionOver X).left := by
  classical
  let P_W : ClosedSubstack X.X := W.W.inverseImage q.left
  let r_int : StackInGroupoids.Hom (schemeStack U_int) X.X :=
    p_int.vcomp (P_W.inclusionOver X).left
  -- Step 1: Since `U_int` is integral and `r_int (genericPoint U_int) ∈ |V₀|`, `r_int` lands in `V₀`.
  have hr_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack U_int).toSchPseudofunctor.obj T),
      V₀.W.objects.prop T ((r_int.app T).toFunctor.obj x) := by
    obtain ⟨R_V, hRV⟩ := V₀.W.isClosedImmersion.2.2 U_int r_int
    let Z_V : Scheme.{u} := hRV.1.pullback (𝟙 (yoneda.obj U_int))
    let i_V : Z_V ⟶ U_int := hRV.1.snd (𝟙 (yoneda.obj U_int))
    let fst_V : yoneda.obj Z_V ⟶ R_V.space := hRV.1.fst (𝟙 (yoneda.obj U_int))
    have hsq_V : IsPullback fst_V (yoneda.map i_V) R_V.toBase (𝟙 (yoneda.obj U_int)) :=
      hRV.1.isPullback (𝟙 (yoneda.obj U_int))
    have : AlgebraicGeometry.IsClosedImmersion i_V := hRV.2 (𝟙 (yoneda.obj U_int)) fst_V i_V hsq_V
    have : IsIso fst_V := hsq_V.isIso_fst_of_isIso inferInstance
    let e_V : R_V.space ≅ yoneda.obj Z_V := (asIso fst_V).symm
    have he_V : e_V.inv ≫ R_V.toBase = yoneda.map i_V := by
      change fst_V ≫ R_V.toBase = yoneda.map i_V
      simpa using hsq_V.w
    -- Show `genericPoint U_int ∈ Set.range i_V`.
    have hη_in : genericPoint U_int ∈ Set.range i_V := by
      obtain ⟨pV, hpV⟩ := hgen_mem
      induction pV using Quot.ind with
      | mk a =>
        let S_η : Scheme.{u} := Spec (U_int.residueField (genericPoint U_int))
        let g_η : S_η ⟶ U_int := U_int.fromSpecResidueField (genericPoint U_int)
        let hS_η : IsSpecOfField S_η :=
          ⟨U_int.residueField (genericPoint U_int), Field.toIsField _, ⟨Iso.refl _⟩⟩
        have hpt : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨S_η, hS_η, (r_int.app ⟨op S_η⟩).toFunctor.obj ⟨⟨g_η⟩⟩⟩) =
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := by
          have h1 : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int (genericPoint U_int) =
              Quot.mk _ ⟨S_η, hS_η, (r_int.app ⟨op S_η⟩).toFunctor.obj ⟨⟨g_η⟩⟩⟩ := by
            simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj]
            refine Quot.sound ⟨S_η, hS_η, 𝟙 S_η, 𝟙 S_η, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op S_η⟩)).app _ ≪≫
              ((Cat.Hom.toNatIso (r_int.naturality g_η.op.toLoc)).app ⟨⟨𝟙 U_int⟩⟩).symm ≪≫
              (r_int.app ⟨op S_η⟩).toFunctor.mapIso
                (eqToIso (congrArg (fun m => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (S_η ⟶ U_int))))
                  (Category.comp_id g_η))) ≪≫
              ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op S_η⟩)).app _).symm
          exact h1.symm.trans hpV.symm
        have hg_η_V : V₀.W.objects.prop ⟨op S_η⟩ ((r_int.app ⟨op S_η⟩).toFunctor.obj ⟨⟨g_η⟩⟩) :=
          ClosedSubstack.mem_of_points_eq V₀.W ⟨S_η, hS_η, (r_int.app ⟨op S_η⟩).toFunctor.obj ⟨⟨g_η⟩⟩⟩
            ⟨a.S, a.isSpecOfField, a.x.obj⟩ hpt a.x.property
        let objP : CategoricalPullback
            ((V₀.W.inclusionOver X).left.app ⟨op S_η⟩).toFunctor
            (r_int.app ⟨op S_η⟩).toFunctor :=
          ⟨⟨(r_int.app ⟨op S_η⟩).toFunctor.obj ⟨⟨g_η⟩⟩, hg_η_V⟩, ⟨⟨g_η⟩⟩, Iso.refl _⟩
        have : (R_V.equiv (op S_η)).IsEquivalence := R_V.isEquivalence (op S_η)
        let pre := (R_V.equiv (op S_η)).objPreimage objP
        let zL : S_η ⟶ Z_V := e_V.hom.app (op S_η) pre.down.as
        have hzL_iV : zL ≫ i_V = g_η := by
          have h1 : (e_V.inv ≫ R_V.toBase).app (op S_η) zL = zL ≫ i_V := by
            rw [he_V]; rfl
          have h2 : e_V.inv.app (op S_η) zL = pre.down.as := by
            change (e_V.hom.app (op S_η) ≫ e_V.inv.app (op S_η)) pre.down.as = pre.down.as
            rw [← NatTrans.comp_app, e_V.hom_inv_id]; rfl
          rw [← h1]
          change R_V.toBase.app (op S_η) (e_V.inv.app (op S_η) zL) = g_η
          rw [h2]
          exact hom_eq (yoneda.obj U_int) ((R_V.equiv (op S_η)).objObjPreimageIso objP).hom.snd
        let ptL : S_η := IsLocalRing.closedPoint (U_int.residueField (genericPoint U_int))
        refine ⟨zL ptL, ?_⟩
        change (zL ≫ i_V) ptL = genericPoint U_int
        rw [hzL_iV]
        exact Scheme.fromSpecResidueField_apply _ _
    -- Since `U_int` is integral and `genericPoint U_int ∈ Set.range i_V`, `i_V.ker = ⊥`, so `IsIso i_V`.
    have hiV_stalk_bot : i_V.ker.stalkIdeal (genericPoint U_int) = ⊥ := by
      have hsupp : genericPoint U_int ∈ (i_V.ker.support : Set U_int) := by
        rw [Scheme.Hom.support_ker, i_V.isClosedEmbedding.isClosed_range.closure_eq]
        exact hη_in
      have hne_top : i_V.ker.stalkIdeal (genericPoint U_int) ≠ ⊤ :=
        (i_V.ker.mem_support_iff_stalkIdeal_ne_top (genericPoint U_int)).mp hsupp
      have hfield : IsField (U_int.presheaf.stalk (genericPoint U_int)) :=
        AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents U_int
          (genericPoint U_int) (by rw [genericPoint_closure, irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
      let _ : Field (U_int.presheaf.stalk (genericPoint U_int)) := hfield.toField
      exact (Ideal.eq_bot_or_top _).resolve_right hne_top
    have hiV_ker : i_V.ker = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext A
      rw [Scheme.IdealSheafData.ideal_bot]
      apply le_antisymm _ bot_le
      intro a ha
      by_cases hAne : (A.1 : Set U_int).Nonempty
      · have hηA : genericPoint U_int ∈ A.1 :=
          ((genericPoint_spec U_int).mem_open_set_iff A.1.isOpen).mpr
            ⟨hAne.choose, trivial, hAne.choose_spec⟩
        have : Nonempty A.1 := ⟨⟨genericPoint U_int, hηA⟩⟩
        have hgerm0 : (U_int.germToFunctionField A.1).hom a = 0 := by
          have hmem : U_int.presheaf.germ A.1 (genericPoint U_int) hηA a ∈
              i_V.ker.stalkIdeal (genericPoint U_int) := by
            rw [i_V.ker.stalkIdeal_eq_map A (genericPoint U_int) hηA]
            exact Ideal.mem_map_of_mem _ ha
          rwa [hiV_stalk_bot, Ideal.mem_bot] at hmem
        exact U_int.germToFunctionField_injective A.1 (hgerm0.trans (map_zero _).symm)
      · have hAempty : A.1 = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hAne)
        have : Subsingleton Γ(U_int, A.1) := by
          rw [hAempty]; infer_instance
        exact Subsingleton.elim a 0
    have hiV_iso : IsIso i_V :=
      AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq i_V (𝟙 U_int) i_V (Category.comp_id _)
        (hiV_ker.trans (Scheme.Hom.ker_eq_bot (𝟙 U_int)).symm)
    -- Every test map `f : S ⟶ U_int` factors through `i_V`, hence maps into `V₀.W`.
    intro ⟨b⟩ x
    let f : b.unop ⟶ U_int := x.down.as
    let g : b.unop ⟶ Z_V := f ≫ inv i_V
    let zR : R_V.space.obj b := e_V.inv.app b g
    let cObj := (R_V.equiv b).obj ⟨⟨zR⟩⟩
    have hcSnd : cObj.snd = ⟨⟨f⟩⟩ := by
      have h1 : R_V.toBase.app b zR = f := by
        have h := congrFun (congrArg (fun η => η.app b) he_V) g
        change R_V.toBase.app b (e_V.inv.app b g) = g ≫ i_V at h
        rw [h]
        dsimp [g]
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact congrArg (fun m => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U_int)))) h1
    have hIsoX : cObj.fst.obj ≅ (r_int.app ⟨b⟩).toFunctor.obj x :=
      cObj.iso ≪≫ (r_int.app ⟨b⟩).toFunctor.mapIso (eqToIso hcSnd)
    have : V₀.W.objects.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
    have : (V₀.W.objects.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := V₀.W.objects) ⟨b⟩
    exact (V₀.W.objects.prop ⟨b⟩).prop_of_iso hIsoX cObj.fst.property
  -- Step 2: Lift `r_int` to `q_int : h_{U_int} ⟶ V₀.W.toStack`, and show `q_int` is representable étale.
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let : P_W.objects.IsClosedUnderMapObj := P_W.isClosedUnderMapObj
  let q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack :=
    V₀.W.lift r_int hr_mem
  have hq_comp : q_int.vcomp (V₀.W.inclusionOver X).left = r_int :=
    V₀.W.lift_comp_inclusion r_int hr_mem
  have hV₀_le_PW : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (v : V₀.W.toStack.toSchPseudofunctor.obj T),
      P_W.objects.prop T (((V₀.W.inclusionOver X).left.app T).toFunctor.obj v) :=
    fun T v => (ClosedSubstack.mem_inverseImage_iff W.W q.left T v.obj).mpr
      ((isContainedInInverseImage_iff q.left W.W V₀.W).mp hIn T v.obj v.property)
  let ιP : StackInGroupoids.Hom V₀.W.toStack P_W.toStack :=
    P_W.lift (V₀.W.inclusionOver X).left hV₀_le_PW
  have hιP_comp : ιP.vcomp (P_W.inclusionOver X).left = (V₀.W.inclusionOver X).left :=
    P_W.lift_comp_inclusion (V₀.W.inclusionOver X).left hV₀_le_PW
  have hιP_ff : ∀ T : Scheme.{u},
      (ιP.app (.mk (op T))).toFunctor.Full ∧ (ιP.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    constructor
    · refine ⟨fun {a b} f => ?_⟩
      let f₁ : a.obj ⟶ b.obj := ((P_W.inclusionOver X).left.app ⟨op T⟩).toFunctor.map f
      refine ⟨(V₀.W.objects.prop ⟨op T⟩).fullyFaithfulι.preimage f₁, ?_⟩
      apply (P_W.objects.prop ⟨op T⟩).faithful_ι.map_injective
      exact (V₀.W.objects.prop ⟨op T⟩).fullyFaithfulι.map_preimage f₁
    · refine ⟨fun {a b} f g hfg => ?_⟩
      apply (V₀.W.objects.prop ⟨op T⟩).faithful_ι.map_injective
      exact congrArg ((P_W.objects.prop ⟨op T⟩).ι.map) hfg
  have h1 : (q_int.vcomp ιP).vcomp (P_W.inclusionOver X).left =
      p_int.vcomp (P_W.inclusionOver X).left :=
    (strongTrans_vcomp_assoc q_int ιP (P_W.inclusionOver X).left).trans (by
      rw [hιP_comp, hq_comp]; rfl)
  have heComp : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (q_int.vcomp ιP) p_int) :=
    ⟨iso_of_vcomp_inclusion_iso (Y := X) P_W (eqToIso h1)⟩
  have hcomp_et : IsRepresentableWith (HoldsViaSome @Etale) (q_int.vcomp ιP) :=
    isRepresentableWith_of_iso heComp.some.symm hp_int
  have hq_et : IsRepresentableWith (HoldsViaSome @Etale) q_int :=
    isRepresentableWith_of_comp_fullyFaithful q_int ιP V₀.W.toStack.isGroupoid hιP_ff hcomp_et
  exact ⟨q_int, hq_et, hq_comp⟩

/-- Pull back the closed substack `q⁻¹(W) ⊆ X` along the étale chart `pr₁ ≫ r : h_{U ×_T S_U} ⟶ X`
and identify the resulting closed subscheme with `Q = U ×_T W_S`, obtaining a representable étale
chart `p_Q_W : h_Q ⟶ q⁻¹(W)` with `p_Q_W ≫ ι_{q⁻¹(W)} ≅ π_U ≫ r`. -/
private theorem section_case_inverseImage_chart_iso
    {B : Scheme.{u}} {X Y : StackOver B}
    (q : StackOver.Hom X Y) (W : IntegralClosedSubstack Y)
    [W.W.objects.IsClosedUnderMapObj]
    {T U S_U W_S : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack T) Y.X)
    (ha₀_et : IsRepresentableWith (HoldsViaSome @Etale) a₀)
    (p : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack q.left a₀))
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p)
    (v : S_U ⟶ T) [Etale v]
    (i_W : W_S ⟶ S_U) [AlgebraicGeometry.IsClosedImmersion i_W]
    (R_W : SpaceRep W.W.objects.ι
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)).vcomp a₀))
    (e_W : R_W.space ≅ yoneda.obj W_S)
    (he_W : e_W.inv ≫ R_W.toBase = yoneda.map i_W)
    (a_W : StackInGroupoids.Hom (schemeStack W_S) W.W.toStack)
    (haW_comp : a_W.vcomp W.W.objects.ι =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)).vcomp a₀))
    (uT : U ⟶ T)
    (huT : uT = yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀))))
    (r : StackInGroupoids.Hom (schemeStack U) X.X)
    (hr : r = p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a₀)) :
    let Q : Scheme.{u} := pullback uT (i_W ≫ v)
    let π_U : Q ⟶ U := pullback.fst uT (i_W ≫ v)
    let P_W : ClosedSubstack X.X := W.W.inverseImage q.left
    ∃ p_Q_W : StackInGroupoids.Hom (schemeStack Q) P_W.toStack,
      IsRepresentableWith (HoldsViaSome @Etale) p_Q_W ∧
      Nonempty ((show (schemeStack Q).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          p_Q_W.vcomp (P_W.inclusionOver X).left) ≅
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π_U)).vcomp r) := by
  classical
  subst huT; subst hr
  dsimp only
  let uT : U ⟶ T :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀)))
  let r : StackInGroupoids.Hom (schemeStack U) X.X :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a₀)
  let a_S : StackInGroupoids.Hom (schemeStack S_U) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)).vcomp a₀
  let Q : Scheme.{u} := pullback uT (i_W ≫ v)
  let π_U : Q ⟶ U := pullback.fst uT (i_W ≫ v)
  let q_Q : Q ⟶ W_S := pullback.snd uT (i_W ≫ v)
  let P_W : ClosedSubstack X.X := W.W.inverseImage q.left
  have hr_et : IsRepresentableWith (HoldsViaSome @Etale) r :=
    compositionRepresentableEtale p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a₀)
      hp_et (twoFiberProductFst_isRepresentableWith_gen q.left a₀ X.X.isGroupoid
        (schemeStack T).isGroupoid ha₀_et)
  let U' : Scheme.{u} := pullback uT v
  let pr₁ : U' ⟶ U := pullback.fst uT v
  let pr₂ : U' ⟶ S_U := pullback.snd uT v
  have : Etale pr₁ := inferInstance
  let r' : StackInGroupoids.Hom (schemeStack U') X.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₁)).vcomp r
  have hr'_et : IsRepresentableWith (HoldsViaSome @Etale) r' :=
    isRepresentableWith_etale_ofPresheafHom_vcomp pr₁ r hr_et
  obtain ⟨J_W, ιJW, p_JW, hιJW_ci, hcart_JW⟩ :=
    closedSubstackInverseImageSchemeRep (X := X) P_W U' r'
  have hpJW_et : IsRepresentableWith (HoldsViaSome @Etale) p_JW :=
    isRepresentableWith_fst_of_isTwoCartesian hcart_JW hr'_et
  obtain ⟨cell_JW, hEquiv_JW⟩ :=
    HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hcart_JW
  let jQ_U' : Q ⟶ U' :=
    pullback.lift π_U (q_Q ≫ i_W) (by rw [Category.assoc]; exact pullback.condition)
  have hjQ_pr₁ : jQ_U' ≫ pr₁ = π_U := pullback.lift_fst _ _ _
  have hjQ_pr₂ : jQ_U' ≫ pr₂ = q_Q ≫ i_W := pullback.lift_snd _ _ _
  let : W.W.objects.IsClosedUnderIsomorphisms := W.W.isClosedUnderIsomorphisms
  let : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  have hJW_iff_Q : ∀ (S : Scheme.{u}) (f : S ⟶ U'),
      (∃ g : S ⟶ J_W, g ≫ ιJW = f) ↔ (∃ h : S ⟶ Q, h ≫ jQ_U' = f) := by
    intro S f
    have h1 : (∃ g : S ⟶ J_W, g ≫ ιJW = f) ↔
        P_W.objects.prop ⟨op S⟩ ((r'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) := by
      constructor
      · rintro ⟨g, rfl⟩
        have hIso : (((P_W.inclusionOver X).left.app ⟨op S⟩).toFunctor.obj
              ((p_JW.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩)) ≅
            (r'.app ⟨op S⟩).toFunctor.obj ⟨⟨g ≫ ιJW⟩⟩ :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell_JW ⟨op S⟩)).app ⟨⟨g⟩⟩ ≪≫
            eqToIso (by rw [HodgeAtoms.schemeStackMap_def]; rfl)
        have : P_W.objects.IsClosedUnderIsomorphisms := P_W.isClosedUnderIsomorphisms
        have : (P_W.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms :=
          Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
            (P := P_W.objects) ⟨op S⟩
        exact (P_W.objects.prop ⟨op S⟩).prop_of_iso hIso
          ((p_JW.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩).property
      · intro hmem
        let cObj : CategoricalPullback ((P_W.inclusionOver X).left.app ⟨op S⟩).toFunctor
            (r'.app ⟨op S⟩).toFunctor :=
          ⟨⟨(r'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩, hmem⟩, ⟨⟨f⟩⟩, Iso.refl _⟩
        have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (P_W.inclusionOver X).left r'
            p_JW (HodgeAtoms.schemeStackMap ιJW) cell_JW).app ⟨op S⟩).toFunctor.IsEquivalence :=
          hEquiv_JW (op S)
        let pre := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (P_W.inclusionOver X).left r'
            p_JW (HodgeAtoms.schemeStackMap ιJW) cell_JW).app ⟨op S⟩).toFunctor.objPreimage cObj
        let epre := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (P_W.inclusionOver X).left r'
            p_JW (HodgeAtoms.schemeStackMap ιJW) cell_JW).app ⟨op S⟩).toFunctor.objObjPreimageIso cObj
        refine ⟨pre.down.as, ?_⟩
        have h := hom_eq (yoneda.obj U') epre.hom.snd
        change pt (yoneda.obj U')
            (((HodgeAtoms.schemeStackMap ιJW).app ⟨op S⟩).toFunctor.obj pre) =
          pt (yoneda.obj U') ⟨⟨f⟩⟩ at h
        rw [HodgeAtoms.schemeStackMap_def] at h
        exact h
    have h2 : P_W.objects.prop ⟨op S⟩ ((r'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) ↔
        W.W.objects.prop ⟨op S⟩ ((a_S.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₂⟩⟩) := by
      have hmem_inv := ClosedSubstack.mem_inverseImage_iff W.W q.left ⟨op S⟩
        ((r'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)
      let psnd : StackInGroupoids.Hom (schemeStack U) (schemeStack T) :=
        p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀)
      have hpsnd : (psnd.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₁⟩⟩ = ⟨⟨(f ≫ pr₂) ≫ v⟩⟩ := by
        have h1' : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S)
            ((psnd.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₁⟩⟩) =
            (homOfStrongTrans psnd).app (op S) (f ≫ pr₁) :=
          (homOfStrongTrans_app psnd (op S) (f ≫ pr₁)).symm
        have huT_map : homOfStrongTrans psnd = yoneda.map uT := (yoneda.map_preimage _).symm
        rw [huT_map] at h1'
        change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S)
            ((psnd.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₁⟩⟩) = (f ≫ pr₁) ≫ uT at h1'
        rw [Category.assoc, pullback.condition, ← Category.assoc] at h1'
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S)).injective h1'
      let eIsoY : (q.left.app ⟨op S⟩).toFunctor.obj ((r'.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) ≅
          (a_S.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₂⟩⟩ :=
        ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₁⟩⟩).iso ≪≫
          (a₀.app ⟨op S⟩).toFunctor.mapIso (eqToIso hpsnd)
      have : (W.W.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms :=
        Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
          (P := W.W.objects) ⟨op S⟩
      exact hmem_inv.trans
        ⟨(W.W.objects.prop ⟨op S⟩).prop_of_iso eIsoY,
         (W.W.objects.prop ⟨op S⟩).prop_of_iso eIsoY.symm⟩
    have h3 : W.W.objects.prop ⟨op S⟩ ((a_S.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₂⟩⟩) ↔
        (∃ k : S ⟶ W_S, k ≫ i_W = f ≫ pr₂) := by
      constructor
      · intro hmem
        let objP : CategoricalPullback ((W.W.inclusionOver Y).left.app ⟨op S⟩).toFunctor
            (a_S.app ⟨op S⟩).toFunctor :=
          ⟨⟨(a_S.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ pr₂⟩⟩, hmem⟩, ⟨⟨f ≫ pr₂⟩⟩, Iso.refl _⟩
        have : (R_W.equiv (op S)).IsEquivalence := R_W.isEquivalence (op S)
        let pre := (R_W.equiv (op S)).objPreimage objP
        let k : S ⟶ W_S := e_W.hom.app (op S) pre.down.as
        refine ⟨k, ?_⟩
        have h1' : (e_W.inv ≫ R_W.toBase).app (op S) k = k ≫ i_W := by rw [he_W]; rfl
        have h2' : e_W.inv.app (op S) k = pre.down.as := by
          change (e_W.hom.app (op S) ≫ e_W.inv.app (op S)) pre.down.as = pre.down.as
          rw [← NatTrans.comp_app, e_W.hom_inv_id]; rfl
        rw [← h1']
        change R_W.toBase.app (op S) (e_W.inv.app (op S) k) = f ≫ pr₂
        rw [h2']
        exact hom_eq (yoneda.obj S_U) ((R_W.equiv (op S)).objObjPreimageIso objP).hom.snd
      · rintro ⟨k, hk⟩
        have hObj := ((a_W.app ⟨op S⟩).toFunctor.obj ⟨⟨k⟩⟩).property
        have heq : (a_S.app ⟨op S⟩).toFunctor.obj ⟨⟨k ≫ i_W⟩⟩ =
            ((a_W.vcomp W.W.objects.ι).app ⟨op S⟩).toFunctor.obj ⟨⟨k⟩⟩ := by
          rw [haW_comp]; rfl
        rw [← hk, heq]
        exact hObj
    have h4 : (∃ k : S ⟶ W_S, k ≫ i_W = f ≫ pr₂) ↔ (∃ h : S ⟶ Q, h ≫ jQ_U' = f) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨pullback.lift (f ≫ pr₁) k
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hk, Category.assoc]), ?_⟩
        apply pullback.hom_ext
        · simp [jQ_U', pr₁, π_U]
        · simp [jQ_U', pr₂, q_Q, hk]
      · rintro ⟨h, rfl⟩
        exact ⟨h ≫ q_Q, by rw [Category.assoc h jQ_U' pr₂, hjQ_pr₂, Category.assoc]⟩
    exact h1.trans (h2.trans (h3.trans h4))
  obtain ⟨φQ, hφQ⟩ := (hJW_iff_Q Q jQ_U').mpr ⟨𝟙 Q, Category.id_comp _⟩
  obtain ⟨ψQ, hψQ⟩ := (hJW_iff_Q J_W ιJW).mp ⟨𝟙 J_W, Category.id_comp _⟩
  have hjQ_mono : Mono jQ_U' := by
    refine ⟨fun {Z} g₁ g₂ h => ?_⟩
    apply pullback.hom_ext
    · have := congrArg (· ≫ pr₁) h; simpa [hjQ_pr₁] using this
    · apply (cancel_mono i_W).mp
      have := congrArg (· ≫ pr₂) h; simpa [hjQ_pr₂, Category.assoc] using this
  let eQ : Q ≅ J_W :=
    { hom := φQ
      inv := ψQ
      hom_inv_id := (cancel_mono jQ_U').mp (by rw [Category.assoc, hψQ, hφQ, Category.id_comp])
      inv_hom_id := (cancel_mono ιJW).mp (by rw [Category.assoc, hφQ, hψQ, Category.id_comp]) }
  have : IsIso eQ.hom := eQ.isIso_hom
  have : Etale eQ.hom := inferInstance
  let p_Q_W : StackInGroupoids.Hom (schemeStack Q) P_W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp p_JW
  have hpQW_et : IsRepresentableWith (HoldsViaSome @Etale) p_Q_W :=
    isRepresentableWith_etale_ofPresheafHom_vcomp eQ.hom p_JW hpJW_et
  have h1 : (show (schemeStack Q).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      p_Q_W.vcomp (P_W.inclusionOver X).left) =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
        (p_JW.vcomp (P_W.inclusionOver X).left) :=
    strongTrans_vcomp_assoc _ p_JW (P_W.inclusionOver X).left
  have h2 : (show (schemeStack Q).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
        ((HodgeAtoms.schemeStackMap ιJW).vcomp r')) =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π_U)).vcomp r := by
    have hcomp1 : eQ.hom ≫ ιJW ≫ pr₁ = π_U := by rw [← Category.assoc, hφQ, hjQ_pr₁]
    have ha1 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
          ((HodgeAtoms.schemeStackMap ιJW).vcomp r') =
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
          (HodgeAtoms.schemeStackMap ιJW)).vcomp r' :=
      (strongTrans_vcomp_assoc _ (HodgeAtoms.schemeStackMap ιJW) r').symm
    have ha2 : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
          (HodgeAtoms.schemeStackMap ιJW)).vcomp r' =
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
          (HodgeAtoms.schemeStackMap ιJW)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₁))).vcomp r :=
      (strongTrans_vcomp_assoc _ (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₁)) r).symm
    have hm1 : (HodgeAtoms.schemeStackMap eQ.hom).vcomp (HodgeAtoms.schemeStackMap ιJW) =
        HodgeAtoms.schemeStackMap (eQ.hom ≫ ιJW) := (schemeStackMap_comp_eq eQ.hom ιJW).symm
    have hm2 : (HodgeAtoms.schemeStackMap (eQ.hom ≫ ιJW)).vcomp (HodgeAtoms.schemeStackMap pr₁) =
        HodgeAtoms.schemeStackMap ((eQ.hom ≫ ιJW) ≫ pr₁) :=
      (schemeStackMap_comp_eq (eQ.hom ≫ ιJW) pr₁).symm
    have hmap : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)).vcomp
          (HodgeAtoms.schemeStackMap ιJW)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₁)) =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map π_U) := by
      change ((HodgeAtoms.schemeStackMap eQ.hom).vcomp (HodgeAtoms.schemeStackMap ιJW)).vcomp
          (HodgeAtoms.schemeStackMap pr₁) = HodgeAtoms.schemeStackMap π_U
      rw [hm1, hm2, Category.assoc, hcomp1]
    exact ha1.trans (ha2.trans (congrArg (fun φ : (schemeStack Q).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor => φ.vcomp r) hmap))
  exact ⟨p_Q_W, hpQW_et,
    ⟨eqToIso h1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eQ.hom)) cell_JW ≪≫
      eqToIso h2⟩⟩

/-- Given an integral locally Noetherian étale chart `q_int : h_{U_int} ⟶ V₀` factoring through an
open subscheme `ιU_Q : U_int ⟶ Q = U ×_T W_S` around a point `u_s` over `s_Q(z₀)` whose generic
point maps outside `Z₀ = Z_X(σ)`, the vanishing ideal sheaf `J_int` of `σ` on `U_int` has
`J_int.stalkIdeal u_s = maximalIdeal`, and `𝒪_{U_int, u_s}` is a DVR (hence integrally closed). -/
private theorem section_case_dvr_stalk_of_chart
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X)
    (s : StackOver.Hom Y X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (σ : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
          ⟨op T⟩ x ↔
        ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (V₀ : IntegralClosedSubstack X)
    {T U S_U W_S U_int : Scheme.{u}}
    [IsIntegral U_int] [IsLocallyNoetherian U_int]
    (uT : U ⟶ T) (j : S_U ⟶ U) [AlgebraicGeometry.IsClosedImmersion j]
    [Etale (j ≫ uT)]
    (i_W : W_S ⟶ S_U) [AlgebraicGeometry.IsClosedImmersion i_W]
    (z₀ : W_S) (hfield_WS : IsField (W_S.presheaf.stalk z₀))
    (r : StackInGroupoids.Hom (schemeStack U) X.X)
    (b : StackInGroupoids.Hom (schemeStack S_U) Y.X)
    (hsq_b : IsTwoCartesian b (HodgeAtoms.schemeStackMap j) s.left r)
    (hreg : ∀ w : S_U, ∃ (U0 : U.affineOpens), j w ∈ U0.1 ∧
      ∃ f : Γ(U, U0.1), RingTheory.Sequence.IsRegular Γ(U, U0.1) [f] ∧
        Ideal.span {f} = j.ker.ideal U0)
    (ιU_Q : U_int ⟶ pullback uT (i_W ≫ (j ≫ uT))) [IsOpenImmersion ιU_Q]
    (u_s : U_int)
    (hu_s_Q : ιU_Q u_s =
      (pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [Category.assoc]) :
        W_S ⟶ pullback uT (i_W ≫ (j ≫ uT))) z₀)
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hr_int_iso : Nonempty ((show (schemeStack U_int).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        q_int.vcomp (V₀.W.inclusionOver X).left) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ιU_Q ≫ pullback.fst uT (i_W ≫ (j ≫ uT))))).vcomp r))
    (hgen_not_Z₀ : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int
        (genericPoint U_int)) ∉
      Set.range (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).pointsMap) :
    ∃ J_int : U_int.IdealSheafData,
      (∀ (S : Scheme.{u}) (f : S ⟶ U_int),
        (∃ g : S ⟶ J_int.subscheme, g ≫ J_int.subschemeι = f) ↔
          (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
            ⟨op S⟩ (((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) ∧
      IsLocalRing.maximalIdeal (U_int.presheaf.stalk u_s) = J_int.stalkIdeal u_s ∧
      IsDiscreteValuationRing (U_int.presheaf.stalk u_s) ∧
      IsIntegrallyClosed (U_int.presheaf.stalk u_s) := by
  classical
  let Z₀ : ClosedSubstack X.X :=
    locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ
  let v : S_U ⟶ T := j ≫ uT
  let Q : Scheme.{u} := pullback uT (i_W ≫ v)
  let π_U : Q ⟶ U := pullback.fst uT (i_W ≫ v)
  let s_Q : W_S ⟶ Q := pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [v, Category.assoc])
  have hsQ_fst : s_Q ≫ π_U = i_W ≫ j := pullback.lift_fst _ _ _
  let π_int : U_int ⟶ U := ιU_Q ≫ π_U
  obtain ⟨J_int, hJ_int⟩ :=
    locallyFreeSectionZero_fiberRepresentation hX.1 F ⟨inferInstance, inferInstance⟩ σ U_int
      (q_int.vcomp (V₀.W.inclusionOver X).left)
  have hJ_int_prop : ∀ (S : Scheme.{u}) (f : S ⟶ U_int),
      (∃ g : S ⟶ J_int.subscheme, g ≫ J_int.subschemeι = f) ↔
        Z₀.objects.prop ⟨op S⟩
          (((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) :=
    fun S f => (hJ_int S f).trans
      (locallyFreeSectionZeroSubstack_objects_prop hX.1 F ⟨inferInstance, inferInstance⟩ σ S _).symm
  have hJ_iff_pullback : ∀ (S : Scheme.{u}) (f : S ⟶ U_int),
      (∃ g : S ⟶ J_int.subscheme, g ≫ J_int.subschemeι = f) ↔
        (∃ h : S ⟶ pullback j π_int, h ≫ pullback.snd j π_int = f) := by
    intro S f
    have hIso_r : ((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅
        (r.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ π_int⟩⟩ :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hr_int_iso.some ⟨op S⟩)).app ⟨⟨f⟩⟩
    have : Z₀.objects.IsClosedUnderIsomorphisms := Z₀.isClosedUnderIsomorphisms
    have : (Z₀.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms :=
      Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := Z₀.objects) ⟨op S⟩
    have hZ₀_iff : Z₀.objects.prop ⟨op S⟩
          (((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) ↔
        Z₀.objects.prop ⟨op S⟩ ((r.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ π_int⟩⟩) :=
      ⟨(Z₀.objects.prop ⟨op S⟩).prop_of_iso hIso_r,
       (Z₀.objects.prop ⟨op S⟩).prop_of_iso hIso_r.symm⟩
    refine (hJ_int_prop S f).trans (hZ₀_iff.trans ((hD S _).trans ?_))
    obtain ⟨cell_b, hEquiv_b⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hsq_b
    constructor
    · rintro ⟨y, ⟨ey⟩⟩
      let cObj : CategoricalPullback (s.left.app ⟨op S⟩).toFunctor (r.app ⟨op S⟩).toFunctor :=
        ⟨y, ⟨⟨f ≫ π_int⟩⟩, ey⟩
      have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} s.left r b
          (HodgeAtoms.schemeStackMap j) cell_b).app ⟨op S⟩).toFunctor.IsEquivalence :=
        hEquiv_b (op S)
      let pre := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} s.left r b
          (HodgeAtoms.schemeStackMap j) cell_b).app ⟨op S⟩).toFunctor.objPreimage cObj
      let epre := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} s.left r b
          (HodgeAtoms.schemeStackMap j) cell_b).app ⟨op S⟩).toFunctor.objObjPreimageIso cObj
      have hgj : pre.down.as ≫ j = f ≫ π_int := by
        have h := hom_eq (yoneda.obj U) epre.hom.snd
        change pt (yoneda.obj U)
            (((HodgeAtoms.schemeStackMap j).app ⟨op S⟩).toFunctor.obj pre) =
          pt (yoneda.obj U) ⟨⟨f ≫ π_int⟩⟩ at h
        rw [HodgeAtoms.schemeStackMap_def] at h
        exact h
      exact ⟨pullback.lift pre.down.as f hgj, pullback.lift_snd _ _ _⟩
    · rintro ⟨h, hh⟩
      let g : S ⟶ S_U := h ≫ pullback.fst j π_int
      have hgj : g ≫ j = f ≫ π_int := by
        dsimp [g]; rw [Category.assoc, pullback.condition, ← Category.assoc, hh]
      refine ⟨(b.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩, ⟨?_⟩⟩
      let e_app := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell_b ⟨op S⟩)).app ⟨⟨g⟩⟩
      have hcomp : (((HodgeAtoms.schemeStackMap j).vcomp r).app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩ =
          (r.app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ π_int⟩⟩ := by
        rw [HodgeAtoms.schemeStackMap_def]
        change (r.app ⟨op S⟩).toFunctor.obj ⟨⟨g ≫ j⟩⟩ = _
        rw [hgj]
      exact e_app ≪≫ eqToIso hcomp
  obtain ⟨φJ, hφJ⟩ := (hJ_iff_pullback J_int.subscheme J_int.subschemeι).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨ψJ, hψJ⟩ := (hJ_iff_pullback (pullback j π_int) (pullback.snd j π_int)).mpr
    ⟨𝟙 _, Category.id_comp _⟩
  let eJ : J_int.subscheme ≅ pullback j π_int :=
    { hom := φJ
      inv := ψJ
      hom_inv_id := (cancel_mono J_int.subschemeι).mp (by rw [Category.assoc, hψJ, hφJ, Category.id_comp])
      inv_hom_id := (cancel_mono (pullback.snd j π_int)).mp (by rw [Category.assoc, hφJ, hψJ, Category.id_comp]) }
  have hJ_eq_comap : J_int = j.ker.comap π_int := by
    have : IsIso eJ.inv := eJ.isIso_inv
    have h1 : (pullback.snd j π_int).ker = J_int := by
      rw [← hψJ, Scheme.Hom.ker_comp_of_isIso eJ.inv, Scheme.IdealSheafData.ker_subschemeι]
    have h2 : (pullback.snd j π_int).ker = (pullback.fst π_int j).ker := by
      rw [← pullbackSymmetry_hom_comp_snd π_int j]
      exact (Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry π_int j).hom
        (pullback.snd j π_int)).symm
    rw [← h1, h2, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  let s_Q_lift : W_S ⟶ pullback j π_U := pullback.lift i_W s_Q (by simp [s_Q, π_U, hsQ_fst])
  have hsQ_open : IsOpenImmersion s_Q_lift :=
    section_case_pullback_diagonal_open_immersion uT j i_W
  let ePB_U : pullback j π_int ≅ pullback (pullback.snd j π_U) ιU_Q :=
    { hom := pullback.lift
        (pullback.lift (pullback.fst j π_int) (pullback.snd j π_int ≫ ιU_Q)
          (by rw [Category.assoc]; exact pullback.condition))
        (pullback.snd j π_int)
        (by simp)
      inv := pullback.lift (pullback.fst _ _ ≫ pullback.fst j π_U) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition]; rfl)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;> simp [pullback.condition]
        · simp }
  let W_int : Scheme.{u} := pullback s_Q_lift (pullback.fst (pullback.snd j π_U) ιU_Q)
  let s_W : W_int ⟶ pullback j π_int := pullback.snd _ _ ≫ ePB_U.inv
  have : IsIso ePB_U.inv := ePB_U.isIso_inv
  have : IsOpenImmersion ePB_U.inv := inferInstance
  have : IsOpenImmersion s_W := inferInstance
  let j_Wint : W_int ⟶ W_S := pullback.fst _ _
  have : IsOpenImmersion j_Wint := inferInstance
  let w_PB : ↥(pullback j π_U) := s_Q_lift z₀
  have hw_PB_snd : pullback.snd j π_U w_PB = ιU_Q u_s := by
    change (s_Q_lift ≫ pullback.snd j π_U) z₀ = ιU_Q u_s
    rw [pullback.lift_snd, hu_s_Q]
  obtain ⟨w_mid, hw_mid_fst, hw_mid_snd⟩ :=
    Scheme.Pullback.exists_preimage_pullback w_PB u_s hw_PB_snd
  obtain ⟨w₀, hw₀_fst, hw₀_snd⟩ :=
    Scheme.Pullback.exists_preimage_pullback z₀ w_mid hw_mid_fst.symm
  let w_J : J_int.subscheme := eJ.inv (s_W w₀)
  have hw_J_ι : J_int.subschemeι w_J = u_s := by
    have h1' : J_int.subschemeι w_J = (eJ.inv ≫ J_int.subschemeι) (s_W w₀) := rfl
    rw [h1', hψJ]
    change (pullback.snd _ _ ≫ ePB_U.inv ≫ pullback.snd j π_int) w₀ = u_s
    have h2' : ePB_U.inv ≫ pullback.snd j π_int = pullback.snd (pullback.snd j π_U) ιU_Q :=
      pullback.lift_snd _ _ _
    rw [h2']
    change (pullback.snd (pullback.snd j π_U) ιU_Q)
      ((pullback.snd s_Q_lift (pullback.fst (pullback.snd j π_U) ιU_Q)) w₀) = u_s
    rw [hw₀_snd, hw_mid_snd]
  have hfield_J : IsField (J_int.subscheme.presheaf.stalk w_J) := by
    have : IsIso eJ.inv := eJ.isIso_inv
    have : IsOpenImmersion eJ.inv := inferInstance
    have : IsOpenImmersion (s_W ≫ eJ.inv) := inferInstance
    have h1 : IsIso ((s_W ≫ eJ.inv).stalkMap w₀) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := s_W ≫ eJ.inv)).mp inferInstance).2 w₀
    have h2 : IsIso (j_Wint.stalkMap w₀) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := j_Wint)).mp inferInstance).2 w₀
    let e1 : J_int.subscheme.presheaf.stalk w_J ≃+* W_int.presheaf.stalk w₀ :=
      (@asIso _ _ _ _ ((s_W ≫ eJ.inv).stalkMap w₀) h1).commRingCatIsoToRingEquiv
    let e2 : W_S.presheaf.stalk (j_Wint w₀) ≃+* W_int.presheaf.stalk w₀ :=
      (@asIso _ _ _ _ (j_Wint.stalkMap w₀) h2).commRingCatIsoToRingEquiv
    have hfield_Wint : IsField (W_int.presheaf.stalk w₀) :=
      (MulEquiv.isField_congr e2.toMulEquiv).mp (hw₀_fst.symm ▸ hfield_WS)
    exact (MulEquiv.isField_congr e1.toMulEquiv).mpr hfield_Wint
  have hmax_eq : IsLocalRing.maximalIdeal (U_int.presheaf.stalk u_s) = J_int.stalkIdeal u_s := by
    have hfield_quot : IsField (U_int.presheaf.stalk u_s ⧸ J_int.stalkIdeal u_s) := by
      let eQ := J_int.stalkQuotientStalkIdealEquiv w_J
      rw [hw_J_ι] at eQ
      exact (MulEquiv.isField_congr eQ.toMulEquiv).mpr hfield_J
    exact (IsLocalRing.eq_maximalIdeal
      (Ideal.Quotient.maximal_of_isField (J_int.stalkIdeal u_s) hfield_quot)).symm
  have hπ_us : π_int u_s = j (i_W z₀) := by
    change π_U (ιU_Q u_s) = j (i_W z₀)
    rw [hu_s_Q]
    exact congrFun (congrArg (fun g : W_S ⟶ U => (g : W_S → U)) hsQ_fst) z₀
  obtain ⟨U₀, hjU₀, f_reg, -, hspan_j⟩ := hreg (i_W z₀)
  let f_u : U_int.presheaf.stalk u_s :=
    (π_int.stalkMap u_s).hom (U.presheaf.germ U₀ (π_int u_s) (hπ_us.symm ▸ hjU₀) f_reg)
  have hJ_span : J_int.stalkIdeal u_s = Ideal.span {f_u} := by
    rw [hJ_eq_comap, Scheme.IdealSheafData.stalkIdeal_comap,
      j.ker.stalkIdeal_eq_map U₀ (π_int u_s) (hπ_us.symm ▸ hjU₀), ← hspan_j,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hnotfield : ¬ IsField (U_int.presheaf.stalk u_s) := by
    intro hfield
    have hdim0 : ringKrullDim (U_int.presheaf.stalk u_s) = 0 :=
      ringKrullDim_eq_zero_of_isField hfield
    have hcoht0 : Order.coheight u_s = 0 := by
      have h := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight u_s
      rw [hdim0] at h
      exact WithBot.coe_injective (by simpa using h.symm)
    have hus_gen : u_s = genericPoint U_int := by
      have hsp : genericPoint U_int ⤳ u_s := genericPoint_specializes u_s
      by_contra hne
      have hlt : Order.coheight (genericPoint U_int) < Order.coheight u_s :=
        Stacks.AlgebraicGeometry.coheight_lt_coheight_of_specializes U_int hsp (fun h => hne h.symm)
      rw [hcoht0] at hlt
      exact not_lt_bot hlt
    have hgen_in_Z₀ : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int
        q_int (genericPoint U_int)) ∈ Set.range Z₀.pointsMap := by
      rw [← hus_gen]
      let S_u := Spec (J_int.subscheme.residueField w_J)
      let g_u : S_u ⟶ J_int.subscheme := J_int.subscheme.fromSpecResidueField w_J
      let f_su : S_u ⟶ U_int := g_u ≫ J_int.subschemeι
      have hxZ₀ := (hJ_int_prop S_u f_su).mp ⟨g_u, rfl⟩
      let x_S := ((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S_u⟩).toFunctor.obj ⟨⟨f_su⟩⟩
      let p_Z : dmFiniteTypeProperStacks.points Z₀.toStack :=
        Quot.mk _ ⟨S_u, ⟨J_int.subscheme.residueField w_J, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ⟨x_S, hxZ₀⟩⟩
      refine ⟨p_Z, ?_⟩
      have hV0_pt : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U_int
            (q_int.vcomp (V₀.W.inclusionOver X).left) u_s := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver X V₀.W]
        exact stackPointsMap_pointOfScheme q_int (V₀.W.inclusionOver X).left u_s
      rw [hV0_pt]
      let s₀ : S_u := IsLocalRing.closedPoint (J_int.subscheme.residueField w_J)
      have hfs₀ : f_su s₀ = u_s := by
        change J_int.subschemeι (J_int.subscheme.fromSpecResidueField w_J s₀) = u_s
        rw [Scheme.fromSpecResidueField_apply, hw_J_ι]
      have hpre := StackPoints.ofScheme_precomp (q_int.vcomp (V₀.W.inclusionOver X).left) f_su s₀
      rw [hfs₀] at hpre
      change (Quot.mk _ ⟨S_u, _, x_S⟩ : dmFiniteTypeProperStacks.points X.X) =
        StackPoints.ofScheme (q_int.vcomp (V₀.W.inclusionOver X).left) u_s
      rw [← hpre]
      let g_res : Spec (S_u.residueField s₀) ⟶ S_u := S_u.fromSpecResidueField s₀
      have hidf : (((ofPresheafHom (yoneda.map f_su)).vcomp
            (q_int.vcomp (V₀.W.inclusionOver X).left)).app ⟨op S_u⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S_u ⟶ S_u)) from ⟨⟨𝟙 S_u⟩⟩) = x_S := by
        change ((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S_u⟩).toFunctor.obj
          ⟨⟨𝟙 S_u ≫ f_su⟩⟩ = x_S
        rw [Category.id_comp]
      refine Quot.sound ⟨Spec (S_u.residueField s₀),
        ⟨S_u.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, g_res, 𝟙 _, ⟨?_⟩⟩
      exact (X.X.toSchPseudofunctor.map g_res.op.toLoc).toFunctor.mapIso (eqToIso hidf.symm) ≪≫
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _).symm
    exact hgen_not_Z₀ hgen_in_Z₀
  have hprin : (IsLocalRing.maximalIdeal (U_int.presheaf.stalk u_s)).IsPrincipal :=
    ⟨f_u, by rw [hmax_eq, hJ_span]⟩
  have hDVR : IsDiscreteValuationRing (U_int.presheaf.stalk u_s) :=
    ((IsDiscreteValuationRing.TFAE (U_int.presheaf.stalk u_s) hnotfield).out 1 5).mpr hprin
  have hIC : IsIntegrallyClosed (U_int.presheaf.stalk u_s) := by
    have : IsPrincipalIdealRing (U_int.presheaf.stalk u_s) := inferInstance
    have : UniqueFactorizationMonoid (U_int.presheaf.stalk u_s) :=
      PrincipalIdealRing.to_uniqueFactorizationMonoid
    exact UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact ⟨J_int, hJ_int_prop, hmax_eq, hDVR, hIC⟩

/-- Whiskering a 2-isomorphism `p ≫ ι_Z ≅ g ≫ r` on the left by a scheme morphism `f` gives a
2-isomorphism `(f ≫ p) ≫ ι_Z ≅ (f ≫ g) ≫ r`. -/
private theorem section_case_whisker_chart_iso
    {B : Scheme.{u}} {X : StackOver B} {Z : ClosedSubstack X.X}
    {U₁ U₂ U₃ : Scheme.{u}} (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃)
    (p : StackInGroupoids.Hom (schemeStack U₂) Z.toStack)
    (r : StackInGroupoids.Hom (schemeStack U₃) X.X)
    (e : (show (schemeStack U₂).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        p.vcomp (Z.inclusionOver X).left) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp r) :
    Nonempty ((show (schemeStack U₁).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp p).vcomp (Z.inclusionOver X).left) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f ≫ g))).vcomp r) := by
  have h1 : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp p).vcomp (Z.inclusionOver X).left =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp (p.vcomp (Z.inclusionOver X).left) :=
    strongTrans_vcomp_assoc _ p (Z.inclusionOver X).left
  have h2 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f ≫ g))).vcomp r =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp r) := by
    have ha : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))).vcomp r =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp r) :=
      strongTrans_vcomp_assoc _ _ r
    have hcomp : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (f ≫ g)) :
          (schemeStack U₁).toSchPseudofunctor ⟶ (schemeStack U₃).toSchPseudofunctor) =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)) := by
      change Pseudofunctor.ofPresheafMap (yoneda.map (f ≫ g)) =
        (Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp
          (Pseudofunctor.ofPresheafMap (yoneda.map g))
      rw [← HodgeAtoms.schemeStackMap_def, ← HodgeAtoms.schemeStackMap_def,
        ← HodgeAtoms.schemeStackMap_def]
      exact (schemeStackMap_comp_eq f g).symm
    exact (congrArg (fun φ : (schemeStack U₁).toSchPseudofunctor ⟶
      (schemeStack U₃).toSchPseudofunctor => φ.vcomp r) hcomp).trans ha
  exact ⟨eqToIso h1 ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) e ≪≫
    eqToIso h2.symm⟩

/-- In the section case of the divisor lemma, there exists an integral locally Noetherian étale
scheme chart `q_int : h_{U_int} ⟶ V₀` around a point `u_s` mapping to `s(η_W) = η_{V_s}` whose
local ring `𝒪_{U_int, u_s}` is a DVR (hence integrally closed) with maximal ideal equal to the
stalk of the vanishing ideal `J_int` of `σ`, while `genericPoint U_int` maps outside `Z_X(σ)`. -/
theorem section_case_dvr_chart_of_section
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (s.left.vcomp q.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (σ : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
          ⟨op T⟩ x ↔
        ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (W : IntegralClosedSubstack Y) (k : ℤ)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (V_s : IntegralClosedSubstack X)
    (hVs_dim : V_s.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hVs_char : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      V_s.W.objects.prop ⟨op T⟩ x ↔
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
            ⟨op T⟩ x ∧
          W.W.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x))
    (V₀ : IntegralClosedSubstack X) (hV₀_comp : IsInverseImageComponent q W V₀)
    (hV₀_uniq : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent q W Z →
      (∃ (k' : Type u) (_hk' : Field k')
        (w : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of k'))⟩),
        Z.W.objects.prop ⟨op (Spec (CommRingCat.of k'))⟩
          ((s.left.app ⟨op (Spec (CommRingCat.of k'))⟩).toFunctor.obj w.obj)) →
      Z = V₀) :
    ∃ (U_int : Scheme.{u}) (_hU_int : IsIntegral U_int) (_hU_noeth : IsLocallyNoetherian U_int)
      (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
      (_hq_et : IsRepresentableWith (HoldsViaSome @Etale) q_int)
      (u_s : U_int)
      (η_W : dmFiniteTypeProperStacks.points W.W.toStack)
      (J_int : U_int.IdealSheafData),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) η_W Set.univ ∧
      V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) =
        stackPointsMap s.left (W.W.pointsMap η_W) ∧
      V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int
          (genericPoint U_int)) ∉
        Set.range (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).pointsMap ∧
      (∀ (S : Scheme.{u}) (f : S ⟶ U_int),
        (∃ g : S ⟶ J_int.subscheme, g ≫ J_int.subschemeι = f) ↔
          (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
            ⟨op S⟩ (((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) ∧
      IsLocalRing.maximalIdeal (U_int.presheaf.stalk u_s) = J_int.stalkIdeal u_s ∧
      IsDiscreteValuationRing (U_int.presheaf.stalk u_s) ∧
      IsIntegrallyClosed (U_int.presheaf.stalk u_s) := by
  classical
  let Z₀ : ClosedSubstack X.X :=
    locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ
  -- Step 1: Build the chart data `(a₀, U, uT, S_U, j, v, b, hsq_b, hreg)` from Piece 3a.
  obtain ⟨T, a₀, ha₀_et, ha₀_surj⟩ := hY.1.exists_etale_atlas
  have ha₀_sm : IsRepresentableWith (HoldsViaSome @Smooth) a₀ := by
    refine ⟨ha₀_et.1, ha₀_et.2.1, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := ha₀_et.2.2 T' t'
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let a : SmoothAtlas Y.X.toSchPseudofunctor := ⟨T, a₀, ha₀_sm, ha₀_surj⟩
  have hY_lft_T : LocallyOfFiniteType (Y.atlasStr a) := by
    obtain ⟨hYalg, A0, -, hlft0⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Y).mp hY.2.2
    exact finite_type_atlas_lft_transfer Y hYalg A0 a hlft0
  have hPdm : IsDeligneMumford (twoFibreProductStack q.left a.map) :=
    dmStackFibreProduct_isDeligneMumford q.left a.map hX.1 hY.1 (schemeStack_isDeligneMumford T)
  obtain ⟨U, p, hp_et, hp_surj⟩ := hPdm.exists_etale_atlas
  obtain ⟨hNoethT, hFlat, hPure, hLft, hLFP, S_U, j, hj_ci, hv_et, hv_surj, hsmooth,
      ⟨b, hsq_b⟩, hreg⟩ :=
    section_case_stack_chart_smooth_locus_iso hX hY q hq hpure s Gamma hs a U p hp_et hp_surj
  let uT : U ⟶ T :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map)))
  let r : StackInGroupoids.Hom (schemeStack U) X.X :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left a.map)
  let v : S_U ⟶ T := j ≫ uT
  have : IsLocallyNoetherian T := hNoethT
  have : LocallyOfFinitePresentation uT := hLFP
  have : AlgebraicGeometry.IsClosedImmersion j := hj_ci
  have : Etale v := hv_et
  have : Surjective v := hv_surj
  -- Step 2: Pull back `W.W` along `a_S = v ≫ a₀` to get `W_S ↪ S_U` and `Q = U ×_T W_S`.
  let a_S : StackInGroupoids.Hom (schemeStack S_U) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)).vcomp a₀
  have haS_et : IsRepresentableWith (HoldsViaSome @Etale) a_S :=
    isRepresentableWith_etale_ofPresheafHom_vcomp v a₀ ha₀_et
  have haS_surj : IsRepresentableWith (HoldsViaSome @Surjective) a_S := by
    have hv_rep_et : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v) :
          (schemeStack S_U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :=
      schemeMap_isRepresentableWith v hv_et
    have hv_rep_surj : IsRepresentableWith (HoldsViaSome @Surjective)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v) :
          (schemeStack S_U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :=
      schemeMap_isRepresentableWith v hv_surj
    exact compositionRepresentableSurjective _ _ hv_rep_et hv_rep_surj ha₀_surj
  let : W.W.objects.IsClosedUnderIsomorphisms := W.W.isClosedUnderIsomorphisms
  let : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  obtain ⟨R_W, hRW⟩ := W.W.isClosedImmersion.2.2 S_U a_S
  let W_S : Scheme.{u} := hRW.1.pullback (𝟙 (yoneda.obj S_U))
  let i_W : W_S ⟶ S_U := hRW.1.snd (𝟙 (yoneda.obj S_U))
  let fst_W : yoneda.obj W_S ⟶ R_W.space := hRW.1.fst (𝟙 (yoneda.obj S_U))
  have hsq_W : IsPullback fst_W (yoneda.map i_W) R_W.toBase (𝟙 (yoneda.obj S_U)) :=
    hRW.1.isPullback (𝟙 (yoneda.obj S_U))
  have : AlgebraicGeometry.IsClosedImmersion i_W := hRW.2 (𝟙 (yoneda.obj S_U)) fst_W i_W hsq_W
  have : IsIso fst_W := hsq_W.isIso_fst_of_isIso inferInstance
  let e_W : R_W.space ≅ yoneda.obj W_S := (asIso fst_W).symm
  have he_W : e_W.inv ≫ R_W.toBase = yoneda.map i_W := by
    change fst_W ≫ R_W.toBase = yoneda.map i_W
    simpa using hsq_W.w
  obtain ⟨a_W, haW_comp, haW_rep⟩ :=
    fullSubstack_pullback_atlas_with_comp (Z := Y) W.W.objects W.W.isStack a_S i_W R_W e_W he_W
  have haW_et : IsRepresentableWith (HoldsViaSome @Etale) a_W := haW_rep _ haS_et
  have haW_surj : IsRepresentableWith (HoldsViaSome @Surjective) a_W := haW_rep _ haS_surj
  have : IsReduced W_S := W.etaleAtlases_reduced W_S a_W haW_et haW_surj
  have hY_lft_T' : LocallyOfFiniteType (Y.atlasStr a) := hY_lft_T
  let pW_S : W_S ⟶ Spec (CommRingCat.of K) := i_W ≫ v ≫ Y.atlasStr a
  have : LocallyOfFiniteType pW_S := by dsimp [pW_S]; infer_instance
  have : IsLocallyNoetherian W_S := LocallyOfFiniteType.isLocallyNoetherian pW_S
  have haW_comp' : a_W.vcomp (W.W.inclusionOver Y).left =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i_W ≫ v))).vcomp a₀ := by
    change a_W.vcomp W.W.objects.ι = _
    rw [haW_comp]
    dsimp [a_S]
    have hcomp : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)) =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i_W ≫ v)) := by
      change (Pseudofunctor.ofPresheafMap (yoneda.map i_W)).vcomp
          (Pseudofunctor.ofPresheafMap (yoneda.map v)) =
        Pseudofunctor.ofPresheafMap (yoneda.map (i_W ≫ v))
      rw [← HodgeAtoms.schemeStackMap_def, ← HodgeAtoms.schemeStackMap_def,
        ← HodgeAtoms.schemeStackMap_def]
      exact (schemeStackMap_comp_eq i_W v).symm
    have hassoc : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)).vcomp a₀) =
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v))).vcomp a₀ :=
      (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)) a₀).symm
    exact hassoc.trans (congrArg (fun f : (schemeStack W_S).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor => f.vcomp a₀) hcomp)
  obtain ⟨p_Q_raw, hpQ_et_raw, hpQ_surj, hpQ_pts_raw⟩ :=
    pullback_atlas_base_change q.left (W.W.inclusionOver Y).left a₀ p hp_et hp_surj
      (i_W ≫ v) a_W haW_et haW_surj haW_comp'
  let Q : Scheme.{u} := pullback uT (i_W ≫ v)
  let p_Q : StackInGroupoids.Hom (schemeStack Q)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) := p_Q_raw
  have hpQ_et : IsRepresentableWith (HoldsViaSome @Etale) p_Q := hpQ_et_raw
  have hpQ_pts : ∀ c : Q,
      dmFiniteTypeProperStacks.pointOfScheme X.X Q
        (p_Q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)) c =
      dmFiniteTypeProperStacks.pointOfScheme X.X U r ((pullback.fst uT (i_W ≫ v)).base c) :=
    hpQ_pts_raw
  let π_U : Q ⟶ U := pullback.fst uT (i_W ≫ v)
  let q_Q : Q ⟶ W_S := pullback.snd uT (i_W ≫ v)
  have : LocallyOfFiniteType uT := hLft
  have : LocallyOfFiniteType q_Q := inferInstance
  have : LocallyOfFinitePresentation q_Q := inferInstance
  have : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian q_Q
  let s_Q : W_S ⟶ Q := pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [v, Category.assoc])
  have hsQ_fst : s_Q ≫ π_U = i_W ≫ j := pullback.lift_fst _ _ _
  have hsQ_snd : s_Q ≫ q_Q = 𝟙 W_S := pullback.lift_snd _ _ _
  -- Step 2b: Obtain `p_Q_W : h_Q ⟶ (W.W.inverseImage q.left).toStack` representable étale
  -- with a 2-iso `p_Q_W ≫ ι_{q⁻¹W} ≅ π_U ≫ r`.
  let P_W : ClosedSubstack X.X := W.W.inverseImage q.left
  obtain ⟨p_Q_W, hpQW_et, hpQW_iso⟩ :=
    section_case_inverseImage_chart_iso q W a₀ ha₀_et p hp_et v i_W R_W e_W he_W a_W haW_comp
      uT rfl r rfl
  -- Step 3: Restrict `Q` to `V = q_Q.smoothLocus` and pick a generic point `z₀ ∈ W_S` over `η_W`.
  let V_op : Q.Opens := q_Q.smoothLocus
  let V : Scheme.{u} := V_op.toScheme
  let q_V : V ⟶ W_S := V_op.ι ≫ q_Q
  have : Smooth q_V := AlgebraicGeometry.Scheme.Hom.smooth_smoothLocus_ι_comp q_Q
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (q_V ≫ pW_S)
  have hsQ_smooth : ∀ w : W_S, s_Q w ∈ q_Q.smoothLocus := by
    intro w
    apply AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd uT (i_W ≫ v)
    change π_U (s_Q w) ∈ uT.smoothLocus
    have hw : π_U (s_Q w) = j (i_W w) :=
      congrFun (congrArg (fun g : W_S ⟶ U => (g : W_S → U)) hsQ_fst) w
    rw [hw]
    exact hsmooth (i_W w)
  let s_V : W_S ⟶ V :=
    IsOpenImmersion.lift V_op.ι s_Q (by rintro _ ⟨w, rfl⟩; exact ⟨⟨s_Q w, hsQ_smooth w⟩, rfl⟩)
  have hsV_ι : s_V ≫ V_op.ι = s_Q := IsOpenImmersion.lift_fac _ _ _
  have hsV_sec : s_V ≫ q_V = 𝟙 W_S := by
    dsimp [q_V]; rw [← Category.assoc, hsV_ι, hsQ_snd]
  let p_V : StackInGroupoids.Hom (schemeStack V)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp p_Q
  have hpV_et : IsRepresentableWith (HoldsViaSome @Etale) p_V :=
    isRepresentableWith_etale_ofPresheafHom_vcomp V_op.ι p_Q hpQ_et
  -- Step 4: Find a generic point `z₀` of an irreducible component of `W_S` mapping to `η_W` and an
  -- integral open `U_int ⊆ V` around `s_V z₀`, reusing `section_case_integral_chart_component_length_one`
  -- style construction directly so `U_int ⟶ U` is explicitly `U_op.ι ≫ ιV0 ≫ V_op.ι ≫ π_U`.
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have haW_sm : IsRepresentableWith (HoldsViaSome @Smooth) a_W := by
    refine ⟨haW_et.1, haW_et.2.1, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := haW_et.2.2 T' t'
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let atlasW : SmoothAtlas W.W.toStack.toSchPseudofunctor := ⟨W_S, a_W, haW_sm, haW_surj⟩
  have haW_surj_pts : Function.Surjective
      (fun x : W_S => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W x) :=
    (points_atlas_and_space_agreement.2 atlasW).2.2
  have haW_cont : Continuous
      (fun x : W_S => dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W x) :=
    (points_atlas_and_space_agreement.2 atlasW).1
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  obtain ⟨η_W, hηW_gen⟩ := HodgeAtoms.Stack.integral_points_generic W
  obtain ⟨z₁, hz₁⟩ := haW_surj_pts η_W
  let C₀ : Set W_S := irreducibleComponent z₁
  have hC₀ : C₀ ∈ irreducibleComponents W_S := irreducibleComponent_mem_irreducibleComponents z₁
  obtain ⟨z₀, hz₀C₀⟩ := QuasiSober.sober hC₀.1 (isClosed_of_mem_irreducibleComponents C₀ hC₀)
  have hz₀_sp : z₀ ⤳ z₁ := hz₀C₀.specializes mem_irreducibleComponent
  have hz₀_img : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀ = η_W := by
    have hsp1 : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀ ⤳ η_W := by
      rw [← hz₁]; exact hz₀_sp.map haW_cont
    have hsp2 : η_W ⤳ dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀ :=
      hηW_gen.specializes trivial
    have : T0Space (dmFiniteTypeProperStacks.points W.W.toStack) :=
      integralClosedSubstack_points_t0Space hY W
    exact (Specializes.antisymm hsp1 hsp2).eq
  -- Shrink `W_S` to an integral open `W0_in_A0` around `z₀`, then take `U_int ⊆ V0 = V ×_{W_S} W0_in_A0`.
  obtain ⟨_, ⟨A0_op, hA0_aff, rfl⟩, hz₀_A0, -⟩ :=
    W_S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
  let A0 : W_S.affineOpens := ⟨A0_op, hA0_aff⟩
  have hfinA0 : (irreducibleComponents A0.1.toScheme).Finite :=
    Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType K pW_S
      A0.1 A0.2.isCompact
  let zA : A0.1.toScheme := ⟨z₀, hz₀_A0⟩
  let badComps : Set (Set A0.1.toScheme) :=
    { D ∈ irreducibleComponents A0.1.toScheme | zA ∉ D }
  have hbad_fin : badComps.Finite :=
    hfinA0.subset (fun _ h => h.1)
  have hbad_closed : IsClosed (⋃ D ∈ badComps, D) :=
    hbad_fin.isClosed_biUnion (fun D hD => isClosed_of_mem_irreducibleComponents D hD.1)
  let W0_in_A0 : A0.1.toScheme.Opens := ⟨(⋃ D ∈ badComps, D)ᶜ, hbad_closed.isOpen_compl⟩
  have hzA_W0 : zA ∈ W0_in_A0 := by
    change zA ∉ ⋃ D ∈ badComps, D
    simp only [Set.mem_iUnion, not_exists, badComps, Set.mem_ofPred_eq]
    intro D ⟨_, hnot⟩; exact hnot
  have hz₀_max : IsMax z₀ :=
    (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax W_S z₀).mp
      (by change closure ({z₀} : Set W_S) ∈ irreducibleComponents W_S; rw [hz₀C₀.def]; exact hC₀)
  have : IrreducibleSpace W0_in_A0.toScheme := by
    have hgen_W0 : IsGenericPoint (⟨zA, hzA_W0⟩ : W0_in_A0.toScheme) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      simp only [Set.mem_univ, iff_true]
      let D : Set A0.1.toScheme := irreducibleComponent y.1
      have hD : D ∈ irreducibleComponents A0.1.toScheme :=
        irreducibleComponent_mem_irreducibleComponents y.1
      have hzA_D : zA ∈ D := by
        by_contra hnot
        exact y.2 (Set.mem_biUnion (⟨hD, hnot⟩ : D ∈ badComps) mem_irreducibleComponent)
      obtain ⟨d, hd⟩ := QuasiSober.sober hD.1 (isClosed_of_mem_irreducibleComponents D hD)
      have hdz0 : A0.1.ι d ⤳ z₀ := (hd.specializes hzA_D).map A0.1.ι.continuous
      have hdz : d = zA := A0.1.ι.isOpenEmbedding.injective (Specializes.antisymm hdz0 (hz₀_max hdz0)).eq
      have hspA : zA ⤳ y.1 := specializes_iff_mem_closure.mpr (by rw [← hdz, hd.def]; exact mem_irreducibleComponent)
      exact (Topology.IsInducing.subtypeVal.specializes_iff (x := ⟨zA, hzA_W0⟩) (y := y)).mp hspA
    exact { toPreirreducibleSpace := ⟨hgen_W0.def ▸ isIrreducible_singleton.closure.2⟩,
            toNonempty := ⟨⟨zA, hzA_W0⟩⟩ }
  let jW0 : W0_in_A0.toScheme ⟶ W_S := W0_in_A0.ι ≫ A0.1.ι
  have : IsOpenImmersion jW0 := inferInstance
  have : IsReduced W0_in_A0.toScheme := Stacks.AlgebraicGeometry.isReduced_of_etale jW0
  have : IsIntegral W0_in_A0.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hgenW0_eq : genericPoint W0_in_A0.toScheme = ⟨zA, hzA_W0⟩ := by
    have hsp : genericPoint W0_in_A0.toScheme ⤳ (⟨zA, hzA_W0⟩ : W0_in_A0.toScheme) :=
      genericPoint_specializes _
    have h1 : jW0 (genericPoint W0_in_A0.toScheme) ⤳ z₀ := hsp.map jW0.continuous
    exact jW0.isOpenEmbedding.injective (Specializes.antisymm h1 (hz₀_max h1)).eq
  let V0 : Scheme.{u} := pullback q_V jW0
  let q0 : V0 ⟶ W0_in_A0.toScheme := pullback.snd q_V jW0
  let ιV0 : V0 ⟶ V := pullback.fst q_V jW0
  have : IsOpenImmersion ιV0 := inferInstance
  have : Smooth q0 := inferInstance
  let s0 : W0_in_A0.toScheme ⟶ V0 :=
    pullback.lift (jW0 ≫ s_V) (𝟙 W0_in_A0.toScheme) (by rw [Category.assoc, hsV_sec, Category.comp_id, Category.id_comp])
  have hs0_sec : s0 ≫ q0 = 𝟙 W0_in_A0.toScheme := pullback.lift_snd _ _ _
  have hs0_fst : s0 ≫ ιV0 = jW0 ≫ s_V := pullback.lift_fst _ _ _
  have : LocallyOfFiniteType (jW0 ≫ pW_S) := inferInstance
  obtain ⟨_, _, _, _, hIntNbhd⟩ :=
    scheme_smooth_section_component (jW0 ≫ pW_S) q0 s0 hs0_sec
  obtain ⟨U_op, hs0_mem, hU_int⟩ := hIntNbhd (genericPoint W0_in_A0.toScheme)
  let U_int : Scheme.{u} := U_op.toScheme
  have : IsIntegral U_int := hU_int
  let ιU : U_int ⟶ V := U_op.ι ≫ ιV0
  have : IsOpenImmersion ιU := inferInstance
  have : IsLocallyNoetherian U_int := LocallyOfFiniteType.isLocallyNoetherian ιU
  let ιU_Q_op : U_int ⟶ Q := ιU ≫ V_op.ι
  have : IsOpenImmersion ιU_Q_op := inferInstance
  let π_int : U_int ⟶ U := ιU_Q_op ≫ π_U
  let p_int_raw : StackInGroupoids.Hom (schemeStack U_int)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp p_V
  have hp_int_raw_et : IsRepresentableWith (HoldsViaSome @Etale) p_int_raw :=
    isRepresentableWith_etale_ofPresheafHom_vcomp ιU p_V hpV_et
  let fstW : StackInGroupoids.Hom (twoFibreProductStack q.left (W.W.inclusionOver Y).left) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left (W.W.inclusionOver Y).left
  let r_int_raw : StackInGroupoids.Hom (schemeStack U_int) X.X := p_int_raw.vcomp fstW
  let p_int : StackInGroupoids.Hom (schemeStack U_int) P_W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU_Q_op)).vcomp p_Q_W
  have hp_int_et : IsRepresentableWith (HoldsViaSome @Etale) p_int :=
    isRepresentableWith_etale_ofPresheafHom_vcomp ιU_Q_op p_Q_W hpQW_et
  let r_int : StackInGroupoids.Hom (schemeStack U_int) X.X :=
    p_int.vcomp (P_W.inclusionOver X).left
  let u_s : U_int := ⟨s0 (genericPoint W0_in_A0.toScheme), hs0_mem⟩
  -- Compare `r_int` with `(ofPresheafHom (yoneda.map π_int)).vcomp r`.
  have hr_int_iso : Nonempty ((show (schemeStack U_int).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from r_int) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π_int)).vcomp r) :=
    section_case_whisker_chart_iso ιU_Q_op π_U p_Q_W r hpQW_iso.some
  have hr_int_pts : ∀ x : U_int,
      dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int_raw x =
        dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int x := by
    intro x
    have hraw : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int_raw x =
        dmFiniteTypeProperStacks.pointOfScheme X.X U r (π_int x) := by
      have ha1 : r_int_raw = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp
          (p_V.vcomp fstW) := strongTrans_vcomp_assoc _ p_V fstW
      have ha2 : p_V.vcomp fstW = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp
          (p_Q.vcomp fstW) := strongTrans_vcomp_assoc _ p_Q fstW
      rw [ha1, pointOfScheme_vcomp_ofPresheafHom, ha2, pointOfScheme_vcomp_ofPresheafHom]
      exact hpQ_pts (V_op.ι (ιU x))
    have hnew : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int x =
        dmFiniteTypeProperStacks.pointOfScheme X.X U r (π_int x) :=
      (pointOfScheme_eq_of_iso hr_int_iso.some x).trans
        (pointOfScheme_vcomp_ofPresheafHom π_int r x)
    exact hraw.trans hnew.symm
  -- Step 5: Identify `V₀` as the unique inverse-image component hit by `genericPoint U_int`, and
  -- lift `p_int` to `q_int : h_{U_int} ⟶ V₀.W.toStack`.
  have hpt_us : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int u_s =
      stackPointsMap s.left (W.W.pointsMap η_W) := by
    have h1 := pointOfScheme_eq_of_iso hr_int_iso.some u_s
    have h2 := pointOfScheme_vcomp_ofPresheafHom π_int r u_s
    have hπ_us : π_int u_s = j (i_W z₀) := by
      have h1' : ιU u_s = s_V z₀ := by
        change (s0 ≫ ιV0) (genericPoint W0_in_A0.toScheme) = s_V z₀
        have := congrFun (congrArg (fun g : W0_in_A0.toScheme ⟶ V => (g : W0_in_A0.toScheme → V)) hs0_fst)
          (genericPoint W0_in_A0.toScheme)
        rw [this, hgenW0_eq]
        rfl
      have h2' : V_op.ι (s_V z₀) = s_Q z₀ :=
        congrFun (congrArg (fun g : W_S ⟶ Q => (g : W_S → Q)) hsV_ι) z₀
      have h3' : π_U (s_Q z₀) = j (i_W z₀) :=
        congrFun (congrArg (fun g : W_S ⟶ U => (g : W_S → U)) hsQ_fst) z₀
      change π_U (V_op.ι (ιU u_s)) = j (i_W z₀)
      rw [h1', h2', h3']
    -- Compare `r (j (i_W z₀))` with `s (a_W z₀)` via `hsq_b` and `Gamma`.
    obtain ⟨cell_b, _⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hsq_b
    have h3 : dmFiniteTypeProperStacks.pointOfScheme X.X U r (j (i_W z₀)) =
        dmFiniteTypeProperStacks.pointOfScheme X.X S_U (b.vcomp s.left) (i_W z₀) := by
      have ha : dmFiniteTypeProperStacks.pointOfScheme X.X S_U ((HodgeAtoms.schemeStackMap j).vcomp r) (i_W z₀) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U r (j (i_W z₀)) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact pointOfScheme_vcomp_ofPresheafHom j r (i_W z₀)
      exact ha.symm.trans (pointOfScheme_eq_of_iso cell_b.symm (i_W z₀))
    -- Show `b (i_W z₀) ≅ a_S (i_W z₀)` via `Gamma`.
    have hobj_b_aS : (b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ ≅
        (a_S.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ := by
      let e1 : (r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩ ≅
          (s.left.app ⟨op S_U⟩).toFunctor.obj ((b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩) := by
        let e_app := Pseudofunctor.StrongTrans.isoApp cell_b.symm ⟨op S_U⟩
        have hcomp : (((HodgeAtoms.schemeStackMap j).vcomp r).app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ =
            (r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩ := by
          rw [HodgeAtoms.schemeStackMap_def]
          change (r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U ≫ j⟩⟩ = _
          rw [Category.id_comp]
        exact eqToIso hcomp.symm ≪≫ (Cat.Hom.toNatIso e_app).app ⟨⟨𝟙 S_U⟩⟩
      let e2 : (b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ ≅
          (q.left.app ⟨op S_U⟩).toFunctor.obj ((s.left.app ⟨op S_U⟩).toFunctor.obj
            ((b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩)) :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Gamma ⟨op S_U⟩)).app _).symm
      let psnd : StackInGroupoids.Hom (schemeStack U) (schemeStack T) :=
        p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map)
      let e3 : (q.left.app ⟨op S_U⟩).toFunctor.obj ((r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) ≅
          (a₀.app ⟨op S_U⟩).toFunctor.obj ((psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) :=
        ((p.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩).iso
      have huT_j : (psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩ = ⟨⟨v⟩⟩ := by
        have h := yoneda.map_preimage
          (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) psnd)
        have h1' := congrFun (congrArg (fun η => η.app (op S_U)) h) j
        change (j ≫ uT) = _ at h1'
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S_U)).injective h1'.symm
      let e4 : (a₀.app ⟨op S_U⟩).toFunctor.obj ((psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) ≅
          (a_S.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ :=
        (a₀.app ⟨op S_U⟩).toFunctor.mapIso (eqToIso (by
          rw [huT_j]
          change (show ULift.{u + 1} (Discrete (S_U ⟶ T)) from ⟨⟨v⟩⟩) = ⟨⟨𝟙 S_U ≫ v⟩⟩
          rw [Category.id_comp]))
      exact e2 ≪≫ (q.left.app ⟨op S_U⟩).toFunctor.mapIso e1.symm ≪≫ e3 ≪≫ e4
    have h4 : dmFiniteTypeProperStacks.pointOfScheme X.X S_U (b.vcomp s.left) (i_W z₀) =
        dmFiniteTypeProperStacks.pointOfScheme X.X S_U (a_S.vcomp s.left) (i_W z₀) := by
      simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj]
      refine Quot.sound ⟨Spec (S_U.residueField (i_W z₀)),
        ⟨S_U.residueField (i_W z₀), Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (X.X.toSchPseudofunctor.map (S_U.fromSpecResidueField (i_W z₀)).op.toLoc).toFunctor.mapIso
          ((s.left.app ⟨op S_U⟩).toFunctor.mapIso hobj_b_aS) ≪≫
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).symm.app _
    have h5 : dmFiniteTypeProperStacks.pointOfScheme X.X S_U (a_S.vcomp s.left) (i_W z₀) =
        stackPointsMap s.left (W.W.pointsMap η_W) := by
      have ha := (stackPointsMap_pointOfScheme a_S s.left (i_W z₀)).symm
      have hb : dmFiniteTypeProperStacks.pointOfScheme Y.X S_U a_S (i_W z₀) =
          W.W.pointsMap η_W := by
        have h1' := pointOfScheme_vcomp_ofPresheafHom i_W a_S z₀
        rw [← haW_comp] at h1'
        have h2' : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S (a_W.vcomp W.W.objects.ι) z₀ =
            W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀) := by
          simp only [dmFiniteTypeProperStacks_pointOfScheme]
          exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W z₀).symm
        exact h1'.symm.trans (h2'.trans (congrArg W.W.pointsMap hz₀_img))
      exact ha.trans (congrArg (stackPointsMap s.left) hb)
    exact h1.trans (h2.trans (by rw [hπ_us]; exact h3.trans (h4.trans h5)))
  -- Obtain the inverse-image component `V₀'` of `genericPoint U_int`, show `V₀' = V₀`.
  have hgenW_in_V₀ : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int (genericPoint U_int) ∈
      Set.range V₀.W.pointsMap := by
    -- Reuse `section_case_integral_chart_component_length_one` to get the component `V₀'` from `U_int`,
    -- or directly note `u_s` is a specialization of `genericPoint U_int` so `V₀'` contains `s(η_W)`.
    have hpt_q : ∀ x : V,
        dmFiniteTypeProperStacks.pointOfScheme Y.X V
          ((p_V.vcomp fstW).vcomp q.left) x =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V x)) := by
      intro x
      have hpQ_pts_q : ∀ z : Q,
          dmFiniteTypeProperStacks.pointOfScheme Y.X Q ((p_Q.vcomp fstW).vcomp q.left) z =
            W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_Q z)) := by
        intro z
        have h1' : dmFiniteTypeProperStacks.pointOfScheme X.X Q (p_Q.vcomp fstW) z =
            dmFiniteTypeProperStacks.pointOfScheme X.X U r (π_U z) := hpQ_pts z
        have h2' : dmFiniteTypeProperStacks.pointOfScheme Y.X Q ((p_Q.vcomp fstW).vcomp q.left) z =
            stackPointsMap q.left (dmFiniteTypeProperStacks.pointOfScheme X.X Q (p_Q.vcomp fstW) z) :=
          (stackPointsMap_pointOfScheme (p_Q.vcomp fstW) q.left z).symm
        have h2'' : stackPointsMap q.left (dmFiniteTypeProperStacks.pointOfScheme X.X U r (π_U z)) =
            dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp q.left) (π_U z) :=
          stackPointsMap_pointOfScheme r q.left (π_U z)
        rw [h2', h1', h2'']
        have h3' : dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp q.left) (π_U z) =
            dmFiniteTypeProperStacks.pointOfScheme Y.X T a₀ (uT (π_U z)) := by
          let psnd : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
            p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.map)
          have huT_id : (psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
              (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨uT⟩⟩) := by
            have h1'' : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)
                ((psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
                (homOfStrongTrans psnd).app (op U) (𝟙 U) :=
              (homOfStrongTrans_app psnd (op U) (𝟙 U)).symm
            have huT_map : homOfStrongTrans psnd = yoneda.map uT := (yoneda.map_preimage _).symm
            rw [huT_map] at h1''
            change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)
                ((psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) = 𝟙 U ≫ uT at h1''
            rw [Category.id_comp] at h1''
            exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)).injective h1''
          let eU : ((r.vcomp q.left).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ ≅
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map uT)).vcomp a₀).app ⟨op U⟩).toFunctor.obj
                ⟨⟨𝟙 U⟩⟩ :=
            ((p.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).iso ≪≫
              (a₀.app ⟨op U⟩).toFunctor.mapIso (eqToIso (by
                change (psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
                  (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨𝟙 U ≫ uT⟩⟩)
                rw [huT_id, Category.id_comp]))
          have hps : dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp q.left) (π_U z) =
              dmFiniteTypeProperStacks.pointOfScheme Y.X U
                ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map uT)).vcomp a₀) (π_U z) := by
            simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
              StackPoints.ofObj]
            refine Quot.sound ⟨Spec (U.residueField (π_U z)),
              ⟨U.residueField (π_U z), Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
              (Y.X.toSchPseudofunctor.map (U.fromSpecResidueField (π_U z)).op.toLoc).toFunctor.mapIso eU ≪≫
              (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).symm.app _
          exact hps.trans (pointOfScheme_vcomp_ofPresheafHom uT a₀ (π_U z))
        rw [h3']
        have hcond : uT (π_U z) = (i_W ≫ v) (q_Q z) :=
          congrFun (congrArg (fun g : Q ⟶ T => (g : Q → T)) pullback.condition) z
        rw [hcond]
        have h4' := pointOfScheme_vcomp_ofPresheafHom (i_W ≫ v) a₀ (q_Q z)
        rw [← haW_comp'] at h4'
        have h5' : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
            (a_W.vcomp (W.W.inclusionOver Y).left) (q_Q z) =
            W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_Q z)) := by
          simp only [dmFiniteTypeProperStacks_pointOfScheme]
          exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W (q_Q z)).symm
        exact h4'.symm.trans h5'
      have hassoc1 : p_V.vcomp fstW =
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp (p_Q.vcomp fstW) :=
        strongTrans_vcomp_assoc _ p_Q fstW
      have hassoc : (p_V.vcomp fstW).vcomp q.left =
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp ((p_Q.vcomp fstW).vcomp q.left) := by
        rw [hassoc1]
        exact strongTrans_vcomp_assoc _ (p_Q.vcomp fstW) q.left
      exact (congrArg (fun φ : StackInGroupoids.Hom (schemeStack V) Y.X =>
          dmFiniteTypeProperStacks.pointOfScheme Y.X V φ x) hassoc).trans
        ((pointOfScheme_vcomp_ofPresheafHom V_op.ι _ x).trans (hpQ_pts_q (V_op.ι x)))
    -- Use `exists_inverseImageComponent_of_etale_chart_generic_point` on `U_int`.
    have hqV_ζ : q_V (ιU (genericPoint U_int)) = z₀ := by
      have hsp : genericPoint U_int ⤳ u_s := genericPoint_specializes u_s
      have hq0_sp : q0 (U_op.ι (genericPoint U_int)) ⤳ q0 (U_op.ι u_s) :=
        hsp.map (U_op.ι ≫ q0).continuous
      have hq0_us : q0 (U_op.ι u_s) = genericPoint W0_in_A0.toScheme := by
        change (s0 ≫ q0) (genericPoint W0_in_A0.toScheme) = _
        rw [hs0_sec]; rfl
      rw [hq0_us] at hq0_sp
      have hq0_eq : q0 (U_op.ι (genericPoint U_int)) = genericPoint W0_in_A0.toScheme :=
        (Specializes.antisymm hq0_sp (genericPoint_specializes _)).eq
      have h1' : q_V (ιU (genericPoint U_int)) = jW0 (q0 (U_op.ι (genericPoint U_int))) :=
        congrFun (congrArg (fun φ : V0 ⟶ W_S => (φ : V0 → W_S)) pullback.condition) (U_op.ι (genericPoint U_int))
      rw [h1', hq0_eq, hgenW0_eq]; rfl
    have hgenW : IsSubstackGenericPointImage Y.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_int (r_int_raw.vcomp q.left) (genericPoint U_int)) := by
      refine ⟨W_S, a_W, z₀, hz₀_img ▸ hηW_gen, ?_⟩
      have h1' : r_int_raw.vcomp q.left =
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp ((p_V.vcomp fstW).vcomp q.left) := by
        have ha : r_int_raw = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp (p_V.vcomp fstW) :=
          strongTrans_vcomp_assoc _ p_V fstW
        rw [ha]
        exact strongTrans_vcomp_assoc _ (p_V.vcomp fstW) q.left
      have h2' : dmFiniteTypeProperStacks.pointOfScheme Y.X U_int (r_int_raw.vcomp q.left) (genericPoint U_int) =
          W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀) :=
        (congrArg (fun φ : StackInGroupoids.Hom (schemeStack U_int) Y.X =>
          dmFiniteTypeProperStacks.pointOfScheme Y.X U_int φ (genericPoint U_int)) h1').trans
          ((pointOfScheme_vcomp_ofPresheafHom ιU _ _).trans
            ((hpt_q (ιU (genericPoint U_int))).trans (by rw [hqV_ζ])))
      have h3' : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S (a_W.vcomp W.W.objects.ι) z₀ =
          W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀) := by
        simp only [dmFiniteTypeProperStacks_pointOfScheme]
        exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W z₀).symm
      exact h3'.trans h2'.symm
    obtain ⟨V₀', hV₀'_comp, hV₀'_gen⟩ :=
      exists_inverseImageComponent_of_etale_chart_generic_point hX hY q hq W U_int inferInstance
        p_int_raw hp_int_raw_et r_int_raw ⟨Iso.refl _⟩ (genericPoint U_int)
        (by change closure ({genericPoint U_int} : Set U_int) ∈ irreducibleComponents U_int
            rw [genericPoint_closure, irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
        hgenW
    -- Show `V₀' = V₀` using `hV₀_uniq` (since `V₀'` contains `r_int u_s = s(η_W)`).
    have hV₀'_eq : V₀' = V₀ := by
      apply hV₀_uniq V₀' hV₀'_comp
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
        dmFiniteTypeProperStacks.pointsTopology X.X
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀'.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V₀'.W.toStack
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U_int)) :=
        dmFiniteTypeProperStacks.pointsTopology (schemeStack U_int)
      have hsp_X : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int (genericPoint U_int) ⤳
          dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int u_s := by
        obtain ⟨f_r, ⟨hf_r_cont, hf_r_eq⟩, -⟩ := points_map_continuous_existsUnique r_int
        let idU : StackInGroupoids.Hom (schemeStack U_int) (schemeStack U_int) :=
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U_int))
        let atlasU : SmoothAtlas (schemeStack U_int).toSchPseudofunctor :=
          ⟨U_int, idU,
            schemeMap_isRepresentableWith (P := @Smooth) (𝟙 U_int) inferInstance,
            schemeMap_isRepresentableWith (P := @Surjective) (𝟙 U_int) inferInstance⟩
        have h1' : f_r (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U_int) U_int idU
              (genericPoint U_int)) ⤳
            f_r (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U_int) U_int idU u_s) :=
          ((genericPoint_specializes u_s).map (points_atlas_and_space_agreement.2 atlasU).1).map hf_r_cont
        have ha : f_r (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U_int) U_int idU
              (genericPoint U_int)) =
            dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int (genericPoint U_int) :=
          (hf_r_eq U_int idU (genericPoint U_int)).trans
            ((pointOfScheme_vcomp_ofPresheafHom (𝟙 U_int) r_int (genericPoint U_int)).trans (by simp))
        have hb : f_r (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U_int) U_int idU u_s) =
            dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int u_s :=
          (hf_r_eq U_int idU u_s).trans
            ((pointOfScheme_vcomp_ofPresheafHom (𝟙 U_int) r_int u_s).trans (by simp))
        rwa [ha, hb] at h1'
      obtain ⟨ιV', hιV'_emb, hιV'_mk⟩ := V₀'.W.exists_isClosedEmbedding_points
      have hgen_in_range : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int (genericPoint U_int) ∈
          Set.range V₀'.W.pointsMap := by
        obtain ⟨T', t', x', -, hEq⟩ := hV₀'_gen
        refine ⟨dmFiniteTypeProperStacks.pointOfScheme V₀'.W.toStack T' t' x', ?_⟩
        have h1' : V₀'.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀'.W.toStack T' t' x') =
            dmFiniteTypeProperStacks.pointOfScheme X.X T' (t'.vcomp (V₀'.W.inclusionOver X).left) x' := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver X V₀'.W]
          exact stackPointsMap_pointOfScheme t' (V₀'.W.inclusionOver X).left x'
        exact h1'.trans (hEq.trans (hr_int_pts (genericPoint U_int)))
      have hus_in_V₀' : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int u_s ∈
          Set.range V₀'.W.pointsMap := by
        have hιV'_eq : ιV' = V₀'.W.pointsMap := funext (Quot.ind hιV'_mk)
        have hcl : IsClosed (Set.range V₀'.W.pointsMap) := by
          rw [← hιV'_eq]
          exact hιV'_emb.isClosed_range
        exact hsp_X.mem_closed hcl hgen_in_range
      rw [hpt_us] at hus_in_V₀'
      let S₀ := Spec (W_S.residueField z₀)
      let w₀ : W.W.toStack.toSchPseudofunctor.obj ⟨op S₀⟩ :=
        (a_W.app ⟨op S₀⟩).toFunctor.obj ⟨⟨W_S.fromSpecResidueField z₀⟩⟩
      have hs_pt : stackPointsMap s.left (W.W.pointsMap η_W) =
          Quot.mk _ ⟨S₀, ⟨W_S.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (s.left.app ⟨op S₀⟩).toFunctor.obj w₀.obj⟩ := by
        rw [← hz₀_img]
        have h1' : W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀) =
            (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨S₀, ⟨W_S.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, w₀.obj⟩) := by
          have ha : W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z₀) =
              dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
                (a_W.vcomp (W.W.inclusionOver Y).left) z₀ := by
            rw [← ClosedSubstack.stackPointsMap_inclusionOver Y W.W]
            exact stackPointsMap_pointOfScheme a_W (W.W.inclusionOver Y).left z₀
          rw [ha]
          exact pointOfScheme_eq_quot_public (a_W.vcomp (W.W.inclusionOver Y).left) z₀
        rw [h1']
        exact stackPointsMap_mk s.left S₀ ⟨W_S.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩ w₀.obj
      obtain ⟨pV, hpV⟩ := hus_in_V₀'
      induction pV using Quot.ind with
      | mk aV =>
        have hmem := ClosedSubstack.mem_of_points_eq V₀'.W
          ⟨S₀, ⟨W_S.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (s.left.app ⟨op S₀⟩).toFunctor.obj w₀.obj⟩
          ⟨aV.S, aV.isSpecOfField, aV.x.obj⟩
          (hs_pt.symm.trans hpV.symm) aV.x.property
        exact ⟨W_S.residueField z₀, inferInstance, w₀, hmem⟩
    rw [← hV₀'_eq]
    obtain ⟨T', t', x', -, hEq⟩ := hV₀'_gen
    refine ⟨dmFiniteTypeProperStacks.pointOfScheme V₀'.W.toStack T' t' x', ?_⟩
    have h1' : V₀'.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀'.W.toStack T' t' x') =
        dmFiniteTypeProperStacks.pointOfScheme X.X T' (t'.vcomp (V₀'.W.inclusionOver X).left) x' := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver X V₀'.W]
      exact stackPointsMap_pointOfScheme t' (V₀'.W.inclusionOver X).left x'
    exact h1'.trans (hEq.trans (hr_int_pts (genericPoint U_int)))
  obtain ⟨q_int, hq_int_et, hq_int_comp⟩ :=
    etaleChart_lift_to_inverseImageComponent q W V₀ hV₀_comp.isContainedInInverseImage
      U_int p_int hp_int_et hgenW_in_V₀
  have hpt_us_q : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) =
      stackPointsMap s.left (W.W.pointsMap η_W) := by
    have h1' : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X U_int (q_int.vcomp (V₀.W.inclusionOver X).left) u_s := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver X V₀.W]
      exact stackPointsMap_pointOfScheme q_int (V₀.W.inclusionOver X).left u_s
    exact h1'.trans ((congrArg (fun φ : StackInGroupoids.Hom (schemeStack U_int) X.X =>
      dmFiniteTypeProperStacks.pointOfScheme X.X U_int φ u_s) hq_int_comp).trans hpt_us)
  -- Step 6: Show `genericPoint U_int` maps outside `Z₀` (by comparing `dim V₀ = k + 1 > k = dim V_s`).
  have hgen_not_Z₀ : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int
      (genericPoint U_int)) ∉ Set.range Z₀.pointsMap := by
    intro hmemZ₀
    -- Then `r_int (genericPoint U_int) ∈ V_s`, so `V₀ ≤ V_s` on points, giving `k + 1 ≤ k`.
    have hV₀_dim : V₀.dimension = WithBot.some (Int.toNat (k + 1) : ℕ∞) :=
      flat_pullback_dimension_over_field K hX hY q hq 1 hpure k W hW hk V₀ hV₀_comp
    have hgen_in_Vs : V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int
        (genericPoint U_int)) ∈ Set.range V_s.W.pointsMap := by
      obtain ⟨pZ, hpZ⟩ := hmemZ₀
      induction pZ using Quot.ind with
      | mk aZ =>
        have hV₀_in_W : W.W.objects.prop ⟨op aZ.S⟩ ((q.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x.obj) := by
          obtain ⟨p₀, hp₀⟩ := (⟨dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int
            (genericPoint U_int), hpZ.symm⟩ :
            ∃ p₀, V₀.W.pointsMap p₀ = Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, aZ.x.obj⟩)
          induction p₀ using Quot.ind with
          | mk a₀ =>
            have hmemV₀ := ClosedSubstack.mem_of_points_eq V₀.W
              ⟨aZ.S, aZ.isSpecOfField, aZ.x.obj⟩ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩
              hp₀.symm a₀.x.property
            exact (isContainedInInverseImage_iff q.left W.W V₀.W).mp
              hV₀_comp.isContainedInInverseImage ⟨op aZ.S⟩ aZ.x.obj hmemV₀
        have haZ_Vs : V_s.W.objects.prop ⟨op aZ.S⟩ aZ.x.obj :=
          (hVs_char aZ.S aZ.x.obj).mpr ⟨aZ.x.property, hV₀_in_W⟩
        exact ⟨Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, ⟨aZ.x.obj, haZ_Vs⟩⟩, hpZ⟩
    -- Since `q_int (genericPoint U_int)` is generic in `V₀`, `|V₀| ⊆ |V_s|`.
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
    obtain ⟨ιV₀, hιV₀_emb, hιV₀_mk⟩ := V₀.W.exists_isClosedEmbedding_points
    obtain ⟨ιVs, hιVs_emb, hιVs_mk⟩ := V_s.W.exists_isClosedEmbedding_points
    have hV₀_pts_eq : ιV₀ = V₀.W.pointsMap := funext (Quot.ind hιV₀_mk)
    have hVs_pts_eq : ιVs = V_s.W.pointsMap := funext (Quot.ind hιVs_mk)
    rw [hV₀_pts_eq] at hιV₀_emb
    rw [hVs_pts_eq] at hιVs_emb
    have hq_open : IsOpenMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int) := by
      have hfl : IsRepresentableWith (HoldsViaSome (fun {A B : Scheme.{u}} (g : A ⟶ B) =>
          Flat g ∧ LocallyOfFinitePresentation g)) q_int := by
        refine ⟨hq_int_et.1, hq_int_et.2.1, fun S' s' => ?_⟩
        obtain ⟨Rs, πs, hπs⟩ := hq_int_et.2.2 S' s'
        have : Etale (yoneda.preimage (πs.a ≫ Rs.toBase)) := hπs
        exact ⟨Rs, πs, ⟨inferInstance, inferInstance⟩⟩
      exact etaleAtlas_isOpenMap q_int hfl
    have hgen_V₀ : IsGenericPoint
        (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int (genericPoint U_int))
        Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      simp only [Set.mem_univ, iff_true]
      -- Any open neighbourhood of `y` intersects the nonempty open `Set.range (pointOfScheme q_int)`.
      rw [specializes_iff_forall_open]
      intro O hO hyO
      have hne : (O ∩ Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int)).Nonempty := by
        obtain ⟨z, -, hzO, hzR⟩ := V₀.irreducible.isPreirreducible_univ O
          (Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int)) hO
          (by simpa [Set.image_univ] using hq_open Set.univ isOpen_univ)
          ⟨y, Set.mem_univ y, hyO⟩ ⟨_, Set.mem_univ _, ⟨genericPoint U_int, rfl⟩⟩
        exact ⟨z, hzO, hzR⟩
      obtain ⟨_, hmemO, ⟨x, rfl⟩⟩ := hne
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U_int)) :=
        dmFiniteTypeProperStacks.pointsTopology (schemeStack U_int)
      have hcont : Continuous (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int) := by
        obtain ⟨f_q, ⟨hf_q_cont, hf_q_eq⟩, -⟩ := points_map_continuous_existsUnique q_int
        let idU : StackInGroupoids.Hom (schemeStack U_int) (schemeStack U_int) :=
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U_int))
        let atlasU : SmoothAtlas (schemeStack U_int).toSchPseudofunctor :=
          ⟨U_int, idU,
            schemeMap_isRepresentableWith (P := @Smooth) (𝟙 U_int) inferInstance,
            schemeMap_isRepresentableWith (P := @Surjective) (𝟙 U_int) inferInstance⟩
        have heq : f_q ∘ dmFiniteTypeProperStacks.pointOfScheme (schemeStack U_int) U_int idU =
            dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int := by
          funext z
          exact (hf_q_eq U_int idU z).trans
            ((pointOfScheme_vcomp_ofPresheafHom (𝟙 U_int) q_int z).trans (by simp))
        rw [← heq]
        exact hf_q_cont.comp (points_atlas_and_space_agreement.2 atlasU).1
      exact ((genericPoint_specializes x).map hcont).mem_open hO hmemO
    have hsub : Set.range V₀.W.pointsMap ⊆ Set.range V_s.W.pointsMap := by
      rintro _ ⟨y, rfl⟩
      exact ((hgen_V₀.specializes trivial).map hιV₀_emb.continuous).mem_closed
        hιVs_emb.isClosed_range hgen_in_Vs
    -- Compare topological Krull dimensions: `dim |V₀| ≤ dim |V_s|`.
    let emb : dmFiniteTypeProperStacks.points V₀.W.toStack →
        dmFiniteTypeProperStacks.points V_s.W.toStack := fun y => (hsub ⟨y, rfl⟩).choose
    have hemb_eq : ∀ y, V_s.W.pointsMap (emb y) = V₀.W.pointsMap y :=
      fun y => (hsub ⟨y, rfl⟩).choose_spec
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h =>
      hιV₀_emb.injective ((hemb_eq y₁).symm.trans ((congrArg V_s.W.pointsMap h).trans (hemb_eq y₂)))
    have hemb_ind : Topology.IsInducing emb := by
      rw [← hιVs_emb.isInducing.of_comp_iff]
      convert hιV₀_emb.isInducing using 1
      funext y; exact hemb_eq y
    have hdim_le : topologicalKrullDim (dmFiniteTypeProperStacks.points V₀.W.toStack) ≤
        topologicalKrullDim (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
      hemb_ind.topologicalKrullDim_le
    rw [integralClosedSubstack_points_dimension X V₀,
      integralClosedSubstack_points_dimension X V_s, hV₀_dim, hVs_dim] at hdim_le
    have hnat : Int.toNat (k + 1) ≤ Int.toNat k := by
      simpa using hdim_le
    omega
  -- Step 7-9: Apply `section_case_dvr_stalk_of_chart` to obtain `J_int` and DVR/integrally closed stalk.
  have hu_s_Q : ιU_Q_op u_s = s_Q z₀ := by
    have h1' : ιU u_s = s_V z₀ := by
      change (s0 ≫ ιV0) (genericPoint W0_in_A0.toScheme) = s_V z₀
      have := congrFun (congrArg (fun g : W0_in_A0.toScheme ⟶ V => (g : W0_in_A0.toScheme → V)) hs0_fst)
        (genericPoint W0_in_A0.toScheme)
      rw [this, hgenW0_eq]
      rfl
    have h2' : V_op.ι (s_V z₀) = s_Q z₀ :=
      congrFun (congrArg (fun g : W_S ⟶ Q => (g : W_S → Q)) hsV_ι) z₀
    change V_op.ι (ιU u_s) = s_Q z₀; rw [h1', h2']
  have hfield_WS : IsField (W_S.presheaf.stalk z₀) :=
    AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents W_S z₀
      (by rw [hz₀C₀.def]; exact hC₀)
  have hq_int_iso : Nonempty ((show (schemeStack U_int).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      q_int.vcomp (V₀.W.inclusionOver X).left) ≅
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ιU_Q_op ≫ pullback.fst uT (i_W ≫ (j ≫ uT))))).vcomp r) :=
    ⟨eqToIso hq_int_comp ≪≫ hr_int_iso.some⟩
  obtain ⟨J_int, hJ_int_prop, hmax_eq, hDVR, hIC⟩ :=
    section_case_dvr_stalk_of_chart hX s F σ hD V₀ uT j i_W z₀ hfield_WS r b hsq_b hreg
      ιU_Q_op u_s hu_s_Q q_int hq_int_iso hgen_not_Z₀
  exact ⟨U_int, inferInstance, inferInstance, q_int, hq_int_et, u_s, η_W, J_int,
    hηW_gen, hpt_us_q, hgen_not_Z₀, hJ_int_prop, hmax_eq, hDVR, hIC⟩

end HodgeAtoms.Stack
