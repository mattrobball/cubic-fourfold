module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_2iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_smooth_section_component

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedPullbackTools

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans Topology

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem pointOfScheme_vcomp_ofPresheafHom {X : StackInGroupoids.{u}}
    {S T : Scheme.{u}} (f : S ⟶ T)
    (t : StackInGroupoids.Hom (schemeStack T) X) (x : S) :
    dmFiniteTypeProperStacks.pointOfScheme X S
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp t) x =
      dmFiniteTypeProperStacks.pointOfScheme X T t (f x) := by
  simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofObj]
  let L : Scheme.{u} := Spec (S.residueField x)
  have hL : IsSpecOfField L := ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let gL : L ⟶ S := S.fromSpecResidueField x
  let jL : L ⟶ Spec (T.residueField (f x)) := Spec.map (f.residueFieldMap x)
  have hj : jL ≫ T.fromSpecResidueField (f x) = gL ≫ f :=
    f.SpecMap_residueFieldMap_fromSpecResidueField x
  refine Quot.sound ⟨L, hL, 𝟙 L, jL, ⟨?_⟩⟩
  let tObj := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  have hnat_f : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj tObj ≅
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp t).app ⟨op S⟩).toFunctor.obj
        ⟨⟨𝟙 S⟩⟩ := by
    refine (Cat.Hom.toNatIso (t.naturality f.op.toLoc)).symm.app ⟨⟨𝟙 T⟩⟩ ≪≫ ?_
    refine (t.app ⟨op S⟩).toFunctor.mapIso (eqToIso ?_)
    exact congrArg (fun m : S ⟶ T => (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨m⟩⟩))
      ((Category.comp_id f).trans (Category.id_comp f).symm)
  have h_op : f.op ≫ gL.op = (T.fromSpecResidueField (f x)).op ≫ jL.op := by
    rw [← op_comp, ← op_comp, hj]
  have hj_op : f.op.toLoc ≫ gL.op.toLoc =
      (T.fromSpecResidueField (f x)).op.toLoc ≫ jL.op.toLoc :=
    congrArg Quiver.Hom.toLoc h_op
  exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫
    (X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.mapIso hnat_f.symm ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp f.op.toLoc gL.op.toLoc)).symm.app tObj ≪≫
    eqToIso (by rw [hj_op]) ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
      (T.fromSpecResidueField (f x)).op.toLoc jL.op.toLoc)).app tObj

theorem stackPointsMap_pointOfScheme {X Y : StackInGroupoids.{u}}
    {S : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack S) X)
    (φ : StackInGroupoids.Hom X Y) (x : S) :
    stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme X S t x) =
      dmFiniteTypeProperStacks.pointOfScheme Y S (t.vcomp φ) x := by
  simp only [dmFiniteTypeProperStacks_pointOfScheme]
  set z : X.toSchPseudofunctor.obj ⟨op S⟩ :=
    (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  have e1 : stackPointsMap φ (StackPoints.ofScheme t x) =
      (Quot.mk _ ⟨Spec (S.residueField x),
        ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (φ.app ⟨op (Spec (S.residueField x))⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map (S.fromSpecResidueField x).op.toLoc).toFunctor.obj z)⟩ :
        StackPoints Y) :=
    stackPointsMap_mk φ _ _ _
  refine e1.trans ?_
  refine Quot.sound ⟨Spec (S.residueField x),
    ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
      ⟨op (Spec (S.residueField x))⟩)).app _ ≪≫
    (Cat.Hom.toNatIso (φ.naturality (S.fromSpecResidueField x).op.toLoc)).app z ≪≫
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
      ⟨op (Spec (S.residueField x))⟩)).symm.app _

theorem pointOfScheme_eq_of_iso {X : StackInGroupoids.{u}}
    {S : Scheme.{u}} {t₁ t₂ : StackInGroupoids.Hom (schemeStack S) X}
    (e : (show (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor from t₁) ≅ t₂)
    (x : S) :
    dmFiniteTypeProperStacks.pointOfScheme X S t₁ x =
      dmFiniteTypeProperStacks.pointOfScheme X S t₂ x := by
  simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofObj]
  refine Quot.sound ⟨Spec (S.residueField x),
    ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId
      ⟨op (Spec (S.residueField x))⟩)).app _ ≪≫
    (X.toSchPseudofunctor.map (S.fromSpecResidueField x).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op S⟩)).app ⟨⟨𝟙 S⟩⟩) ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId
      ⟨op (Spec (S.residueField x))⟩)).symm.app _

/-- Given a flat pure-relative-dimension-one morphism `q : X ⟶ Y` of separated finite-type
Deligne–Mumford stacks over a field `K` with a codimension-one regular closed-immersion section
`s : Y ⟶ X` (`s ≫ q ≅ id`) and an integral closed substack `W` of `Y`, there exists a reduced
locally Noetherian étale surjective scheme atlas `a_W : h_{W_S} ⟶ W` (locally of finite type over
`Spec K`) and a smooth morphism `q_V : V ⟶ W_S` with a section `s_V : W_S ⟶ V` and a representable
étale morphism `p_V : h_V ⟶ X ×_Y W` compatible on stack points with `q`, `s`, and `a_W`. -/
theorem section_case_smooth_chart_over_substack
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : (show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from s.left.vcomp q.left) ≅
      Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (W : IntegralClosedSubstack Y) :
    ∃ (W_S V : Scheme.{u})
      (pW_S : W_S ⟶ Spec (CommRingCat.of K))
      (a_W : StackInGroupoids.Hom (schemeStack W_S) W.W.toStack)
      (q_V : V ⟶ W_S) (s_V : W_S ⟶ V)
      (p_V : StackInGroupoids.Hom (schemeStack V)
        (twoFibreProductStack q.left (W.W.inclusionOver Y).left)),
      LocallyOfFiniteType pW_S ∧
      IsLocallyNoetherian W_S ∧
      IsReduced W_S ∧
      IsRepresentableWith (HoldsViaSome @Etale) a_W ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a_W ∧
      IsLocallyNoetherian V ∧
      Smooth q_V ∧
      s_V ≫ q_V = 𝟙 W_S ∧
      IsRepresentableWith (HoldsViaSome @Etale) p_V ∧
      (∀ x : V,
        dmFiniteTypeProperStacks.pointOfScheme Y.X V
          ((p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            q.left (W.W.inclusionOver Y).left)).vcomp q.left) x =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V x))) ∧
      (∀ w : W_S,
        dmFiniteTypeProperStacks.pointOfScheme X.X V
          (p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            q.left (W.W.inclusionOver Y).left)) (s_V w) =
        stackPointsMap s.left
          (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w))) := by
  classical
  -- Step 1: étale surjective atlas `a₀ : h_T ⟶ Y.X` and étale surjective chart `p : h_U ⟶ X ×_Y h_T`.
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
  -- Step 2: apply `section_case_stack_chart_smooth_locus_iso`.
  obtain ⟨hNoethT, hFlat, hPure, hLft, hLFP, S_U, j, hj_ci, hv_et, hv_surj, hsmooth,
      ⟨b, hsq_b⟩, -⟩ :=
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
  -- Step 3: pull back `W.W` along the étale surjective atlas `a_S = v ≫ a₀ : h_{S_U} ⟶ Y.X`.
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
  have hiW_ci : AlgebraicGeometry.IsClosedImmersion i_W := hRW.2 (𝟙 (yoneda.obj S_U)) fst_W i_W hsq_W
  have : AlgebraicGeometry.IsClosedImmersion i_W := hiW_ci
  have : IsIso fst_W := hsq_W.isIso_fst_of_isIso inferInstance
  let e_W : R_W.space ≅ yoneda.obj W_S := (asIso fst_W).symm
  have he_W : e_W.inv ≫ R_W.toBase = yoneda.map i_W := by
    change fst_W ≫ R_W.toBase = yoneda.map i_W
    simpa using hsq_W.w
  obtain ⟨a_W, haW_comp, haW_rep⟩ :=
    fullSubstack_pullback_atlas_with_comp (Z := Y) W.W.objects W.W.isStack a_S i_W R_W e_W he_W
  have haW_et : IsRepresentableWith (HoldsViaSome @Etale) a_W := haW_rep _ haS_et
  have haW_surj : IsRepresentableWith (HoldsViaSome @Surjective) a_W := haW_rep _ haS_surj
  have hWS_red : IsReduced W_S := W.etaleAtlases_reduced W_S a_W haW_et haW_surj
  have hY_lft_T' : LocallyOfFiniteType (Y.atlasStr a) := hY_lft_T
  let pW_S : W_S ⟶ Spec (CommRingCat.of K) := i_W ≫ v ≫ Y.atlasStr a
  have hpWS_lft : LocallyOfFiniteType pW_S := by
    dsimp [pW_S]
    infer_instance
  have hWS_noeth : IsLocallyNoetherian W_S :=
    LocallyOfFiniteType.isLocallyNoetherian pW_S
  -- Step 4: apply `pullback_atlas_base_change` to get `p_Q : h_{U ×_T W_S} ⟶ X ×_Y W`.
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
  let Q : Scheme.{u} := Limits.pullback uT (i_W ≫ v)
  let p_Q : StackInGroupoids.Hom (schemeStack Q)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) := p_Q_raw
  have hpQ_et : IsRepresentableWith (HoldsViaSome @Etale) p_Q := hpQ_et_raw
  have hpQ_pts : ∀ c : Q,
      dmFiniteTypeProperStacks.pointOfScheme X.X Q
        (p_Q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)) c =
      dmFiniteTypeProperStacks.pointOfScheme X.X U r ((Limits.pullback.fst uT (i_W ≫ v)).base c) :=
    hpQ_pts_raw
  let q_Q : Q ⟶ W_S := Limits.pullback.snd uT (i_W ≫ v)
  let π_U : Q ⟶ U := Limits.pullback.fst uT (i_W ≫ v)
  have hqQ_lfp : LocallyOfFinitePresentation q_Q := inferInstance
  let s_Q : W_S ⟶ Q := Limits.pullback.lift (i_W ≫ j) (𝟙 W_S) (by simp [v])
  have hsQ_sec : s_Q ≫ q_Q = 𝟙 W_S := Limits.pullback.lift_snd _ _ _
  have hsQ_fst : s_Q ≫ π_U = i_W ≫ j := Limits.pullback.lift_fst _ _ _
  have hsQ_smooth : ∀ w : W_S, s_Q w ∈ q_Q.smoothLocus := by
    intro w
    apply AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd uT (i_W ≫ v)
    change π_U (s_Q w) ∈ uT.smoothLocus
    have hpt : π_U (s_Q w) = j (i_W w) :=
      congrFun (congrArg (fun φ : W_S ⟶ U => (φ : W_S → U)) hsQ_fst) w
    rw [hpt]
    exact hsmooth (i_W w)
  -- Step 5: restrict to `V := q_Q.smoothLocus.toScheme`.
  let V_op : Q.Opens := q_Q.smoothLocus
  let V : Scheme.{u} := V_op.toScheme
  let q_V : V ⟶ W_S := V_op.ι ≫ q_Q
  have hqV_sm : Smooth q_V := AlgebraicGeometry.Scheme.Hom.smooth_smoothLocus_ι_comp q_Q
  have hV_noeth : IsLocallyNoetherian V :=
    LocallyOfFiniteType.isLocallyNoetherian (q_V ≫ pW_S)
  have hsQ_range : Set.range s_Q ⊆ Set.range V_op.ι := by
    rintro x ⟨w, rfl⟩
    exact ⟨⟨s_Q w, hsQ_smooth w⟩, rfl⟩
  let s_V : W_S ⟶ V := IsOpenImmersion.lift V_op.ι s_Q hsQ_range
  have hsV_ι : s_V ≫ V_op.ι = s_Q := IsOpenImmersion.lift_fac V_op.ι s_Q hsQ_range
  have hsV_sec : s_V ≫ q_V = 𝟙 W_S := by
    dsimp [q_V]
    rw [← Category.assoc, hsV_ι, hsQ_sec]
  let p_V : StackInGroupoids.Hom (schemeStack V)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp p_Q
  have hpV_et : IsRepresentableWith (HoldsViaSome @Etale) p_V :=
    isRepresentableWith_etale_ofPresheafHom_vcomp V_op.ι p_Q hpQ_et
  -- Step 6: point compatibilities.
  let qL : StackInGroupoids.Hom X.X Y.X := q.left
  let sL : StackInGroupoids.Hom Y.X X.X := s.left
  let fstW : StackInGroupoids.Hom (twoFibreProductStack q.left (W.W.inclusionOver Y).left) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left (W.W.inclusionOver Y).left
  let r_V : StackInGroupoids.Hom (schemeStack V) X.X := p_V.vcomp fstW
  let r_Q : StackInGroupoids.Hom (schemeStack Q) X.X := p_Q.vcomp fstW
  have hrV_eq : r_V = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)).vcomp r_Q :=
    strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V_op.ι)) p_Q fstW
  have hcomm_U : ∀ u : U,
      dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp qL) u =
        dmFiniteTypeProperStacks.pointOfScheme Y.X T a₀ (uT u) := by
    intro u
    let psnd : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀)
    have huT_id : (psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
        (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨uT⟩⟩) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)
          ((psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
          (homOfStrongTrans psnd).app (op U) (𝟙 U) :=
        (homOfStrongTrans_app psnd (op U) (𝟙 U)).symm
      have huT_map : homOfStrongTrans psnd = yoneda.map uT := (yoneda.map_preimage _).symm
      rw [huT_map] at h1
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)
          ((psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) = 𝟙 U ≫ uT at h1
      rw [Category.id_comp] at h1
      exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op U)).injective h1
    let eU : ((r.vcomp qL).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map uT)).vcomp a₀).app ⟨op U⟩).toFunctor.obj
          ⟨⟨𝟙 U⟩⟩ :=
      ((p.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).iso ≪≫
        (a₀.app ⟨op U⟩).toFunctor.mapIso (eqToIso (by
          change (psnd.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ =
            (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨𝟙 U ≫ uT⟩⟩)
          rw [huT_id, Category.id_comp]))
    have h1 : dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp qL) u =
        dmFiniteTypeProperStacks.pointOfScheme Y.X U
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map uT)).vcomp a₀) u := by
      simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj]
      refine Quot.sound ⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          ⟨op (Spec (U.residueField u))⟩)).app _ ≪≫
        (Y.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.mapIso eU ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          ⟨op (Spec (U.residueField u))⟩)).symm.app _
    exact h1.trans (pointOfScheme_vcomp_ofPresheafHom uT a₀ u)
  have hpt_q : ∀ x : V,
      dmFiniteTypeProperStacks.pointOfScheme Y.X V
        ((p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)).vcomp q.left) x =
      W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V x)) := by
    intro x
    change dmFiniteTypeProperStacks.pointOfScheme Y.X V (r_V.vcomp qL) x = _
    have hV_fst : dmFiniteTypeProperStacks.pointOfScheme X.X V r_V x =
        dmFiniteTypeProperStacks.pointOfScheme X.X U r (π_U (V_op.ι x)) := by
      rw [hrV_eq]
      exact (pointOfScheme_vcomp_ofPresheafHom V_op.ι r_Q x).trans (hpQ_pts (V_op.ι x))
    have hs1 : dmFiniteTypeProperStacks.pointOfScheme Y.X V (r_V.vcomp qL) x =
        stackPointsMap qL (dmFiniteTypeProperStacks.pointOfScheme X.X V r_V x) :=
      (stackPointsMap_pointOfScheme r_V qL x).symm
    have hs2 : stackPointsMap qL (dmFiniteTypeProperStacks.pointOfScheme X.X V r_V x) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X U (r.vcomp qL) (π_U (V_op.ι x)) :=
      (congrArg (stackPointsMap qL) hV_fst).trans (stackPointsMap_pointOfScheme r qL _)
    have hs3 : dmFiniteTypeProperStacks.pointOfScheme Y.X T a₀ (uT (π_U (V_op.ι x))) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X T a₀ ((i_W ≫ v) (q_V x)) := by
      have hcond : π_U ≫ uT = q_Q ≫ (i_W ≫ v) := Limits.pullback.condition
      have hpt : uT (π_U (V_op.ι x)) = (i_W ≫ v) (q_Q (V_op.ι x)) :=
        congrFun (congrArg (fun φ : Q ⟶ T => (φ : Q → T)) hcond) (V_op.ι x)
      rw [hpt]; rfl
    have hs4 : dmFiniteTypeProperStacks.pointOfScheme Y.X T a₀ ((i_W ≫ v) (q_V x)) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
          (a_W.vcomp (W.W.inclusionOver Y).left) (q_V x) :=
      (pointOfScheme_vcomp_ofPresheafHom (i_W ≫ v) a₀ (q_V x)).symm.trans
        (congrArg (fun φ : StackInGroupoids.Hom (schemeStack W_S) Y.X =>
          dmFiniteTypeProperStacks.pointOfScheme Y.X W_S φ (q_V x)) haW_comp'.symm)
    have hs5 : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
          (a_W.vcomp (W.W.inclusionOver Y).left) (q_V x) =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V x)) := by
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W (q_V x)).symm
    exact hs1.trans (hs2.trans ((hcomm_U _).trans (hs3.trans (hs4.trans hs5))))
  -- Compatibility along `s_V`: pointwise iso in `X.X(S_U)` via `cell_b` and `Gamma`.
  obtain ⟨cell_b, -⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hsq_b
  have hobj_b_aS : (b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ ≅
      (a_S.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ := by
    let x0 : Y.X.toSchPseudofunctor.obj ⟨op S_U⟩ := (b.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩
    let e1 : (s.left.app ⟨op S_U⟩).toFunctor.obj x0 ≅
        (r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩ :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell_b ⟨op S_U⟩)).app ⟨⟨𝟙 S_U⟩⟩
    let e2 : x0 ≅ (q.left.app ⟨op S_U⟩).toFunctor.obj ((s.left.app ⟨op S_U⟩).toFunctor.obj x0) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Gamma ⟨op S_U⟩)).app x0).symm
    let e3 : (q.left.app ⟨op S_U⟩).toFunctor.obj ((r.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) ≅
        (a₀.app ⟨op S_U⟩).toFunctor.obj
          (((p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀)).app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) :=
      ((p.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩).iso
    let psnd : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a₀)
    have huT_j : (psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩ =
        (show ULift.{u + 1} (Discrete (S_U ⟶ T)) from ⟨⟨v⟩⟩) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S_U)
          ((psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) =
          (homOfStrongTrans psnd).app (op S_U) j :=
        (homOfStrongTrans_app psnd (op S_U) j).symm
      have huT_map : homOfStrongTrans psnd = yoneda.map uT := (yoneda.map_preimage _).symm
      rw [huT_map] at h1
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S_U)
          ((psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) = j ≫ uT at h1
      exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S_U)).injective h1
    let e4 : (a₀.app ⟨op S_U⟩).toFunctor.obj ((psnd.app ⟨op S_U⟩).toFunctor.obj ⟨⟨j⟩⟩) ≅
        (a_S.app ⟨op S_U⟩).toFunctor.obj ⟨⟨𝟙 S_U⟩⟩ :=
      (a₀.app ⟨op S_U⟩).toFunctor.mapIso (eqToIso (by
        rw [huT_j]
        change (show ULift.{u + 1} (Discrete (S_U ⟶ T)) from ⟨⟨v⟩⟩) =
          ⟨⟨𝟙 S_U ≫ v⟩⟩
        rw [Category.id_comp]))
    exact e2 ≪≫ (q.left.app ⟨op S_U⟩).toFunctor.mapIso e1 ≪≫ e3 ≪≫ e4
  have hpt_b_aS : ∀ z : S_U,
      dmFiniteTypeProperStacks.pointOfScheme X.X S_U (b.vcomp s.left) z =
        dmFiniteTypeProperStacks.pointOfScheme X.X S_U (a_S.vcomp s.left) z := by
    intro z
    simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
      StackPoints.ofObj]
    refine Quot.sound ⟨Spec (S_U.residueField z),
      ⟨S_U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        ⟨op (Spec (S_U.residueField z))⟩)).app _ ≪≫
      (X.X.toSchPseudofunctor.map (S_U.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
        ((s.left.app ⟨op S_U⟩).toFunctor.mapIso hobj_b_aS) ≪≫
      (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        ⟨op (Spec (S_U.residueField z))⟩)).symm.app _
  have hpt_s : ∀ w : W_S,
      dmFiniteTypeProperStacks.pointOfScheme X.X V
        (p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)) (s_V w) =
      stackPointsMap s.left
        (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w)) := by
    intro w
    change dmFiniteTypeProperStacks.pointOfScheme X.X V r_V (s_V w) =
      stackPointsMap sL (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w))
    have hV_fst : dmFiniteTypeProperStacks.pointOfScheme X.X V r_V (s_V w) =
        dmFiniteTypeProperStacks.pointOfScheme X.X U r (j (i_W w)) := by
      rw [hrV_eq]
      have h1 := pointOfScheme_vcomp_ofPresheafHom V_op.ι r_Q (s_V w)
      have h2 := hpQ_pts (V_op.ι (s_V w))
      have h3 : V_op.ι (s_V w) = s_Q w :=
        congrFun (congrArg (fun φ : W_S ⟶ Q => (φ : W_S → Q)) hsV_ι) w
      have h4 : π_U (s_Q w) = j (i_W w) :=
        congrFun (congrArg (fun φ : W_S ⟶ U => (φ : W_S → U)) hsQ_fst) w
      exact h1.trans (h2.trans (by rw [h3, h4]))
    have hs1 : dmFiniteTypeProperStacks.pointOfScheme X.X U r (j (i_W w)) =
        dmFiniteTypeProperStacks.pointOfScheme X.X S_U ((schemeStackMap j).vcomp r) (i_W w) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact (pointOfScheme_vcomp_ofPresheafHom j r (i_W w)).symm
    have hs2 : dmFiniteTypeProperStacks.pointOfScheme X.X S_U ((schemeStackMap j).vcomp r) (i_W w) =
        dmFiniteTypeProperStacks.pointOfScheme X.X S_U (b.vcomp sL) (i_W w) :=
      pointOfScheme_eq_of_iso cell_b.symm (i_W w)
    have hs3 : dmFiniteTypeProperStacks.pointOfScheme X.X S_U (a_S.vcomp sL) (i_W w) =
        stackPointsMap sL (dmFiniteTypeProperStacks.pointOfScheme Y.X S_U a_S (i_W w)) :=
      (stackPointsMap_pointOfScheme a_S sL (i_W w)).symm
    have hs4 : dmFiniteTypeProperStacks.pointOfScheme Y.X S_U a_S (i_W w) =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w) := by
      have ha : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp a_S) w =
          dmFiniteTypeProperStacks.pointOfScheme Y.X S_U a_S (i_W w) :=
        pointOfScheme_vcomp_ofPresheafHom i_W a_S w
      have hb : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_W)).vcomp a_S) w =
          dmFiniteTypeProperStacks.pointOfScheme Y.X W_S (a_W.vcomp W.W.objects.ι) w := by
        rw [← haW_comp]
      have hc : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S (a_W.vcomp W.W.objects.ι) w =
          W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w) := by
        simp only [dmFiniteTypeProperStacks_pointOfScheme]
        exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W w).symm
      exact ha.symm.trans (hb.trans hc)
    exact hV_fst.trans (hs1.trans (hs2.trans ((hpt_b_aS (i_W w)).trans
      (hs3.trans (congrArg (stackPointsMap sL) hs4)))))
  exact ⟨W_S, V, pW_S, a_W, q_V, s_V, p_V, hpWS_lft, hWS_noeth, hWS_red, haW_et, haW_surj,
    hV_noeth, hqV_sm, hsV_sec, hpV_et, hpt_q, hpt_s⟩

/-- From the smooth scheme chart `q_V : V ⟶ W_S` with section `s_V` over an étale surjective
atlas `a_W : h_{W_S} ⟶ W`, there is an integral locally Noetherian open `U_int ⊆ V` around
`s_V z0` (where `z0` is a generic point of an irreducible component of `W_S` mapping to the
generic point of `W`), giving an inverse-image component `V_0` of `W` along `q` of generic
flat-pullback length `1` whose generic point is the image of `genericPoint U_int`. -/
theorem section_case_integral_chart_component_length_one
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (s : StackOver.Hom Y X)
    (W : IntegralClosedSubstack Y)
    (W_S V : Scheme.{u})
    (pW_S : W_S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType pW_S] [IsLocallyNoetherian W_S] [IsReduced W_S]
    (a_W : StackInGroupoids.Hom (schemeStack W_S) W.W.toStack)
    (haW_et : IsRepresentableWith (HoldsViaSome @Etale) a_W)
    (haW_surj : IsRepresentableWith (HoldsViaSome @Surjective) a_W)
    [IsLocallyNoetherian V]
    (q_V : V ⟶ W_S) [Smooth q_V]
    (s_V : W_S ⟶ V) (hsV_sec : s_V ≫ q_V = 𝟙 W_S)
    (p_V : StackInGroupoids.Hom (schemeStack V)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left))
    (hpV_et : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hpt_q : ∀ x : V,
      dmFiniteTypeProperStacks.pointOfScheme Y.X V
        ((p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)).vcomp q.left) x =
      W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V x)))
    (hpt_s : ∀ w : W_S,
      dmFiniteTypeProperStacks.pointOfScheme X.X V
        (p_V.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)) (s_V w) =
      stackPointsMap s.left
        (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w))) :
    ∃ (V_0 : IntegralClosedSubstack X) (U_int : Scheme.{u})
      (_ : IsIntegral U_int) (_ : IsLocallyNoetherian U_int)
      (p_int : StackInGroupoids.Hom (schemeStack U_int)
        (twoFibreProductStack q.left (W.W.inclusionOver Y).left))
      (u_s : U_int) (η_W : dmFiniteTypeProperStacks.points W.W.toStack),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) η_W Set.univ ∧
      IsRepresentableWith (HoldsViaSome @Etale) p_int ∧
      IsInverseImageComponent q W V_0 ∧
      HasFlatPullbackLength q W V_0 1 ∧
      IsSubstackGenericPointImage X.X V_0.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_int
          (p_int.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            q.left (W.W.inclusionOver Y).left))
          (genericPoint U_int)) ∧
      dmFiniteTypeProperStacks.pointOfScheme X.X U_int
        (p_int.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left)) u_s =
        stackPointsMap s.left (W.W.pointsMap η_W) := by
  classical
  -- Step 1: pick a generic point `z0` of an irreducible component `C0` of `W_S` mapping to `η_W`.
  obtain ⟨z0, C0, hC0, hz0C0, hηW_gen⟩ :=
    integralClosedSubstack_atlas_genericPoint W W_S a_W haW_et haW_surj
  -- Step 2: shrink to an integral open `W0 ⊆ W_S` around `z0`.
  obtain ⟨_, ⟨A0_op, hA0_aff, rfl⟩, hz0_A0, -⟩ :=
    W_S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z0) isOpen_univ
  let A0 : W_S.affineOpens := ⟨A0_op, hA0_aff⟩
  have hfinA0 : (irreducibleComponents A0.1.toScheme).Finite :=
    Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType K pW_S
      A0.1 A0.2.isCompact
  let zA : A0.1.toScheme := ⟨z0, hz0_A0⟩
  let badComps : Set (Set A0.1.toScheme) :=
    { D ∈ irreducibleComponents A0.1.toScheme | zA ∉ D }
  have hbad_fin : badComps.Finite := hfinA0.subset (fun _ h => h.1)
  have hbad_closed : IsClosed (⋃ D ∈ badComps, D) :=
    hbad_fin.isClosed_biUnion (fun D hD => isClosed_of_mem_irreducibleComponents D hD.1)
  let W0_in_A0 : A0.1.toScheme.Opens := ⟨(⋃ D ∈ badComps, D)ᶜ, hbad_closed.isOpen_compl⟩
  have hzA_W0 : zA ∈ W0_in_A0 := by
    change zA ∉ ⋃ D ∈ badComps, D
    simp only [Set.mem_iUnion, not_exists, badComps, Set.mem_ofPred_eq]
    intro D ⟨_, hnot⟩
    exact hnot
  have hW0_irr : IrreducibleSpace W0_in_A0.toScheme := by
    have : Nonempty W0_in_A0.toScheme := ⟨⟨zA, hzA_W0⟩⟩
    have hgen_W0 : IsGenericPoint (⟨zA, hzA_W0⟩ : W0_in_A0.toScheme) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      simp only [Set.mem_univ, iff_true]
      let D : Set A0.1.toScheme := irreducibleComponent y.1
      have hD : D ∈ irreducibleComponents A0.1.toScheme :=
        irreducibleComponent_mem_irreducibleComponents y.1
      have hyD : y.1 ∈ D := mem_irreducibleComponent
      have hzA_D : zA ∈ D := by
        by_contra hnot
        exact y.2 (Set.mem_biUnion (⟨hD, hnot⟩ : D ∈ badComps) hyD)
      -- Since `z0` is maximal in `W_S`, `zA` is maximal in `A0.1.toScheme`, so `D = closure {zA}`.
      have hz0_max : IsMax z0 :=
        (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax W_S z0).mp
          (by change closure ({z0} : Set W_S) ∈ irreducibleComponents W_S; rw [hz0C0.def]; exact hC0)
      obtain ⟨d, hd⟩ := QuasiSober.sober hD.1 (isClosed_of_mem_irreducibleComponents D hD)
      have hdzA : d ⤳ zA := hd.specializes hzA_D
      have hdz0 : A0.1.ι d ⤳ z0 := hdzA.map A0.1.ι.continuous
      have hdeq : A0.1.ι d = z0 := (Specializes.antisymm hdz0 (hz0_max hdz0)).eq
      have hdz : d = zA := A0.1.ι.isOpenEmbedding.injective hdeq
      have hy_cl : y.1 ∈ closure ({zA} : Set A0.1.toScheme) := by
        rw [← hdz, hd.def]
        exact hyD
      have hspA : zA ⤳ y.1 := specializes_iff_mem_closure.mpr hy_cl
      exact (Topology.IsInducing.subtypeVal.specializes_iff (x := ⟨zA, hzA_W0⟩) (y := y)).mp hspA
    have hpre : PreirreducibleSpace W0_in_A0.toScheme :=
      ⟨hgen_W0.def ▸ isIrreducible_singleton.closure.2⟩
    exact { toPreirreducibleSpace := hpre, toNonempty := ⟨⟨zA, hzA_W0⟩⟩ }
  let jW0 : W0_in_A0.toScheme ⟶ W_S := W0_in_A0.ι ≫ A0.1.ι
  have : IsOpenImmersion jW0 := inferInstance
  have hW0_red : IsReduced W0_in_A0.toScheme := Stacks.AlgebraicGeometry.isReduced_of_etale jW0
  have hW0_int : IsIntegral W0_in_A0.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral W0_in_A0.toScheme := hW0_int
  have hgenW0_eq : genericPoint W0_in_A0.toScheme = ⟨zA, hzA_W0⟩ := by
    have hsp : genericPoint W0_in_A0.toScheme ⤳ (⟨zA, hzA_W0⟩ : W0_in_A0.toScheme) :=
      genericPoint_specializes _
    have hsp2 : (⟨zA, hzA_W0⟩ : W0_in_A0.toScheme) ⤳ genericPoint W0_in_A0.toScheme := by
      have hz0_max : IsMax z0 :=
        (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax W_S z0).mp
          (by change closure ({z0} : Set W_S) ∈ irreducibleComponents W_S; rw [hz0C0.def]; exact hC0)
      have h1 : jW0 (genericPoint W0_in_A0.toScheme) ⤳ jW0 ⟨zA, hzA_W0⟩ := hsp.map jW0.continuous
      have h2 : jW0 (genericPoint W0_in_A0.toScheme) = z0 :=
        (Specializes.antisymm h1 (hz0_max h1)).eq
      have h3 : genericPoint W0_in_A0.toScheme = ⟨zA, hzA_W0⟩ :=
        jW0.isOpenEmbedding.injective h2
      rw [h3]
    exact (Specializes.antisymm hsp hsp2).eq
  -- Step 3: pull back `q_V : V ⟶ W_S` along `jW0 : W0 ⟶ W_S` and apply `scheme_smooth_section_component`.
  let V0 : Scheme.{u} := Limits.pullback q_V jW0
  let q0 : V0 ⟶ W0_in_A0.toScheme := Limits.pullback.snd q_V jW0
  let ιV0 : V0 ⟶ V := Limits.pullback.fst q_V jW0
  have : IsOpenImmersion ιV0 := inferInstance
  have : Smooth q0 := inferInstance
  let s0 : W0_in_A0.toScheme ⟶ V0 :=
    Limits.pullback.lift (jW0 ≫ s_V) (𝟙 W0_in_A0.toScheme) (by rw [Category.assoc, hsV_sec, Category.comp_id, Category.id_comp])
  have hs0_sec : s0 ≫ q0 = 𝟙 W0_in_A0.toScheme := Limits.pullback.lift_snd _ _ _
  have hs0_fst : s0 ≫ ιV0 = jW0 ≫ s_V := Limits.pullback.lift_fst _ _ _
  have : LocallyOfFiniteType (jW0 ≫ pW_S) := inferInstance
  obtain ⟨_, _, _, _, hIntNbhd⟩ :=
    scheme_smooth_section_component (jW0 ≫ pW_S) q0 s0 hs0_sec
  obtain ⟨U_op, hs0_mem, hU_int⟩ := hIntNbhd (genericPoint W0_in_A0.toScheme)
  let U_int : Scheme.{u} := U_op.toScheme
  have : IsIntegral U_int := hU_int
  let ιU : U_int ⟶ V := U_op.ι ≫ ιV0
  have : IsOpenImmersion ιU := inferInstance
  have hU_noeth : IsLocallyNoetherian U_int :=
    LocallyOfFiniteType.isLocallyNoetherian ιU
  let p_int : StackInGroupoids.Hom (schemeStack U_int)
      (twoFibreProductStack q.left (W.W.inclusionOver Y).left) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp p_V
  have hp_int_et : IsRepresentableWith (HoldsViaSome @Etale) p_int :=
    isRepresentableWith_etale_ofPresheafHom_vcomp ιU p_V hpV_et
  let fstW : StackInGroupoids.Hom (twoFibreProductStack q.left (W.W.inclusionOver Y).left) X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left (W.W.inclusionOver Y).left
  let r_V : StackInGroupoids.Hom (schemeStack V) X.X := p_V.vcomp fstW
  let r_int : StackInGroupoids.Hom (schemeStack U_int) X.X := p_int.vcomp fstW
  have hr_int_eq : r_int = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp r_V :=
    strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)) p_V fstW
  let u_s : U_int := ⟨s0 (genericPoint W0_in_A0.toScheme), hs0_mem⟩
  let ζ : U_int := genericPoint U_int
  have hζ_mem : ζ ∈ genericPoints U_int := by
    change closure ({ζ} : Set U_int) ∈ irreducibleComponents U_int
    rw [genericPoint_closure, irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  -- Step 4: show `q_V (ιU ζ) = z0`, hence `r_int ≫ q` sends `ζ` to the generic point of `W`.
  have hqV_ζ : q_V (ιU ζ) = z0 := by
    have hsp : ζ ⤳ u_s := genericPoint_specializes u_s
    have hq0_sp : q0 (U_op.ι ζ) ⤳ q0 (U_op.ι u_s) := hsp.map (U_op.ι ≫ q0).continuous
    have hq0_us : q0 (U_op.ι u_s) = genericPoint W0_in_A0.toScheme := by
      change (s0 ≫ q0) (genericPoint W0_in_A0.toScheme) = _
      rw [hs0_sec]; rfl
    rw [hq0_us] at hq0_sp
    have hq0_eq : q0 (U_op.ι ζ) = genericPoint W0_in_A0.toScheme :=
      (Specializes.antisymm hq0_sp (genericPoint_specializes _)).eq
    have hcond : ιV0 ≫ q_V = q0 ≫ jW0 := Limits.pullback.condition
    have h1 : q_V (ιU ζ) = jW0 (q0 (U_op.ι ζ)) :=
      congrFun (congrArg (fun φ : V0 ⟶ W_S => (φ : V0 → W_S)) hcond) (U_op.ι ζ)
    rw [h1, hq0_eq, hgenW0_eq]
    rfl
  have hgenW : IsSubstackGenericPointImage Y.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_int (r_int.vcomp q.left) ζ) := by
    refine ⟨W_S, a_W, z0, hηW_gen, ?_⟩
    let qL : StackInGroupoids.Hom X.X Y.X := q.left
    have hrq_eq : r_int.vcomp qL =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)).vcomp (r_V.vcomp qL) := by
      rw [hr_int_eq]
      exact strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)) r_V qL
    have h1 : dmFiniteTypeProperStacks.pointOfScheme Y.X U_int (r_int.vcomp qL) ζ =
        dmFiniteTypeProperStacks.pointOfScheme Y.X V (r_V.vcomp qL) (ιU ζ) :=
      (congrArg (fun φ : StackInGroupoids.Hom (schemeStack U_int) Y.X =>
        dmFiniteTypeProperStacks.pointOfScheme Y.X U_int φ ζ) hrq_eq).trans
        (pointOfScheme_vcomp_ofPresheafHom ιU (r_V.vcomp qL) ζ)
    have h2 : dmFiniteTypeProperStacks.pointOfScheme Y.X V (r_V.vcomp qL) (ιU ζ) =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z0) :=
      (hpt_q (ιU ζ)).trans (congrArg (fun w => W.W.pointsMap
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w)) hqV_ζ)
    let : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
    have h3 : dmFiniteTypeProperStacks.pointOfScheme Y.X W_S (a_W.vcomp W.W.objects.ι) z0 =
        W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z0) := by
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme Y W.W W_S a_W z0).symm
    exact h3.trans (h2.symm.trans h1.symm)
  -- Step 5: obtain `V_0` via `exists_inverseImageComponent_of_etale_chart_generic_point`
  -- and `HasFlatPullbackLength q W V_0 1` via `hasFlatPullbackLength_of_etale_chart`.
  obtain ⟨V_0, hV0_comp, hV0_gen⟩ :=
    exists_inverseImageComponent_of_etale_chart_generic_point
      hX hY q hq W U_int hU_noeth p_int hp_int_et r_int ⟨Iso.refl _⟩ ζ hζ_mem hgenW
  have hlen_raw :=
    hasFlatPullbackLength_of_etale_chart q W V_0 hV0_comp hX hY
      U_int hU_noeth p_int hp_int_et r_int ⟨Iso.refl _⟩ ζ hζ_mem hV0_gen
  have hlen_one : (Module.length (U_int.presheaf.stalk ζ) (U_int.presheaf.stalk ζ)).toNat = 1 := by
    change (Module.length U_int.functionField U_int.functionField).toNat = 1
    rw [Module.length_eq_one]
    rfl
  rw [hlen_one, Nat.cast_one] at hlen_raw
  -- Step 6: compute the image of `u_s`.
  have hu_s_img : dmFiniteTypeProperStacks.pointOfScheme X.X U_int r_int u_s =
      stackPointsMap s.left
        (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z0)) := by
    rw [hr_int_eq]
    have h1 := pointOfScheme_vcomp_ofPresheafHom ιU r_V u_s
    have h2 : ιU u_s = s_V z0 := by
      change (s0 ≫ ιV0) (genericPoint W0_in_A0.toScheme) = s_V z0
      have h3 := congrFun (congrArg (fun φ : W0_in_A0.toScheme ⟶ V => (φ : W0_in_A0.toScheme → V)) hs0_fst)
        (genericPoint W0_in_A0.toScheme)
      rw [h3, hgenW0_eq]
      rfl
    exact h1.trans (by rw [h2]; exact hpt_s z0)
  exact ⟨V_0, U_int, hU_int, hU_noeth, p_int, u_s,
    dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W z0,
    hηW_gen, hp_int_et, hV0_comp, hlen_raw, hV0_gen, hu_s_img⟩

/-- Unique inverse-image component and length-one theorem for the section case:
given a flat pure-relative-dimension-one morphism `q : X ⟶ Y` of separated finite-type
Deligne–Mumford stacks over a field `K`, a codimension-one regular closed-immersion section
`s : Y ⟶ X` with 2-isomorphism `Gamma : s ≫ q ≅ id`, and an integral closed substack `W` of `Y`,
there is a unique inverse-image component `V_0` of `W` along `q` meeting the image of `s`;
it contains `s(y)` for every field point `y` of `W`, has generic flat-pullback length `1`, and
every other inverse-image component `Z ≠ V_0` has no field point in the image of `s`. -/
theorem section_case_unique_component_length_one
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : (show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from s.left.vcomp q.left) ≅
      Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (W : IntegralClosedSubstack Y) :
    ∃ V_0 : IntegralClosedSubstack X,
      IsInverseImageComponent q W V_0 ∧
      HasFlatPullbackLength q W V_0 1 ∧
      (∀ (S : Scheme.{u}) (_ : IsSpecOfField S)
          (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        W.W.objects.prop ⟨op S⟩ y →
          V_0.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y)) ∧
      (∀ Z : IntegralClosedSubstack X,
        IsInverseImageComponent q W Z →
        (∃ (S : Scheme.{u}) (_ : IsSpecOfField S)
            (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
          Z.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y)) →
        Z = V_0) := by
  classical
  -- Step 1: obtain the smooth scheme chart over `W` and the integral chart component `V_0`.
  obtain ⟨W_S, V, pW_S, a_W, q_V, s_V, p_V, hpWS_lft, hWS_noeth, hWS_red, haW_et, haW_surj,
      hV_noeth, hqV_sm, hsV_sec, hpV_et, hpt_q, hpt_s⟩ :=
    section_case_smooth_chart_over_substack hX hY q hq hpure s Gamma hs W
  have : LocallyOfFiniteType pW_S := hpWS_lft
  have : IsLocallyNoetherian W_S := hWS_noeth
  have : IsReduced W_S := hWS_red
  have : IsLocallyNoetherian V := hV_noeth
  have : Smooth q_V := hqV_sm
  obtain ⟨V_0, U_int, hU_int, hU_noeth, p_int, u_s, η_W, hηW_gen, hp_int_et, hV0_comp,
      hV0_len, hV0_gen, hu_s_img⟩ :=
    section_case_integral_chart_component_length_one hX hY q hq s W W_S V pW_S a_W
      haW_et haW_surj q_V s_V hsV_sec p_V hpV_et hpt_q hpt_s
  have : IsIntegral U_int := hU_int
  let qL : StackInGroupoids.Hom X.X Y.X := q.left
  let sL : StackInGroupoids.Hom Y.X X.X := s.left
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V_0.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V_0.W.toStack
  let : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  let : V_0.W.objects.IsClosedUnderMapObj := V_0.W.isClosedUnderMapObj
  let Zover : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.twoFibreProduct q (W.W.inclusionOver Y)
  let fstHom : StackInGroupoids.Hom Zover.X X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left (W.W.inclusionOver Y).left
  have hWover := closedSubstack_inherits_stack_properties Y W
  have hZoverDM : IsDeligneMumford Zover.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover := by
    obtain ⟨hsepP, hdmP⟩ := product_separated_dm_stack q (W.W.inclusionOver Y)
      hX.2.2 hY.2.2 hWover.2.2 hX.2.1 hY.2.1 hWover.2.1 hX.1 hY.1 hWover.1
    exact ⟨hdmP, hsepP, twoFibreProduct_finiteType q (W.W.inclusionOver Y)
      hX.1 hY.1 hWover.1 hX.2.1 hY.2.1 hWover.2.1 hX.2.2 hY.2.2 hWover.2.2⟩
  have hfst_inj : Function.Injective (stackPointsMap fstHom) := by
    apply stackPointsMap_injective_of_fullyFaithful
    intro U'
    have hβ : ((W.W.inclusionOver Y).left.app ⟨op U'⟩).toFunctor.FullyFaithful :=
      (W.W.objects.prop ⟨op U'⟩).fullyFaithfulι
    show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
      (W.W.inclusionOver Y).left).app ⟨op U'⟩).toFunctor.FullyFaithful
    have hπ := twoFiberProduct_pi1_fullyFaithful
      (q.left.app ⟨op U'⟩).toFunctor
      ((W.W.inclusionOver Y).left.app ⟨op U'⟩).toFunctor hβ
    have := hπ.1
    have := hπ.2
    rw [TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    exact Functor.FullyFaithful.ofFullyFaithful
      (Limits.CategoricalPullback.π₁ (q.left.app ⟨op U'⟩).toFunctor
        ((W.W.inclusionOver Y).left.app ⟨op U'⟩).toFunctor)
  -- Closure of `{η_{V_0}}` equals `range V_0.W.pointsMap`.
  have hV0_cl : closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X U_int
      (p_int.vcomp fstHom) (genericPoint U_int))) = Set.range V_0.W.pointsMap := by
    obtain ⟨T0, t0, x0, hη0_gen, hη0_eq⟩ := hV0_gen
    obtain ⟨ι0, hι0_emb, hι0_mk⟩ := V_0.W.exists_isClosedEmbedding_points
    have hι0_eq : ι0 = V_0.W.pointsMap := by
      funext pt
      induction pt using Quot.ind with
      | _ a => exact hι0_mk ⟨a.S, a.isSpecOfField, a.x⟩
    have hpt : V_0.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V_0.W.toStack T0 t0 x0) =
        dmFiniteTypeProperStacks.pointOfScheme X.X U_int (p_int.vcomp fstHom) (genericPoint U_int) := by
      rw [← hη0_eq]
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact ClosedSubstack.pointsMap_ofScheme X V_0.W T0 t0 x0
    rw [← hpt, ← hι0_eq]
    change closure ({ι0 (dmFiniteTypeProperStacks.pointOfScheme V_0.W.toStack T0 t0 x0)} : Set _) = _
    rw [← Set.image_singleton, hι0_emb.closure_image_eq, hη0_gen.def, Set.image_univ]
  -- Step 2: every field point `s(y)` with `y ∈ W` lies in `V_0`.
  have hV0_contains_sW : ∀ (S : Scheme.{u}) (_ : IsSpecOfField S)
      (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
      W.W.objects.prop ⟨op S⟩ y →
        V_0.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y) := by
    intro S hS y hyW
    have hpt_ηVs : stackPointsMap sL (W.W.pointsMap η_W) ∈ Set.range V_0.W.pointsMap := by
      rw [← hV0_cl]
      have hu_s_img' : dmFiniteTypeProperStacks.pointOfScheme X.X U_int
          (p_int.vcomp fstHom) u_s = stackPointsMap sL (W.W.pointsMap η_W) := hu_s_img
      rw [← hu_s_img']
      have hsp : genericPoint U_int ⤳ u_s := genericPoint_specializes u_s
      have hcont : Continuous (dmFiniteTypeProperStacks.pointOfScheme X.X U_int
          (p_int.vcomp fstHom)) :=
        continuous_iSup_rng (i := U_int)
          (continuous_iSup_rng (i := p_int.vcomp fstHom) continuous_coinduced_rng)
      exact specializes_iff_mem_closure.mp (hsp.map hcont)
    -- Specialize from `η_W` to `[y]` in `|W|`, then map continuously via `s ∘ ι_W` into `|X|`.
    let ptY : dmFiniteTypeProperStacks.points W.W.toStack :=
      Quot.mk _ ⟨S, hS, ⟨y, hyW⟩⟩
    have hspW : η_W ⤳ ptY := hηW_gen.specializes (Set.mem_univ ptY)
    have hcont_sW : Continuous (fun pt : dmFiniteTypeProperStacks.points W.W.toStack =>
        stackPointsMap sL (W.W.pointsMap pt)) := by
      let compW : StackInGroupoids.Hom W.W.toStack X.X := W.W.objects.ι.vcomp sL
      obtain ⟨φ, hφ_cont, hφ_mk⟩ := exists_continuous_points_map_mk compW
      have heq : (fun pt : dmFiniteTypeProperStacks.points W.W.toStack =>
          stackPointsMap sL (W.W.pointsMap pt)) = φ := by
        funext pt
        induction pt using Quot.ind with
        | _ a =>
          have h1 := hφ_mk a
          have h2 : W.W.pointsMap (Quot.mk _ a) =
              (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ : StackPoints Y.X) := rfl
          have h3 : stackPointsMap sL
              (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ : StackPoints Y.X) =
              (Quot.mk _ ⟨a.S, a.isSpecOfField, (sL.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :
                StackPoints X.X) :=
            stackPointsMap_mk sL a.S a.isSpecOfField a.x.obj
          exact (congrArg (stackPointsMap sL) h2).trans (h3.trans h1.symm)
      rw [heq]
      exact hφ_cont
    have hspX : stackPointsMap sL (W.W.pointsMap η_W) ⤳
        stackPointsMap sL (W.W.pointsMap ptY) := hspW.map hcont_sW
    have hpt_sy : stackPointsMap sL (W.W.pointsMap ptY) ∈ Set.range V_0.W.pointsMap := by
      have hcl_sub : closure (Set.singleton (stackPointsMap sL (W.W.pointsMap η_W))) ⊆
          Set.range V_0.W.pointsMap :=
        V_0.W.pointsMap_isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hpt_ηVs)
      exact hcl_sub (specializes_iff_mem_closure.mp hspX)
    obtain ⟨pt0, hpt0⟩ := hpt_sy
    obtain ⟨⟨S0, hS0, x0⟩, rfl⟩ := Quot.exists_rep (show StackPoints V_0.W.toStack from pt0)
    have hclass : (Quot.mk _ ⟨S, hS, (sL.app ⟨op S⟩).toFunctor.obj y⟩ : StackPoints X.X) =
        (Quot.mk _ ⟨S0, hS0, x0.obj⟩ : StackPoints X.X) := by
      have h1 : stackPointsMap sL (W.W.pointsMap ptY) =
          (Quot.mk _ ⟨S, hS, (sL.app ⟨op S⟩).toFunctor.obj y⟩ : StackPoints X.X) :=
        stackPointsMap_mk sL S hS y
      exact h1.symm.trans hpt0.symm
    exact V_0.W.mem_of_points_eq
      ⟨S, hS, (sL.app ⟨op S⟩).toFunctor.obj y⟩
      ⟨S0, hS0, x0.obj⟩ hclass x0.property
  -- Step 3: uniqueness & disjointness — any component `Z` meeting `s(Y)` equals `V_0`.
  refine ⟨V_0, hV0_comp, hV0_len, hV0_contains_sW, ?_⟩
  intro Z hZ ⟨S, hS, y, hyZ⟩
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
  -- (3a) `y` lies in `W` because `s(y) ∈ Z ⊆ q⁻¹(W)` and `s ≫ q ≅ id`.
  have hyW : W.W.objects.prop ⟨op S⟩ y := by
    have hqsy : W.W.objects.prop ⟨op S⟩
        ((q.left.app ⟨op S⟩).toFunctor.obj ((s.left.app ⟨op S⟩).toFunctor.obj y)) :=
      isContainedInInverseImage_apply hZ.1 ⟨op S⟩ _ hyZ
    have he : ((s.left.vcomp q.left).app ⟨op S⟩).toFunctor.obj y ≅ y :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Gamma ⟨op S⟩)).app y
    exact (W.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩).of_iso he hqsy
  -- (3b) Lift `[y] ∈ |W|` to a point `w0 : W_S`.
  have haW_sm : IsRepresentableWith (HoldsViaSome @Smooth) a_W := by
    refine ⟨haW_et.1, haW_et.2.1, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := haW_et.2.2 T' t'
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨w0, hw0_raw⟩ := smoothAtlas_pointOfScheme_surjective W.W.toStack
    ⟨W_S, a_W, haW_sm, haW_surj⟩ (Quot.mk _ ⟨S, hS, ⟨y, hyW⟩⟩)
  have hw0 : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w0 =
      (Quot.mk _ ⟨S, hS, ⟨y, hyW⟩⟩ : dmFiniteTypeProperStacks.points W.W.toStack) := hw0_raw
  -- (3c) Get a witnessed generic point `ηZ` of `Z` lying over `η_W` via `flat_components_dominate`
  -- + `inverse_image_component_over_generic_point`.
  obtain ⟨⟨L0, hL0, y0⟩, hηW_rep⟩ := Quot.exists_rep (show StackPoints W.W.toStack from η_W)
  have hηW_gen' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (show dmFiniteTypeProperStacks.points W.W.toStack from Quot.mk _ ⟨L0, hL0, y0⟩) Set.univ :=
    hηW_rep ▸ hηW_gen
  obtain ⟨L1, hL1, w1, hZ_gen_wit, hW_pt_eq⟩ :=
    inverse_image_component_over_generic_point hX hY q W L0 hL0 y0 hηW_gen' Z hZ.1
      (fun W' hW' => flat_components_dominate hX hY q hq W Z hZ W' hW')
  -- `ξ_Z` is the image of the generic point of `Z` in `|X|`.
  let ξ_Z : dmFiniteTypeProperStacks.points X.X :=
    Quot.mk _ ⟨L1, hL1, w1.fst⟩
  have hξZ_gen : IsSubstackGenericPointImage X.X Z.W ξ_Z := hZ_gen_wit
  -- (3d) Helper: lift any generization `ξ_Z ⤳ x` (with `x = pointOfScheme X.X A (pA.vcomp fstHom) a0`
  -- in `range Z.W.pointsMap`) along an étale chart `pA : h_A ⟶ Zover` to a point `a' : A`
  -- with `a' ⤳ a0` and `pointOfScheme X.X A (pA.vcomp fstHom) a' = ξ_Z`.
  have hLift_ξZ : ∀ (A : Scheme.{u}) (pA : StackInGroupoids.Hom (schemeStack A) Zover.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) pA) (a0 : A)
      (ha0 : dmFiniteTypeProperStacks.pointOfScheme X.X A (pA.vcomp fstHom) a0 ∈
        Set.range Z.W.pointsMap),
      ∃ a' : A, a' ⤳ a0 ∧
        dmFiniteTypeProperStacks.pointOfScheme X.X A (pA.vcomp fstHom) a' = ξ_Z := by
    intro A pA hpA_et a0 ha0
    -- Lift `Z`'s étale atlas into `Zover` (same pattern as `le_inverseImageComponent_of_etale_chart_generic_point`).
    obtain ⟨U', pZ, hpZE, hpZS⟩ := Z.etaleAtlas_exists
    have hpZsm : IsRepresentableWith (HoldsViaSome @Smooth) pZ := by
      refine ⟨hpZE.1, hpZE.2.1, fun T' t' => ?_⟩
      obtain ⟨R, π, hπ⟩ := hpZE.2.2 T' t'
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    obtain ⟨pt0, hpt0⟩ := ha0
    obtain ⟨u0, hu0_raw⟩ := smoothAtlas_pointOfScheme_surjective Z.W.toStack ⟨U', pZ, hpZsm, hpZS⟩ pt0
    have hu0 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U' pZ u0 = pt0 := hu0_raw
    -- Get generic point `ηZ_pt` of `|Z|` mapping to `ξ_Z`.
    obtain ⟨Tz, tz, xz, hηz_gen, hηz_eq⟩ := hξZ_gen
    let ηZ_pt : dmFiniteTypeProperStacks.points Z.W.toStack :=
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Tz tz xz
    have hηZ_img : Z.W.pointsMap ηZ_pt = ξ_Z := by
      dsimp [ηZ_pt]
      rw [← hηz_eq]
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme X Z.W Tz tz xz).symm
    obtain ⟨u', hu'sp, hu'eq⟩ := etaleAtlas_lift_generization (Z.W.toStackOver X)
      (closedSubstack_inherits_stack_properties X Z) pZ hpZE hpZS u0 ηZ_pt (by
        have h1 : StackPoints.ofScheme pZ u0 = pt0 := by
          rw [← dmFiniteTypeProperStacks_pointOfScheme]; exact hu0
        exact h1.symm ▸ hηz_gen.specializes (Set.mem_univ pt0))
    have hprop : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w' : (schemeStack U').toSchPseudofunctor.obj T'),
        W.W.objects.prop T'
          ((((pZ.vcomp Z.W.objects.ι).vcomp q.left).app T').toFunctor.obj w') := by
      intro T' w'
      exact isContainedInInverseImage_apply hZ.1 T' _ ((pZ.app T').toFunctor.obj w').property
    let a2 : StackInGroupoids.Hom (schemeStack U') W.W.toStack :=
      W.W.lift ((pZ.vcomp Z.W.objects.ι).vcomp q.left) hprop
    have ha2ι : a2 ≫ (W.W.inclusionOver Y).left = (pZ.vcomp Z.W.objects.ι) ≫ q.left :=
      ClosedSubstack.lift_comp_inclusion W.W _ hprop
    let bZ : StackInGroupoids.Hom (schemeStack U') Zover.X :=
      TauCeti.Stack.twoFiberProduct.lift q.left (W.W.inclusionOver Y).left
        (pZ.vcomp Z.W.objects.ι) a2 (eqToIso ha2ι.symm)
    have hcontbZ : Continuous (StackPoints.ofScheme bZ) :=
      continuous_iff_coinduced_le.mpr (le_iSup_of_le U' (le_iSup_of_le bZ le_rfl))
    have hfst_bZ : ∀ u : U',
        stackPointsMap fstHom (StackPoints.ofScheme bZ u) =
          Z.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U' pZ u) := by
      intro u
      have h1 : stackPointsMap fstHom (StackPoints.ofScheme bZ u) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U' (bZ.vcomp fstHom) u :=
        stackPointsMap_pointOfScheme bZ fstHom u
      have h2 : dmFiniteTypeProperStacks.pointOfScheme X.X U' (bZ.vcomp fstHom) u =
          dmFiniteTypeProperStacks.pointOfScheme X.X U' (pZ.vcomp Z.W.objects.ι) u :=
        pointOfScheme_eq_of_iso (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
          q.left (W.W.inclusionOver Y).left (pZ.vcomp Z.W.objects.ι) a2 (eqToIso ha2ι.symm)) u
      rw [h1, h2]
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme X Z.W U' pZ u).symm
    have hbu0 : StackPoints.ofScheme bZ u0 = StackPoints.ofScheme pA a0 := by
      apply hfst_inj
      rw [hfst_bZ u0, hu0, hpt0]
      exact (stackPointsMap_pointOfScheme pA fstHom a0).symm
    have hspecZ : StackPoints.ofScheme bZ u' ⤳ StackPoints.ofScheme pA a0 :=
      hbu0 ▸ hu'sp.map hcontbZ
    obtain ⟨a', ha'sp, ha'eq⟩ :=
      etaleChart_lift_generization Zover hZoverDM pA hpA_et a0 (StackPoints.ofScheme bZ u') hspecZ
    refine ⟨a', ha'sp, ?_⟩
    have h1 := congrArg (stackPointsMap fstHom) ha'eq
    have h2 : stackPointsMap fstHom (StackPoints.ofScheme pA a') =
        dmFiniteTypeProperStacks.pointOfScheme X.X A (pA.vcomp fstHom) a' :=
      stackPointsMap_pointOfScheme pA fstHom a'
    have hu'eq' : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U' pZ u' = ηZ_pt := hu'eq
    exact h2.symm.trans (h1.trans ((hfst_bZ u').trans (by rw [hu'eq', hηZ_img])))
  -- (3e) Apply `hLift_ξZ` to `p_V` at `s_V w0` to get `z' : V` with `z' ⤳ s_V w0` and `r_V z' = ξ_Z`.
  have hsVw0_in_Z : dmFiniteTypeProperStacks.pointOfScheme X.X V (p_V.vcomp fstHom) (s_V w0) ∈
      Set.range Z.W.pointsMap := by
    have hs1 : dmFiniteTypeProperStacks.pointOfScheme X.X V (p_V.vcomp fstHom) (s_V w0) =
        stackPointsMap sL (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W w0)) :=
      hpt_s w0
    rw [hs1, hw0]
    refine ⟨Quot.mk _ ⟨S, hS, ⟨(sL.app ⟨op S⟩).toFunctor.obj y, hyZ⟩⟩, ?_⟩
    exact (stackPointsMap_mk sL S hS y).symm
  obtain ⟨z', hz'sp, hz'img⟩ := hLift_ξZ V p_V hpV_et (s_V w0) hsVw0_in_Z
  -- (3f) Show `a_W (q_V z') = η_W`.
  have hqVz'_ηW : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V z') = η_W := by
    apply W.W.pointsMap_injective
    have hq1 : W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V z')) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X V ((p_V.vcomp fstHom).vcomp qL) z' :=
      (hpt_q z').symm
    have hq2 : dmFiniteTypeProperStacks.pointOfScheme Y.X V ((p_V.vcomp fstHom).vcomp qL) z' =
        stackPointsMap qL ξ_Z := by
      rw [← hz'img]
      exact (stackPointsMap_pointOfScheme (p_V.vcomp fstHom) qL z').symm
    -- `stackPointsMap qL ξ_Z = W.W.pointsMap η_W`, using `w1.iso` and `hW_pt_eq`.
    have hqξ : stackPointsMap qL ξ_Z =
        (Quot.mk _ ⟨L1, hL1, (qL.app ⟨op L1⟩).toFunctor.obj w1.fst⟩ : StackPoints Y.X) :=
      stackPointsMap_mk qL L1 hL1 w1.fst
    have hw1_iso : (Quot.mk _ ⟨L1, hL1, (qL.app ⟨op L1⟩).toFunctor.obj w1.fst⟩ : StackPoints Y.X) =
        W.W.pointsMap (Quot.mk _ ⟨L1, hL1, w1.snd⟩) := by
      refine Quot.sound ⟨L1, hL1, 𝟙 L1, 𝟙 L1, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId ⟨op L1⟩)).app _ ≪≫
        w1.iso ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId ⟨op L1⟩)).symm.app _
    exact hq1.trans (hq2.trans (hqξ.trans (hw1_iso.trans
      (congrArg W.W.pointsMap (hW_pt_eq.trans hηW_rep)))))
  -- (3g) Form the integral reduced closed subscheme `C_red = closure {q_V z'}` of `W_S`
  -- and pull back `q_V : V ⟶ W_S` along `i_C : C_red ↪ W_S`.
  let I_C : W_S.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure ({q_V z'} : Set W_S))
  let C_red : Scheme.{u} := I_C.subscheme
  let i_C : C_red ⟶ W_S := I_C.subschemeι
  have : IsIntegral C_red := Hironaka.Resolution.isIntegral_subscheme_vanishingIdeal_closure (q_V z')
  have : AlgebraicGeometry.IsClosedImmersion i_C := inferInstance
  have : LocallyOfFiniteType (i_C ≫ pW_S) := inferInstance
  let V_C : Scheme.{u} := Limits.pullback q_V i_C
  let q_C : V_C ⟶ C_red := Limits.pullback.snd q_V i_C
  let π_C : V_C ⟶ V := Limits.pullback.fst q_V i_C
  have : Smooth q_C := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion π_C := inferInstance
  let s_C : C_red ⟶ V_C :=
    Limits.pullback.lift (i_C ≫ s_V) (𝟙 C_red)
      (by rw [Category.assoc, hsV_sec, Category.comp_id, Category.id_comp])
  have hsC_sec : s_C ≫ q_C = 𝟙 C_red := Limits.pullback.lift_snd _ _ _
  have hsC_fst : s_C ≫ π_C = i_C ≫ s_V := Limits.pullback.lift_fst _ _ _
  -- Both `z'` and `s_V w0` lie in the closed subscheme `V_C` (since `q_V z' ∈ C` and `q_V z' ⤳ w0`).
  have hw0_in_C : w0 ∈ closure ({q_V z'} : Set W_S) := by
    have hsp : q_V z' ⤳ q_V (s_V w0) := hz'sp.map q_V.continuous
    have hqw0 : q_V (s_V w0) = w0 :=
      congrFun (congrArg (fun φ : W_S ⟶ W_S => (φ : W_S → W_S)) hsV_sec) w0
    rw [hqw0] at hsp
    exact specializes_iff_mem_closure.mp hsp
  have hC_range : Set.range i_C = closure ({q_V z'} : Set W_S) := by
    change Set.range I_C.subschemeι = closure ({q_V z'} : Set W_S)
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  obtain ⟨c_w0, hc_w0⟩ : ∃ c : C_red, i_C c = w0 := by
    rw [← Set.mem_range, hC_range]; exact hw0_in_C
  have hπC_surj_on_preimage : ∀ v : V, q_V v ∈ Set.range i_C → ∃ vC : V_C, π_C vC = v := by
    intro v ⟨c, hc⟩
    obtain ⟨vC, hvC1, -⟩ := Scheme.Pullback.exists_preimage_pullback v c hc.symm
    exact ⟨vC, hvC1⟩
  obtain ⟨zC, hzC_eq⟩ := hπC_surj_on_preimage z' (by
    rw [hC_range]; exact subset_closure (Set.mem_singleton _))
  have hsC_cw0_eq : π_C (s_C c_w0) = s_V w0 := by
    have h := congrFun (congrArg (fun φ : C_red ⟶ V => (φ : C_red → V)) hsC_fst) c_w0
    change π_C (s_C c_w0) = s_V (i_C c_w0) at h
    rw [h, hc_w0]
  have hzC_sp : zC ⤳ s_C c_w0 := by
    have h1 : π_C zC ⤳ π_C (s_C c_w0) := by rw [hzC_eq, hsC_cw0_eq]; exact hz'sp
    exact (π_C.isClosedEmbedding.isInducing.specializes_iff (x := zC) (y := s_C c_w0)).mp h1
  -- (3h) Apply `scheme_smooth_section_component` on `(V_C, C_red, q_C, s_C)`.
  obtain ⟨E0, hE0, hsC_ηC_mem, hE0_uniq, -⟩ :=
    scheme_smooth_section_component (i_C ≫ pW_S) q_C s_C hsC_sec
  let E : Set V_C := irreducibleComponent zC
  have hE : E ∈ irreducibleComponents V_C := irreducibleComponent_mem_irreducibleComponents zC
  have hzC_E : zC ∈ E := mem_irreducibleComponent
  have hsC_cw0_E : s_C c_w0 ∈ E :=
    (isClosed_of_mem_irreducibleComponents E hE).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hzC_E) (specializes_iff_mem_closure.mp hzC_sp)
  have hE_eq : E = E0 := hE0_uniq E hE ⟨c_w0, hsC_cw0_E⟩
  have hsC_ηC_E : s_C (genericPoint C_red) ∈ E := hE_eq ▸ hsC_ηC_mem
  obtain ⟨ξ_E, hξE_gen⟩ := QuasiSober.sober hE.1 (isClosed_of_mem_irreducibleComponents E hE)
  have hξE_sp_zC : ξ_E ⤳ zC := hξE_gen.specializes hzC_E
  have hξE_sp_sC : ξ_E ⤳ s_C (genericPoint C_red) := hξE_gen.specializes hsC_ηC_E
  -- (3i) Show `pointOfScheme X.X V (p_V.vcomp fstHom) (π_C ξ_E) = ξ_Z` (by maximality of `Z`),
  -- hence `ξ_Z ⤳ stackPointsMap sL (W.W.pointsMap η_W)`.
  let xE : dmFiniteTypeProperStacks.points X.X :=
    dmFiniteTypeProperStacks.pointOfScheme X.X V (p_V.vcomp fstHom) (π_C ξ_E)
  have hcont_rV : Continuous (dmFiniteTypeProperStacks.pointOfScheme X.X V (p_V.vcomp fstHom)) :=
    continuous_iSup_rng (i := V)
      (continuous_iSup_rng (i := p_V.vcomp fstHom) continuous_coinduced_rng)
  have hxE_sp_ξZ : xE ⤳ ξ_Z := by
    rw [← hz'img, ← hzC_eq]
    exact (hξE_sp_zC.map π_C.continuous).map hcont_rV
  have hxE_eq_ξZ : xE = ξ_Z := by
    obtain ⟨Z', hZ'_gen⟩ := cyclePushforward_strict_transform_substack hX xE
    have hxE_in_qW : ∀ (x' : dmFiniteTypeProperStacks.points X.X),
        x' ∈ Set.range Z'.W.pointsMap →
          stackPointsMap qL x' ∈ Set.range W.W.pointsMap := by
      intro x' hx'
      have hxE_qW : stackPointsMap qL xE ∈ Set.range W.W.pointsMap := by
        have h1 : stackPointsMap qL xE =
            dmFiniteTypeProperStacks.pointOfScheme Y.X V ((p_V.vcomp fstHom).vcomp qL) (π_C ξ_E) :=
          stackPointsMap_pointOfScheme (p_V.vcomp fstHom) qL (π_C ξ_E)
        have h2 : dmFiniteTypeProperStacks.pointOfScheme Y.X V ((p_V.vcomp fstHom).vcomp qL) (π_C ξ_E) =
            W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack W_S a_W (q_V (π_C ξ_E))) :=
          hpt_q (π_C ξ_E)
        rw [h1, h2]
        exact Set.mem_range_self _
      obtain ⟨φq, hφq_cont, hφq_mk⟩ := exists_continuous_points_map_mk qL
      have hφq_eq : φq = stackPointsMap qL := by
        funext pt
        induction pt using Quot.ind with
        | _ a => exact (hφq_mk a).trans (stackPointsMap_mk qL a.S a.isSpecOfField a.x).symm
      have hsp_x' : xE ⤳ x' := hZ'_gen.specializes hx'
      have hsp_q : stackPointsMap qL xE ⤳ stackPointsMap qL x' :=
        hsp_x'.map (hφq_eq ▸ hφq_cont)
      exact W.W.pointsMap_isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hxE_qW) (specializes_iff_mem_closure.mp hsp_q)
    have hZ'_cont : IsContainedInInverseImage q.left W.W Z'.W := by
      change IsContainedInInverseImage qL W.W Z'.W
      rw [isContainedInInverseImage_iff]
      intro T' x' hx'
      rw [inverseImage_prop_iff]
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Z'
        ((Z'.W.inclusionOver X).left.vcomp qL) W.W (fun a => ?_) T' ⟨x', hx'⟩
      have ha_in_Z' : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ : StackPoints X.X) ∈
          Set.range Z'.W.pointsMap := ⟨Quot.mk _ a, rfl⟩
      obtain ⟨pw, hpw⟩ := hxE_in_qW _ ha_in_Z'
      obtain ⟨⟨Sw, hSw, xw⟩, rfl⟩ := Quot.exists_rep (show StackPoints W.W.toStack from pw)
      have hcl : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (qL.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ : StackPoints Y.X) =
          (Quot.mk _ ⟨Sw, hSw, xw.obj⟩ : StackPoints Y.X) :=
        (stackPointsMap_mk qL a.S a.isSpecOfField a.x.obj).symm.trans hpw.symm
      exact W.W.mem_of_points_eq ⟨a.S, a.isSpecOfField, (qL.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩
        ⟨Sw, hSw, xw.obj⟩ hcl xw.property
    have hZ_le_Z' : Z.W ≤ Z'.W := by
      have hξZ_in_Z' : ξ_Z ∈ Set.range Z'.W.pointsMap := by
        rw [← hZ'_gen.def]
        exact specializes_iff_mem_closure.mp hxE_sp_ξZ
      obtain ⟨Tz, tz, xz, hηz_gen, hηz_eq⟩ := hξZ_gen
      obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
      have hιZ_eq : ιZ = Z.W.pointsMap := by
        funext pt
        induction pt using Quot.ind with
        | _ a => exact hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩
      have hrangeZ : Set.range Z.W.pointsMap = closure ({ξ_Z} : Set _) := by
        have hpt : Z.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Tz tz xz) = ξ_Z := by
          rw [← hηz_eq]
          simp only [dmFiniteTypeProperStacks_pointOfScheme]
          exact (ClosedSubstack.pointsMap_ofScheme X Z.W Tz tz xz).symm
        rw [← hpt, ← hιZ_eq, ← Set.image_singleton, hιZ_emb.closure_image_eq, hηz_gen.def, Set.image_univ]
      have hsub : Set.range Z.W.pointsMap ⊆ Set.range Z'.W.pointsMap := by
        rw [hrangeZ]
        exact Z'.W.pointsMap_isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hξZ_in_Z')
      rw [ClosedSubstack.le_iff]
      intro T' x' hx'
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left Z'.W
        (fun a => ?_) T' ⟨x', hx'⟩
      obtain ⟨pz', hpz'⟩ := hsub ⟨Quot.mk _ a, rfl⟩
      obtain ⟨⟨Sz', hSz', xz'⟩, rfl⟩ := Quot.exists_rep (show StackPoints Z'.W.toStack from pz')
      exact Z'.W.mem_of_points_eq ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨Sz', hSz', xz'.obj⟩ hpz'.symm xz'.property
    have hZ'_le_Z : Z'.W ≤ Z.W := hZ.2 Z' hZ'_cont hZ_le_Z'
    have hZ'_eq_Z : Z' = Z := integralClosedSubstack_eq_of_W_eq (le_antisymm hZ'_le_Z hZ_le_Z')
    have hxE_in_Z : xE ∈ Set.range Z.W.pointsMap := by
      rw [← hZ'_eq_Z, ← hZ'_gen.def]
      exact subset_closure (Set.mem_singleton xE)
    obtain ⟨pxE, hpxE⟩ := hxE_in_Z
    obtain ⟨Tz, tz, xz, hηz_gen, hηz_eq⟩ := hξZ_gen
    let pξZ : dmFiniteTypeProperStacks.points Z.W.toStack :=
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Tz tz xz
    have hpξZ : Z.W.pointsMap pξZ = ξ_Z := by
      dsimp [pξZ]
      rw [← hηz_eq]
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme X Z.W Tz tz xz).symm
    have hsp1 : pξZ ⤳ pxE := hηz_gen.specializes (Set.mem_univ pxE)
    have hsp2 : pxE ⤳ pξZ := by
      obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
      have hιZ_eq : ιZ = Z.W.pointsMap := by
        funext pt
        induction pt using Quot.ind with
        | _ a => exact hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩
      have hind : Topology.IsInducing Z.W.pointsMap := (hιZ_eq ▸ hιZ_emb).isInducing
      exact (hind.specializes_iff (x := pxE) (y := pξZ)).mp (by rw [hpxE, hpξZ]; exact hxE_sp_ξZ)
    have : @T0Space (dmFiniteTypeProperStacks.points Z.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) :=
      integralClosedSubstack_points_t0Space hX Z
    have hpeq : pxE = pξZ := (Specializes.antisymm hsp2 hsp1).eq
    rw [← hpxE, hpeq, hpξZ]
  -- (3j) Since `ξ_E ⤳ s_C (genericPoint C_red)`, we get `ξ_Z ⤳ stackPointsMap sL (W.W.pointsMap η_W)`.
  have hηVs_in_Z : stackPointsMap sL (W.W.pointsMap η_W) ∈ Set.range Z.W.pointsMap := by
    have himg_sC : dmFiniteTypeProperStacks.pointOfScheme X.X V (p_V.vcomp fstHom)
        (π_C (s_C (genericPoint C_red))) = stackPointsMap sL (W.W.pointsMap η_W) := by
      have h1 : π_C (s_C (genericPoint C_red)) = s_V (i_C (genericPoint C_red)) :=
        congrFun (congrArg (fun φ : C_red ⟶ V => (φ : C_red → V)) hsC_fst) (genericPoint C_red)
      have h2 : i_C (genericPoint C_red) = q_V z' := by
        have hg := Stacks.Chow.genericPoint_subscheme_vanishingIdeal_closure_singleton (q_V z')
        change i_C (genericPoint C_red) = q_V z'
        rw [hg]; rfl
      rw [h1, h2]
      exact (hpt_s (q_V z')).trans (congrArg (fun pt => stackPointsMap sL (W.W.pointsMap pt)) hqVz'_ηW)
    have hsp : ξ_Z ⤳ stackPointsMap sL (W.W.pointsMap η_W) := by
      rw [← hxE_eq_ξZ, ← himg_sC]
      exact (hξE_sp_sC.map π_C.continuous).map hcont_rV
    have hξZ_in_Z : ξ_Z ∈ Set.range Z.W.pointsMap := by
      obtain ⟨Tz, tz, xz, -, hηz_eq⟩ := hξZ_gen
      refine ⟨dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack Tz tz xz, ?_⟩
      rw [← hηz_eq]
      simp only [dmFiniteTypeProperStacks_pointOfScheme]
      exact (ClosedSubstack.pointsMap_ofScheme X Z.W Tz tz xz).symm
    exact Z.W.pointsMap_isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hξZ_in_Z) (specializes_iff_mem_closure.mp hsp)
  -- (3k) Lift `ξ_Z ⤳ η_{V_s}` along `p_int : h_{U_int} ⟶ Zover` at `u_s`!
  have hus_in_Z : dmFiniteTypeProperStacks.pointOfScheme X.X U_int (p_int.vcomp fstHom) u_s ∈
      Set.range Z.W.pointsMap := by
    have hu_s_img' : dmFiniteTypeProperStacks.pointOfScheme X.X U_int
        (p_int.vcomp fstHom) u_s = stackPointsMap sL (W.W.pointsMap η_W) := hu_s_img
    exact hu_s_img'.symm ▸ hηVs_in_Z
  obtain ⟨u', -, hu'_img⟩ := hLift_ξZ U_int p_int hp_int_et u_s hus_in_Z
  -- Since `U_int` is integral, `genericPoint U_int ⤳ u'`, so `ξ_Z ∈ range V_0.W.pointsMap`!
  have hξZ_in_V0 : ξ_Z ∈ Set.range V_0.W.pointsMap := by
    rw [← hV0_cl, ← hu'_img]
    have hcont_int : Continuous (dmFiniteTypeProperStacks.pointOfScheme X.X U_int
        (p_int.vcomp fstHom)) :=
      continuous_iSup_rng (i := U_int)
        (continuous_iSup_rng (i := p_int.vcomp fstHom) continuous_coinduced_rng)
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes u').map hcont_int)
  exact inverseImageComponent_eq_of_generic_in q W Z V_0 hZ hV0_comp ξ_Z hξZ_gen hξZ_in_V0

end HodgeAtoms.Stack
