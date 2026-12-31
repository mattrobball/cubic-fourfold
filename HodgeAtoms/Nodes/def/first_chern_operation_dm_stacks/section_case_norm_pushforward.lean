module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_norm_open_equiv
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_norm_dim_mem
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists_germ_repr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over the open subset where the pulled-back normalization `π ∣_ U_s` is an isomorphism, the
induced morphism `r : D_s ⟶ V_s` from the strict transform `D_s` to `V_s` has coarse function-field
degree `1`. -/
theorem section_case_norm_coarseDegree_one
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u}) [IsLocallyNoetherian U_int]
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    (u_s : U_int) (hu_s : u_s ∈ U_s)
    (V_s : IntegralClosedSubstack X) (hVs_le : V_s.W ≤ V₀.W)
    (hVs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s))
      (Set.range V_s.W.pointsMap))
    (D_s : IntegralClosedSubstack a.source)
    (hDs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde
        ((π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)))
      (Set.range D_s.W.pointsMap))
    (r : StackOver.Hom (D_s.W.toStackOver a.source) (V_s.W.toStackOver X))
    (hr_comm : Nonempty ((show D_s.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        r.left.vcomp (V_s.W.inclusionOver X).left) ≅
      (D_s.W.inclusionOver a.source).left.vcomp
        (a.nu.left.vcomp (V₀.W.inclusionOver X).left)))
    (d : ℕ) (hd : HasCoarseDegree D_s V_s r d) :
    d = 1 := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D_s.W.toStack
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) := V_s.irreducible
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points D_s.W.toStack) := D_s.irreducible
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let : V₀.W.objects.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
  let : V_s.W.objects.IsClosedUnderMapObj := V_s.W.isClosedUnderMapObj
  let : V_s.W.objects.IsClosedUnderIsomorphisms := V_s.W.isClosedUnderIsomorphisms
  let : D_s.W.objects.IsClosedUnderMapObj := D_s.W.isClosedUnderMapObj
  let : D_s.W.objects.IsClosedUnderIsomorphisms := D_s.W.isClosedUnderIsomorphisms
  let incV₀ : StackInGroupoids.Hom V₀.W.toStack X.X := (V₀.W.inclusionOver X).left
  let incVs : StackInGroupoids.Hom V_s.W.toStack X.X := (V_s.W.inclusionOver X).left
  let incDs : StackInGroupoids.Hom D_s.W.toStack a.source.X := (D_s.W.inclusionOver a.source).left
  let nuL : StackInGroupoids.Hom a.source.X V₀.W.toStack := a.nu.left
  let rL : StackInGroupoids.Hom D_s.W.toStack V_s.W.toStack := r.left
  let ιVsV₀ : StackInGroupoids.Hom V_s.W.toStack V₀.W.toStack :=
    V₀.W.lift incVs (fun T x => hVs_le T x.obj x.property)
  have hιVsV₀_comp : ιVsV₀.vcomp incV₀ = incVs :=
    V₀.W.lift_comp_inclusion incVs (fun T x => hVs_le T x.obj x.property)
  obtain ⟨er_comm⟩ := hr_comm
  -- Unpack `HasCoarseDegree D_s V_s r d`.
  let a_D := selectedCoarseDenseAffineOpen a.source D_s
  let b_V := selectedCoarseDenseAffineOpen X V_s
  let M_D : AlgSpace.{u} := a_D.1.left
  let π_D : StackInGroupoids.Hom D_s.W.toStack (ofAlgSpace M_D) := a_D.2.1.left
  let hDM_D := a_D.2.2.2.2.1
  let hSep_D := a_D.2.2.2.2.2.1
  let hFT_D := a_D.2.2.2.2.2.2.1
  let hc_D := a_D.2.2.2.2.2.2.2.1
  let M_V : AlgSpace.{u} := b_V.1.left
  let π_V : StackInGroupoids.Hom V_s.W.toStack (ofAlgSpace M_V) := b_V.2.1.left
  let hDM_V := b_V.2.2.2.2.1
  let hSep_V := b_V.2.2.2.2.2.1
  let hFT_V := b_V.2.2.2.2.2.2.1
  let hc_V := b_V.2.2.2.2.2.2.2.1
  obtain ⟨A, B, g, hA_int, hB_int, hg_dom, f, jA, jB, -, ⟨mod_f⟩,
    hA_aff, hA_ne, hB_aff, hB_ne, hjA, hjA_dense, hjB, hjB_dense, hgjB, hfinrank⟩ := hd
  let : AlgebraicGeometry.IsIntegral A := hA_int
  let : AlgebraicGeometry.IsIntegral B := hB_int
  let : IsDominant g := hg_dom
  let : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hjB_mono : Mono jB :=
    MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion)
      (fun _ _ f' hf' => by have := hf'; exact (inferInstance : Mono f')) hjB
  have hjA_mono : Mono jA :=
    MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion)
      (fun _ _ f' hf' => by have := hf'; exact (inferInstance : Mono f')) hjA
  -- Step 1: Set up `Ω ⊆ |V₀|`, the étale chart `p_ZV : h_{Z_V} ⟶ V_s`, and its lift `p_ZD : h_{Z_V} ⟶ D_s`.
  let q_Us : StackInGroupoids.Hom (schemeStack U_s.toScheme) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int
  let Ω : Set (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme q_Us)
  have hqUs_et : IsRepresentableWith (HoldsViaSome @Etale) q_Us :=
    isRepresentableWith_etale_ofPresheafHom_vcomp U_s.ι q_int hq_int
  have hΩ_open : IsOpen Ω := by
    have hfl : IsRepresentableWith
        (HoldsViaSome (fun {V W : Scheme.{u}} (φ : V ⟶ W) =>
          Flat φ ∧ LocallyOfFinitePresentation φ)) q_Us := by
      refine ⟨hqUs_et.1, hqUs_et.2.1, fun T t => ?_⟩
      obtain ⟨R, π', hπ'⟩ := hqUs_et.2.2 T t
      have : Etale (yoneda.preimage (π'.a ≫ R.toBase)) := hπ'
      exact ⟨R, π', inferInstance, inferInstance⟩
    change @IsOpen (StackPoints V₀.W.toStack) (StackPoints.instTopologicalSpace V₀.W.toStack)
      (Set.range (StackPoints.ofScheme q_Us))
    simpa only [Set.image_univ] using etaleAtlas_isOpenMap q_Us hfl Set.univ isOpen_univ
  obtain ⟨fNu, hfNu_cont, hfNu_mk⟩ := stackPoints_map_continuous nuL
  obtain ⟨fVsV₀, hfVsV₀_cont, hfVsV₀_mk⟩ := stackPoints_map_continuous ιVsV₀
  obtain ⟨fDsV₀, hfDsV₀_cont, hfDsV₀_mk⟩ := stackPoints_map_continuous (incDs.vcomp nuL)
  obtain ⟨fR, hfR_cont, hfR_mk⟩ := stackPoints_map_continuous rL
  have hfNu_scheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fNu (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T (t.vcomp nuL) s := by
    intro T t s
    let idObj : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    change fNu (StackPoints.ofObj ((t.app ⟨op T⟩).toFunctor.obj idObj) s) =
      StackPoints.ofObj (((t.vcomp nuL).app ⟨op T⟩).toFunctor.obj idObj) s
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine (hfNu_mk ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (a.source.X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj idObj)⟩).trans ?_
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (nuL.naturality (T.fromSpecResidueField s).op.toLoc)).app
        ((t.app ⟨op T⟩).toFunctor.obj idObj))
  have hfVsV₀_scheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V_s.W.toStack) (s : T),
      fVsV₀ (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T (t.vcomp ιVsV₀) s := by
    intro T t s
    let idObj : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    change fVsV₀ (StackPoints.ofObj ((t.app ⟨op T⟩).toFunctor.obj idObj) s) =
      StackPoints.ofObj (((t.vcomp ιVsV₀).app ⟨op T⟩).toFunctor.obj idObj) s
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine (hfVsV₀_mk ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (V_s.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj idObj)⟩).trans ?_
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (ιVsV₀.naturality (T.fromSpecResidueField s).op.toLoc)).app
        ((t.app ⟨op T⟩).toFunctor.obj idObj))
  have hfDsV₀_eq : ∀ p : dmFiniteTypeProperStacks.points D_s.W.toStack,
      fDsV₀ p = fNu (D_s.W.pointsMap p) := by
    intro p
    induction p using Quot.ind with
    | mk b =>
      refine (hfDsV₀_mk b).trans ?_
      rw [D_s.W.pointsMap_mk]
      exact (hfNu_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩).symm
  obtain ⟨ιV₀, hιV₀_emb, hιV₀_mk⟩ := V₀.W.exists_isClosedEmbedding_points
  have hιV₀_eq : ιV₀ = V₀.W.pointsMap := funext (Quot.ind hιV₀_mk)
  rw [hιV₀_eq] at hιV₀_emb
  obtain ⟨ιVs, hιVs_emb, hιVs_mk⟩ := V_s.W.exists_isClosedEmbedding_points
  have hιVs_eq : ιVs = V_s.W.pointsMap := funext (Quot.ind hιVs_mk)
  rw [hιVs_eq] at hιVs_emb
  obtain ⟨ιDs, hιDs_emb, hιDs_mk⟩ := D_s.W.exists_isClosedEmbedding_points
  have hιDs_eq : ιDs = D_s.W.pointsMap := funext (Quot.ind hιDs_mk)
  rw [hιDs_eq] at hιDs_emb
  have hfVsV₀_to_X : ∀ p : dmFiniteTypeProperStacks.points V_s.W.toStack,
      V₀.W.pointsMap (fVsV₀ p) = V_s.W.pointsMap p := by
    intro p
    induction p using Quot.ind with
    | mk b =>
      rw [hfVsV₀_mk, V₀.W.pointsMap_mk, V_s.W.pointsMap_mk]
      rfl
  have hfR_V₀ : ∀ p : dmFiniteTypeProperStacks.points D_s.W.toStack,
      fVsV₀ (fR p) = fNu (D_s.W.pointsMap p) := by
    intro p
    apply hιV₀_emb.injective
    rw [hfVsV₀_to_X]
    induction p using Quot.ind with
    | mk b =>
      rw [hfR_mk, V_s.W.pointsMap_mk, D_s.W.pointsMap_mk]
      have hnu : fNu (show dmFiniteTypeProperStacks.points a.source.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) =
          Quot.mk _ ⟨b.S, b.isSpecOfField, (nuL.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩ :=
        hfNu_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩
      rw [hnu, V₀.W.pointsMap_mk]
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (X.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
        { hom := (er_comm.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x
          inv := (er_comm.inv.as.app ⟨op b.S⟩).toNatTrans.app b.x
          hom_inv_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er_comm.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er_comm.inv_hom_id }
  -- Generic points `η_Vs` and `η_Ds`.
  obtain ⟨η_Vs, hη_Vs⟩ : ∃ η_Vs : dmFiniteTypeProperStacks.points V_s.W.toStack,
      V_s.W.pointsMap η_Vs =
        V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) :=
    hVs_gen.mem
  have hη_Vs_gen : IsGenericPoint η_Vs Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    exact hιVs_emb.isInducing.specializes_iff.mp (hη_Vs.symm ▸ hVs_gen.specializes ⟨y, rfl⟩)
  let u_tilde_s : U_tilde := (π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)
  obtain ⟨η_Ds, hη_Ds⟩ : ∃ η_Ds : dmFiniteTypeProperStacks.points D_s.W.toStack,
      D_s.W.pointsMap η_Ds =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde u_tilde_s :=
    hDs_gen.mem
  have hη_Ds_gen : IsGenericPoint η_Ds Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    exact hιDs_emb.isInducing.specializes_iff.mp (hη_Ds.symm ▸ hDs_gen.specializes ⟨y, rfl⟩)
  have hu_s_Ω : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s ∈ Ω := by
    refine ⟨⟨u_s, hu_s⟩, ?_⟩
    exact StackPoints.ofScheme_precomp q_int U_s.ι ⟨u_s, hu_s⟩
  have hη_Ds_nu : fNu (D_s.W.pointsMap η_Ds) =
      dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s := by
    rw [hη_Ds, hfNu_scheme U_tilde q_tilde u_tilde_s]
    obtain ⟨cell_c⟩ := hCart.twoCell
    have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
          (q_tilde.vcomp nuL) u_tilde_s =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
          ((HodgeAtoms.schemeStackMap π).vcomp q_int) u_tilde_s := by
      let idU : (schemeStack U_tilde).toSchPseudofunctor.obj ⟨op U_tilde⟩ := ⟨⟨𝟙 U_tilde⟩⟩
      change StackPoints.ofObj (((q_tilde.vcomp nuL).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s =
        StackPoints.ofObj ((((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (U_tilde.residueField u_tilde_s),
        ⟨U_tilde.residueField u_tilde_s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((V₀.W.toStack.toSchPseudofunctor.map (U_tilde.fromSpecResidueField u_tilde_s).op.toLoc).toFunctor.mapIso
          { hom := (cell_c.hom.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            inv := (cell_c.inv.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.inv_hom_id })
    have hπu : π u_tilde_s = u_s := by
      change (inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι ≫ π) ⟨u_s, hu_s⟩ = u_s
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      rfl
    rw [h1, HodgeAtoms.schemeStackMap_def]
    exact (pointOfScheme_vcomp_ofPresheafHom π q_int u_tilde_s).trans
      (congrArg (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int) hπu)
  have hfR_η : fR η_Ds = η_Vs := by
    apply hιVs_emb.injective
    rw [← hfVsV₀_to_X, hfR_V₀, hη_Ds_nu, hη_Vs]
  -- Pull back `V_s` along `q_Us ≫ incV₀` to get `Z_V ↪ U_s` and `p_ZV : h_{Z_V} ⟶ V_s`.
  obtain ⟨Z_V, j_Z, p_ZV, hjZ_ci, hCart_ZV⟩ :=
    closedSubstackInverseImageSchemeRep (X := X) V_s.W U_s.toScheme (q_Us.vcomp incV₀)
  have : AlgebraicGeometry.IsClosedImmersion j_Z := hjZ_ci
  have : IsLocallyNoetherian U_s.toScheme := inferInstance
  have : IsLocallyNoetherian Z_V := LocallyOfFiniteType.isLocallyNoetherian j_Z
  have hCart_ZV_V₀ : IsTwoCartesian p_ZV (HodgeAtoms.schemeStackMap j_Z) ιVsV₀ q_Us := by
    have hV₀_ff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (incV₀.app b).toFunctor.Full ∧ (incV₀.app b).toFunctor.Faithful := fun b =>
      ⟨⟨fun {x y} k => ⟨ObjectProperty.homMk k, rfl⟩⟩,
        ⟨fun {x y} k₁ k₂ h => InducedCategory.hom_ext h⟩⟩
    exact isTwoCartesian_of_comp_fullyFaithful p_ZV (HodgeAtoms.schemeStackMap j_Z) ιVsV₀ q_Us
      incV₀ hV₀_ff incVs (eqToIso hιVsV₀_comp) hCart_ZV
  have hpZV_et : IsRepresentableWith (HoldsViaSome @Etale) p_ZV :=
    isRepresentableWith_fst_of_isTwoCartesian hCart_ZV_V₀ hqUs_et
  have hpZV_red : IsReduced Z_V :=
    etaleChart_isReduced_of_integralClosedSubstack (V_s.W.toStackOver X)
      (wholeIntegralClosedSubstack X V_s)
      (fun _ _ => by
        change (ClosedSubstack.top V_s.W.toStack).objects.prop _ _
        rw [ClosedSubstack.top_objects_prop]; trivial)
      p_ZV hpZV_et
  have hpZV_open : IsOpenMap (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV) := by
    have hfl : IsRepresentableWith (HoldsViaSome (fun {U₁ U₂ : Scheme.{u}} (φ : U₁ ⟶ U₂) =>
        Flat φ ∧ LocallyOfFinitePresentation φ)) p_ZV := by
      refine ⟨hpZV_et.1, hpZV_et.2.1, fun S t => ?_⟩
      obtain ⟨Rs, πs, hπs⟩ := hpZV_et.2.2 S t
      have : Etale (yoneda.preimage (πs.a ≫ Rs.toBase)) := hπs
      exact ⟨Rs, πs, inferInstance, inferInstance⟩
    change IsOpenMap (StackPoints.ofScheme p_ZV)
    exact etaleAtlas_isOpenMap p_ZV hfl
  -- Lift `Z_V` into `D_s` via `j_Z ≫ inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι ≫ q_tilde`.
  let ι_ZV_tilde : Z_V ⟶ U_tilde := j_Z ≫ inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι
  have hι_ZV_π : ι_ZV_tilde ≫ π = j_Z ≫ U_s.ι := by
    dsimp [ι_ZV_tilde]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let q_tilde_ZV : StackInGroupoids.Hom (schemeStack Z_V) a.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)).vcomp q_tilde
  have hqZV_comm : Nonempty ((show (schemeStack Z_V).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
      q_tilde_ZV.vcomp nuL) ≅ p_ZV.vcomp ιVsV₀) := by
    obtain ⟨cell_c⟩ := hCart.twoCell
    obtain ⟨cell_z⟩ := hCart_ZV_V₀.twoCell
    have h1 : (q_tilde_ZV.vcomp nuL) =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)).vcomp (q_tilde.vcomp nuL) :=
      strongTrans_vcomp_assoc _ _ _
    have h2 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)).vcomp
          ((HodgeAtoms.schemeStackMap π).vcomp q_int) =
        (HodgeAtoms.schemeStackMap j_Z).vcomp q_Us := by
      have hL := (strongTrans_vcomp_assoc
        (HodgeAtoms.schemeStackMap ι_ZV_tilde) (HodgeAtoms.schemeStackMap π) q_int).symm
      have hR := (strongTrans_vcomp_assoc
        (HodgeAtoms.schemeStackMap j_Z) (HodgeAtoms.schemeStackMap U_s.ι) q_int).symm
      have hM : (HodgeAtoms.schemeStackMap ι_ZV_tilde).vcomp (HodgeAtoms.schemeStackMap π) =
          (HodgeAtoms.schemeStackMap j_Z).vcomp (HodgeAtoms.schemeStackMap U_s.ι) :=
        (HodgeAtoms.Stack.schemeStackMap_comp_eq ι_ZV_tilde π).symm.trans
          ((congrArg HodgeAtoms.schemeStackMap hι_ZV_π).trans
            (HodgeAtoms.Stack.schemeStackMap_comp_eq j_Z U_s.ι))
      exact (congrArg (·.vcomp ((HodgeAtoms.schemeStackMap π).vcomp q_int))
          (HodgeAtoms.schemeStackMap_def ι_ZV_tilde).symm).trans
        (hL.trans ((congrArg (·.vcomp q_int) hM).trans
          (hR.symm.trans (congrArg ((HodgeAtoms.schemeStackMap j_Z).vcomp ·)
            (congrArg (·.vcomp q_int) (HodgeAtoms.schemeStackMap_def U_s.ι))))))
    refine ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)) cell_c ≪≫
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ h2 ≪≫ cell_z.symm⟩
  obtain ⟨e_qZV⟩ := hqZV_comm
  -- Every object of `h_{Z_V}` maps into `D_s.W`.
  have hZV_in_Ds : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack Z_V).toSchPseudofunctor.obj T),
      D_s.W.objects.prop T ((q_tilde_ZV.app T).toFunctor.obj x) := by
    intro T x
    let fT : T.as.unop ⟶ Z_V := x.down.as
    let x_map : StackInGroupoids.Hom (schemeStack T.as.unop) a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fT)).vcomp q_tilde_ZV
    have hx_obj : (x_map.app T).toFunctor.obj ⟨⟨𝟙 T.as.unop⟩⟩ = (q_tilde_ZV.app T).toFunctor.obj x := by
      change (q_tilde_ZV.app T).toFunctor.obj ⟨⟨𝟙 T.as.unop ≫ fT⟩⟩ = (q_tilde_ZV.app T).toFunctor.obj x
      rw [Category.id_comp]; rfl
    rw [← hx_obj]
    apply section_case_norm_open_closedSubstack_mem X V₀ a U_int q_int hq_int U_tilde π q_tilde
      hCart U_s hIsoUs u_s hu_s V_s hVs_le hVs_gen D_s hDs_gen x_map
    · intro t
      have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T.as.unop
            (x_map.vcomp nuL) t =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T.as.unop
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ j_Z))).vcomp q_Us) t := by
        obtain ⟨cell_c⟩ := hCart.twoCell
        have hcomp_eq : x_map.vcomp nuL =
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ ι_ZV_tilde))).vcomp (q_tilde.vcomp nuL) := by
          have h1 := strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fT)) q_tilde_ZV nuL
          have h2 := congrArg (fun k => (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fT)).vcomp k)
            (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)) q_tilde nuL)
          have h3 := (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fT))
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)) (q_tilde.vcomp nuL)).symm
          have h4 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fT)).vcomp
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι_ZV_tilde)) =
              HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ ι_ZV_tilde)) :=
            (congrArg₂ Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.schemeStackMap_def fT).symm (HodgeAtoms.schemeStackMap_def ι_ZV_tilde).symm).trans
              ((HodgeAtoms.Stack.schemeStackMap_comp_eq fT ι_ZV_tilde).symm.trans
                (HodgeAtoms.schemeStackMap_def (fT ≫ ι_ZV_tilde)))
          exact h1.trans (h2.trans (h3.trans (congrArg (·.vcomp (q_tilde.vcomp nuL)) h4)))
        have hcomp_eq2 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ ι_ZV_tilde))).vcomp
              ((HodgeAtoms.schemeStackMap π).vcomp q_int) =
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ j_Z))).vcomp q_Us := by
          have hL := (strongTrans_vcomp_assoc
            (HodgeAtoms.schemeStackMap (fT ≫ ι_ZV_tilde)) (HodgeAtoms.schemeStackMap π) q_int).symm
          have hR := (strongTrans_vcomp_assoc
            (HodgeAtoms.schemeStackMap (fT ≫ j_Z)) (HodgeAtoms.schemeStackMap U_s.ι) q_int).symm
          have hM : (HodgeAtoms.schemeStackMap (fT ≫ ι_ZV_tilde)).vcomp (HodgeAtoms.schemeStackMap π) =
              (HodgeAtoms.schemeStackMap (fT ≫ j_Z)).vcomp (HodgeAtoms.schemeStackMap U_s.ι) :=
            (HodgeAtoms.Stack.schemeStackMap_comp_eq (fT ≫ ι_ZV_tilde) π).symm.trans
              ((congrArg HodgeAtoms.schemeStackMap
                ((Category.assoc fT ι_ZV_tilde π).trans
                  ((congrArg (fT ≫ ·) hι_ZV_π).trans (Category.assoc fT j_Z U_s.ι).symm))).trans
                (HodgeAtoms.Stack.schemeStackMap_comp_eq (fT ≫ j_Z) U_s.ι))
          exact (congrArg (·.vcomp ((HodgeAtoms.schemeStackMap π).vcomp q_int))
              (HodgeAtoms.schemeStackMap_def (fT ≫ ι_ZV_tilde)).symm).trans
            (hL.trans ((congrArg (·.vcomp q_int) hM).trans
              (hR.symm.trans
                (congrArg₂ Pseudofunctor.StrongTrans.vcomp
                  (HodgeAtoms.schemeStackMap_def (fT ≫ j_Z))
                  (congrArg (·.vcomp q_int) (HodgeAtoms.schemeStackMap_def U_s.ι))))))
        let e_x : (show (schemeStack T.as.unop).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
            x_map.vcomp nuL) ≅
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ j_Z))).vcomp q_Us :=
          @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp_eq ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ ι_ZV_tilde))) cell_c ≪≫
          @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp_eq2
        let idT : (schemeStack T.as.unop).toSchPseudofunctor.obj ⟨op T.as.unop⟩ := ⟨⟨𝟙 T.as.unop⟩⟩
        change StackPoints.ofObj (((x_map.vcomp nuL).app ⟨op T.as.unop⟩).toFunctor.obj idT) t =
          StackPoints.ofObj ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fT ≫ j_Z))).vcomp q_Us).app
            ⟨op T.as.unop⟩).toFunctor.obj idT) t
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (T.as.unop.residueField t),
          ⟨T.as.unop.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
          ((V₀.W.toStack.toSchPseudofunctor.map (T.as.unop.fromSpecResidueField t).op.toLoc).toFunctor.mapIso
            { hom := (e_x.hom.as.app ⟨op T.as.unop⟩).toNatTrans.app idT
              inv := (e_x.inv.as.app ⟨op T.as.unop⟩).toNatTrans.app idT
              hom_inv_id := congrArg (fun m => (m.as.app ⟨op T.as.unop⟩).toNatTrans.app idT) e_x.hom_inv_id
              inv_hom_id := congrArg (fun m => (m.as.app ⟨op T.as.unop⟩).toNatTrans.app idT) e_x.inv_hom_id })
      rw [h1, pointOfScheme_vcomp_ofPresheafHom (fT ≫ j_Z) q_Us t]
      exact ⟨(fT ≫ j_Z) t, rfl⟩
    · have hobj_nu : ((x_map.vcomp nuL).app T).toFunctor.obj ⟨⟨𝟙 T.as.unop⟩⟩ =
          ((q_tilde_ZV.vcomp nuL).app T).toFunctor.obj x := by
        change (nuL.app T).toFunctor.obj ((q_tilde_ZV.app T).toFunctor.obj ⟨⟨𝟙 T.as.unop ≫ fT⟩⟩) =
          (nuL.app T).toFunctor.obj ((q_tilde_ZV.app T).toFunctor.obj x)
        rw [Category.id_comp]; rfl
      have e_iso : (incV₀.app T).toFunctor.obj (((x_map.vcomp nuL).app T).toFunctor.obj ⟨⟨𝟙 T.as.unop⟩⟩) ≅
          (incVs.app T).toFunctor.obj ((p_ZV.app T).toFunctor.obj x) :=
        (incV₀.app T).toFunctor.mapIso (eqToIso hobj_nu ≪≫
          { hom := (e_qZV.hom.as.app T).toNatTrans.app x
            inv := (e_qZV.inv.as.app T).toNatTrans.app x
            hom_inv_id := congrArg (fun m => (m.as.app T).toNatTrans.app x) e_qZV.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app T).toNatTrans.app x) e_qZV.inv_hom_id })
      have := V_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (V_s.W.objects.prop T).prop_of_iso e_iso.symm ((p_ZV.app T).toFunctor.obj x).property
  let p_ZD : StackInGroupoids.Hom (schemeStack Z_V) D_s.W.toStack :=
    D_s.W.lift q_tilde_ZV hZV_in_Ds
  have hpZD_comp : p_ZD.vcomp incDs = q_tilde_ZV := D_s.W.lift_comp_inclusion q_tilde_ZV hZV_in_Ds
  -- Find `z_s : Z_V` mapping to `η_Vs` under `p_ZV` (and hence to `η_Ds` under `p_ZD`).
  obtain ⟨z_s, hz_s⟩ : ∃ z_s : Z_V,
      dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV z_s = η_Vs := by
    let U_s_sch : Scheme.{u} := U_s.toScheme
    let u_s_pt : U_s_sch := ⟨u_s, hu_s⟩
    let S_u := Spec (U_s_sch.residueField u_s_pt)
    let f_u : S_u ⟶ U_s_sch := U_s_sch.fromSpecResidueField u_s_pt
    have hpt_u : (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨S_u, ⟨U_s_sch.residueField u_s_pt,
          Field.toIsField (U_s_sch.residueField u_s_pt), ⟨Iso.refl _⟩⟩,
          (((q_Us.vcomp incV₀).app ⟨op S_u⟩).toFunctor.obj ⟨⟨f_u⟩⟩)⟩) =
        V_s.W.pointsMap η_Vs := by
      have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s_sch q_Us u_s_pt =
          dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s :=
        pointOfScheme_vcomp_ofPresheafHom U_s.ι q_int u_s_pt
      rw [hη_Vs, ← h1]
      change Quot.mk _ _ = V₀.W.pointsMap (StackPoints.ofObj ((q_Us.app ⟨op U_s_sch⟩).toFunctor.obj
        ⟨⟨𝟙 U_s_sch⟩⟩) u_s_pt)
      rw [StackPoints.ofObj_eq_quot_mk]
      have hpmV₀ := V₀.W.pointsMap_mk S_u
        ⟨U_s_sch.residueField u_s_pt, Field.toIsField (U_s_sch.residueField u_s_pt), ⟨Iso.refl _⟩⟩
        ((V₀.W.toStack.toSchPseudofunctor.map f_u.op.toLoc).toFunctor.obj
          ((q_Us.app ⟨op U_s_sch⟩).toFunctor.obj ⟨⟨𝟙 U_s_sch⟩⟩))
      refine (?_ : _ = _).trans hpmV₀.symm
      refine Quot.sound ⟨S_u, ⟨U_s_sch.residueField u_s_pt,
        Field.toIsField (U_s_sch.residueField u_s_pt), ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      have hnat := (Cat.Hom.toNatIso (q_Us.naturality f_u.op.toLoc)).app ⟨⟨𝟙 U_s_sch⟩⟩
      have hnat2 := (Cat.Hom.toNatIso (incV₀.naturality f_u.op.toLoc)).app
        ((q_Us.app ⟨op U_s_sch⟩).toFunctor.obj ⟨⟨𝟙 U_s_sch⟩⟩)
      have h1_eq : ((schemeStack U_s_sch).toSchPseudofunctor.map f_u.op.toLoc).toFunctor.obj
            ⟨⟨𝟙 U_s_sch⟩⟩ = ⟨⟨f_u⟩⟩ := by
        change (⟨⟨f_u ≫ 𝟙 U_s_sch⟩⟩ : (schemeStack U_s_sch).toSchPseudofunctor.obj ⟨op S_u⟩) = ⟨⟨f_u⟩⟩
        rw [Category.comp_id]
      exact (X.X.toSchPseudofunctor.map (𝟙 S_u).op.toLoc).toFunctor.mapIso
        (((incV₀.app ⟨op S_u⟩).toFunctor.mapIso ((q_Us.app ⟨op S_u⟩).toFunctor.mapIso (eqToIso h1_eq.symm) ≪≫
          hnat)) ≪≫ hnat2)
    have hmem_Vs : V_s.W.objects.prop ⟨op S_u⟩
        (((q_Us.vcomp incV₀).app ⟨op S_u⟩).toFunctor.obj ⟨⟨f_u⟩⟩) := by
      obtain ⟨b_η, hb_η⟩ := Quot.exists_rep η_Vs
      have hpm : V_s.W.pointsMap η_Vs = Quot.mk _ ⟨b_η.S, b_η.isSpecOfField, b_η.x.obj⟩ := by
        rw [← hb_η]; exact V_s.W.pointsMap_mk b_η.S b_η.isSpecOfField b_η.x
      exact ClosedSubstack.mem_of_points_eq V_s.W
        ⟨S_u, ⟨U_s_sch.residueField u_s_pt,
          Field.toIsField (U_s_sch.residueField u_s_pt), ⟨Iso.refl _⟩⟩,
          (((q_Us.vcomp incV₀).app ⟨op S_u⟩).toFunctor.obj ⟨⟨f_u⟩⟩)⟩
        ⟨b_η.S, b_η.isSpecOfField, b_η.x.obj⟩ (hpt_u.trans hpm) b_η.x.property
    obtain ⟨cell_z, hEquiv_z⟩ := hCart_ZV.exists_lift_isEquivalence
    let c_u : Limits.CategoricalPullback (incVs.app ⟨op S_u⟩).toFunctor
        ((q_Us.vcomp incV₀).app ⟨op S_u⟩).toFunctor :=
      ⟨⟨(((q_Us.vcomp incV₀).app ⟨op S_u⟩).toFunctor.obj ⟨⟨f_u⟩⟩), hmem_Vs⟩, ⟨⟨f_u⟩⟩, Iso.refl _⟩
    have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs (q_Us.vcomp incV₀) p_ZV
        (HodgeAtoms.schemeStackMap j_Z) cell_z).app ⟨op S_u⟩).toFunctor.IsEquivalence :=
      hEquiv_z (op S_u)
    let w_obj := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs (q_Us.vcomp incV₀) p_ZV
        (HodgeAtoms.schemeStackMap j_Z) cell_z).app ⟨op S_u⟩).toFunctor.objPreimage c_u
    let ew := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incVs (q_Us.vcomp incV₀) p_ZV
        (HodgeAtoms.schemeStackMap j_Z) cell_z).app ⟨op S_u⟩).toFunctor.objObjPreimageIso c_u
    let g_u : S_u ⟶ Z_V := w_obj.down.as
    have hgj : g_u ≫ j_Z = f_u := by
      have h1 := hom_eq (yoneda.obj U_s_sch) ew.hom.snd
      change pt (yoneda.obj U_s_sch)
        (((HodgeAtoms.schemeStackMap j_Z).app ⟨op S_u⟩).toFunctor.obj w_obj) = f_u at h1
      rw [HodgeAtoms.schemeStackMap_def] at h1
      exact h1
    let ptS : S_u := IsLocalRing.closedPoint (U_s_sch.residueField u_s_pt)
    refine ⟨g_u ptS, ?_⟩
    apply hιVs_emb.injective
    rw [← hfVsV₀_to_X, hfVsV₀_scheme Z_V p_ZV (g_u ptS), hη_Vs]
    have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V (p_ZV.vcomp ιVsV₀) (g_u ptS) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_Z)).vcomp q_Us) (g_u ptS) := by
      obtain ⟨cell_zv⟩ := hCart_ZV_V₀.twoCell
      let idZ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
      change StackPoints.ofObj (((p_ZV.vcomp ιVsV₀).app ⟨op Z_V⟩).toFunctor.obj idZ) (g_u ptS) =
        StackPoints.ofObj ((((HodgeAtoms.schemeStackMap j_Z).vcomp q_Us).app ⟨op Z_V⟩).toFunctor.obj idZ) (g_u ptS)
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (Z_V.residueField (g_u ptS)),
        ⟨Z_V.residueField (g_u ptS), Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((V₀.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField (g_u ptS)).op.toLoc).toFunctor.mapIso
          { hom := (cell_zv.hom.as.app ⟨op Z_V⟩).toNatTrans.app idZ
            inv := (cell_zv.inv.as.app ⟨op Z_V⟩).toNatTrans.app idZ
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) cell_zv.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) cell_zv.inv_hom_id })
    rw [h1, pointOfScheme_vcomp_ofPresheafHom j_Z q_Us (g_u ptS)]
    have hju : j_Z (g_u ptS) = u_s_pt := by
      change (g_u ≫ j_Z) ptS = u_s_pt
      rw [hgj]
      exact Scheme.fromSpecResidueField_apply u_s_pt ptS
    rw [hju]
    exact congrArg V₀.W.pointsMap (pointOfScheme_vcomp_ofPresheafHom U_s.ι q_int u_s_pt)
  -- Check `pointOfScheme D_s Z_V p_ZD z_s = η_Ds` and `pointOfScheme D_s Z_V p_ZD` is continuous.
  have hpZD_to_V₀ : ∀ z : Z_V,
      fNu (D_s.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD z)) =
        fVsV₀ (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV z) := by
    intro z
    rw [show D_s.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD z) =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X Z_V (p_ZD.vcomp incDs) z from
        ClosedSubstack.pointsMap_ofScheme a.source D_s.W Z_V p_ZD z,
      hpZD_comp, hfNu_scheme Z_V q_tilde_ZV z, hfVsV₀_scheme Z_V p_ZV z]
    let idZ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
    change StackPoints.ofObj (((q_tilde_ZV.vcomp nuL).app ⟨op Z_V⟩).toFunctor.obj idZ) z =
      StackPoints.ofObj (((p_ZV.vcomp ιVsV₀).app ⟨op Z_V⟩).toFunctor.obj idZ) z
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (Z_V.residueField z),
      ⟨Z_V.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((V₀.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
        { hom := (e_qZV.hom.as.app ⟨op Z_V⟩).toNatTrans.app idZ
          inv := (e_qZV.inv.as.app ⟨op Z_V⟩).toNatTrans.app idZ
          hom_inv_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) e_qZV.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) e_qZV.inv_hom_id })
  have hpZV_in_Ω : ∀ z : Z_V,
      fVsV₀ (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV z) ∈ Ω := by
    intro z
    rw [hfVsV₀_scheme Z_V p_ZV z]
    obtain ⟨cell_zv⟩ := hCart_ZV_V₀.twoCell
    have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V (p_ZV.vcomp ιVsV₀) z =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack Z_V
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_Z)).vcomp q_Us) z := by
      let idZ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
      change StackPoints.ofObj (((p_ZV.vcomp ιVsV₀).app ⟨op Z_V⟩).toFunctor.obj idZ) z =
        StackPoints.ofObj ((((HodgeAtoms.schemeStackMap j_Z).vcomp q_Us).app ⟨op Z_V⟩).toFunctor.obj idZ) z
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (Z_V.residueField z),
        ⟨Z_V.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((V₀.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
          { hom := (cell_zv.hom.as.app ⟨op Z_V⟩).toNatTrans.app idZ
            inv := (cell_zv.inv.as.app ⟨op Z_V⟩).toNatTrans.app idZ
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) cell_zv.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op Z_V⟩).toNatTrans.app idZ) cell_zv.inv_hom_id })
    rw [h1, pointOfScheme_vcomp_ofPresheafHom j_Z q_Us z]
    exact ⟨j_Z z, rfl⟩
  have hpZD_zs : dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD z_s = η_Ds := by
    apply hιDs_emb.injective
    apply section_case_norm_open_points_inj X V₀ a U_int q_int hq_int U_tilde π q_tilde
      hCart U_s hIsoUs fNu hfNu_scheme
    · rw [hpZD_to_V₀ z_s, hz_s, hη_Ds_nu]
      apply hιV₀_emb.injective
      rw [hfVsV₀_to_X, hη_Vs]
    · rw [hη_Ds_nu]; exact hu_s_Ω
  have hpZD_cont : Continuous (dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Z_V)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack Z_V)
    obtain ⟨fp, hfp_cont, hfp_eq⟩ := stackPoints_map_continuous p_ZD
    let idZ : StackInGroupoids.Hom (schemeStack Z_V) (schemeStack Z_V) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Z_V))
    let atlasZ : SmoothAtlas (schemeStack Z_V).toSchPseudofunctor :=
      ⟨Z_V, idZ,
        schemeMap_isRepresentableWith (P := @Smooth) (𝟙 Z_V) inferInstance,
        schemeMap_isRepresentableWith (P := @Surjective) (𝟙 Z_V) inferInstance⟩
    have heq : (fun w : Z_V => fp (StackPoints.ofScheme atlasZ.map w)) =
        dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD := by
      funext w
      let idZObj : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
      change fp (StackPoints.ofObj ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj) w) =
        StackPoints.ofObj ((p_ZD.app ⟨op Z_V⟩).toFunctor.obj idZObj) w
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine (hfp_eq ⟨Spec (Z_V.residueField w),
        ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ((schemeStack Z_V).toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)⟩).trans ?_
      refine Quot.sound ⟨Spec (Z_V.residueField w),
        ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      have hid_eq : (idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj = idZObj := by
        change (⟨⟨𝟙 Z_V ≫ 𝟙 Z_V⟩⟩ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩) = idZObj
        rw [Category.id_comp]
      exact (D_s.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        (((Cat.Hom.toNatIso (p_ZD.naturality (Z_V.fromSpecResidueField w).op.toLoc)).app
          ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)) ≪≫
          (D_s.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
            ((p_ZD.app ⟨op Z_V⟩).toFunctor.mapIso (eqToIso hid_eq)))
    rw [← heq]
    exact hfp_cont.comp (points_atlas_and_space_agreement.2 atlasZ).1
  have hpZV_cont : Continuous (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Z_V)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack Z_V)
    obtain ⟨fp, hfp_cont, hfp_eq⟩ := stackPoints_map_continuous p_ZV
    let idZ : StackInGroupoids.Hom (schemeStack Z_V) (schemeStack Z_V) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Z_V))
    let atlasZ : SmoothAtlas (schemeStack Z_V).toSchPseudofunctor :=
      ⟨Z_V, idZ,
        schemeMap_isRepresentableWith (P := @Smooth) (𝟙 Z_V) inferInstance,
        schemeMap_isRepresentableWith (P := @Surjective) (𝟙 Z_V) inferInstance⟩
    have heq : (fun w : Z_V => fp (StackPoints.ofScheme atlasZ.map w)) =
        dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV := by
      funext w
      let idZObj : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩ := ⟨⟨𝟙 Z_V⟩⟩
      change fp (StackPoints.ofObj ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj) w) =
        StackPoints.ofObj ((p_ZV.app ⟨op Z_V⟩).toFunctor.obj idZObj) w
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine (hfp_eq ⟨Spec (Z_V.residueField w),
        ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ((schemeStack Z_V).toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)⟩).trans ?_
      refine Quot.sound ⟨Spec (Z_V.residueField w),
        ⟨Z_V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      have hid_eq : (idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj = idZObj := by
        change (⟨⟨𝟙 Z_V ≫ 𝟙 Z_V⟩⟩ : (schemeStack Z_V).toSchPseudofunctor.obj ⟨op Z_V⟩) = idZObj
        rw [Category.id_comp]
      exact (V_s.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        (((Cat.Hom.toNatIso (p_ZV.naturality (Z_V.fromSpecResidueField w).op.toLoc)).app
          ((idZ.app ⟨op Z_V⟩).toFunctor.obj idZObj)) ≪≫
          (V_s.W.toStack.toSchPseudofunctor.map (Z_V.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
            ((p_ZV.app ⟨op Z_V⟩).toFunctor.mapIso (eqToIso hid_eq)))
    rw [← heq]
    exact hfp_cont.comp (points_atlas_and_space_agreement.2 atlasZ).1
  -- Step 2: Obtain the function-field equivalence `e_B : B.functionField ≃ rationalSection V_s 𝒪_{V_s}`.
  obtain ⟨e_B, he_B, -⟩ :=
    coarsePair_allRegularGerms X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B
      ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense
  -- Helper: any `c : yoneda.obj T ⟶ M.obj` whose points land in `Set.range (Points.map jU)`
  -- factors through the representable open immersion `jU : yoneda.obj U ⟶ M.obj`.
  have hFactorOpen : ∀ {M : SchemePresheaf.{u}} {U : Scheme.{u}}
      (jU : yoneda.obj U ⟶ M) (hjU : (@IsOpenImmersion).presheaf jU)
      {T : Scheme.{u}} (c : yoneda.obj T ⟶ M),
      (∀ t : T, Points.map c (schemePoint T t) ∈ Set.range (Points.map jU)) →
      ∃ u : T ⟶ U, yoneda.map u ≫ jU = c := by
    intro M U jU hjU T c hpts
    have hFieldSub : ∀ {S : Scheme.{u}} (hS : IsSpecOfField S), Nonempty S := by
      intro S hS
      obtain ⟨L, hL, ⟨e⟩⟩ := hS
      let : Field L := hL.toField
      exact ⟨e.inv (IsLocalRing.closedPoint L)⟩
    have hrange : Set.range (𝟙 T) ⊆ Set.range (hjU.rep.snd c) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨q, hq⟩ := hpts y
      revert hq
      refine Points.ind ?_ q
      intro a_pt hq
      let xy : Spec (T.residueField y) ⟶ T := T.fromSpecResidueField y
      obtain ⟨L, hL, iL, kL, he⟩ :=
        (points_mk_eq_iff (X := M)
          (a := ⟨a_pt.S, a_pt.isSpecOfField, jU.app _ a_pt.x⟩)
          (b := ⟨Spec (T.residueField y),
            ⟨T.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, c.app _ xy⟩)).1
          (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
      have hEq : jU.app (op L) (iL ≫ a_pt.x) = c.app (op L) (kL ≫ xy) := by
        calc jU.app (op L) (iL ≫ a_pt.x)
            = jU.app (op L) ((yoneda.obj U).map iL.op a_pt.x) := by simp
          _ = M.map iL.op (jU.app (op a_pt.S) a_pt.x) := by simpa using (jU.naturality_apply iL.op a_pt.x)
          _ = M.map kL.op (c.app _ xy) := he
          _ = c.app (op L) ((yoneda.obj T).map kL.op xy) := by simpa using (c.naturality_apply kL.op xy).symm
          _ = c.app (op L) (kL ≫ xy) := by simp
      have hnat : yoneda.map (iL ≫ a_pt.x) ≫ jU = yoneda.map (kL ≫ xy) ≫ c := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hjU.rep.pullback c := hjU.rep.lift' (iL ≫ a_pt.x) (kL ≫ xy) hnat
      let pL : L := Classical.choice (hFieldSub hL)
      refine ⟨ℓ pL, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hjU.rep.snd c),
        hjU.rep.lift'_snd (iL ≫ a_pt.x) (kL ≫ xy) hnat, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (kL pL)
    let : IsOpenImmersion (hjU.rep.snd c) := hjU.property_snd c
    let l := IsOpenImmersion.lift (hjU.rep.snd c) (𝟙 T) hrange
    have hl : l ≫ hjU.rep.snd c = 𝟙 T := IsOpenImmersion.lift_fac _ _ _
    refine ⟨l ≫ hjU.rep.fst' c, ?_⟩
    rw [Functor.map_comp, Category.assoc, hjU.rep.map_fst', hjU.rep.w,
      ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
  -- Helper: coarse point map of `t.vcomp πM` agrees with `Points.map (homOfStrongTrans (t.vcomp πM))`.
  have hCoarsePt : ∀ {W : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
      (πM : W.toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M))
      (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W) (s : T),
      Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M) (t.vcomp πM)) (schemePoint T s) =
        coarseOpenPointMap πM (dmFiniteTypeProperStacks.pointOfScheme W T t s) := by
    intro W M πM T t s
    let R := Spec (T.residueField s)
    let f_s : R ⟶ T := T.fromSpecResidueField s
    change Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M) (t.vcomp πM))
        (Points.mk ⟨R, ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, f_s⟩) =
      coarseOpenPointMap πM (StackPoints.ofObj ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) s)
    rw [Points.map_mk, StackPoints.ofObj_eq_quot_mk]
    change Points.mk _ = Points.mk _
    apply Points.sound
    refine ⟨R, ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 R, 𝟙 R, ?_⟩
    have hnat1 := (Cat.Hom.toNatIso (t.naturality f_s.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    have hcomp_id : ((schemeStack T).toSchPseudofunctor.map f_s.op.toLoc).toFunctor.obj
          ⟨⟨𝟙 T⟩⟩ = (⟨⟨f_s⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op R⟩) := by
      change (⟨⟨f_s ≫ 𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op R⟩) = ⟨⟨f_s⟩⟩
      rw [Category.comp_id]
    have hIsoW : ((t.app ⟨op R⟩).toFunctor.obj ⟨⟨f_s⟩⟩) ≅
        (W.toSchPseudofunctor.map f_s.op.toLoc).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
      (t.app ⟨op R⟩).toFunctor.mapIso (eqToIso hcomp_id.symm) ≪≫ hnat1
    have hEqM : pt M (((t.vcomp πM).app ⟨op R⟩).toFunctor.obj ⟨⟨f_s⟩⟩) =
        pt M ((πM.app ⟨op R⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map f_s.op.toLoc).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) :=
      hom_eq M ((πM.app ⟨op R⟩).toFunctor.map hIsoW.hom)
    change M.map (𝟙 R).op (pt M (((t.vcomp πM).app ⟨op R⟩).toFunctor.obj ⟨⟨f_s⟩⟩)) =
      M.map (𝟙 R).op (pt M ((πM.app ⟨op R⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map f_s.op.toLoc).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))))
    rw [hEqM]
  -- Helper: show `Function.Surjective (Scheme.Hom.functionFieldMap g).hom`.
  have hSurj_g : Function.Surjective (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom := by
    intro x
    obtain ⟨U_A, i_A, hi_A, s_A, hx_eq⟩ :=
      coarsePair_allRegularGerms_exists_germRepr (V := A) ⟨hA_aff, hA_ne, hA_int⟩ x
    let : IsOpenImmersion i_A := hi_A
    let : Nonempty U_A.1 := U_A.2.2
    let : Nonempty i_A.opensRange :=
      Nonempty.map (fun t : U_A.1 =>
        (⟨i_A t, Scheme.Hom.mem_opensRange.mpr ⟨t, rfl⟩⟩ : i_A.opensRange)) U_A.2.2
    let jUA : yoneda.obj U_A.1 ⟶ M_D.obj := yoneda.map i_A ≫ jA
    have hjUA : (@IsOpenImmersion).presheaf jUA :=
      MorphismProperty.comp_mem _ _ _
        (MorphismProperty.relative_map_iff.mpr inferInstance) hjA
    have hjUA_mono : Mono jUA :=
      MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion)
        (fun _ _ f' hf' => by have := hf'; exact (inferInstance : Mono f')) hjUA
    have hOA_od := coarsePairPointPreimage_open_dense a.source D_s M_D hDM_D hSep_D hFT_D π_D hc_D
      A ⟨hA_aff, hA_ne, hA_int⟩ jA hjA hjA_dense U_A i_A
    let U_D : Set (dmFiniteTypeProperStacks.points D_s.W.toStack) :=
      coarseOpenPointPreimage (M := M_D.obj) π_D jUA
    have hηDs_in_UD : η_Ds ∈ U_D := by
      obtain ⟨p0, hp0⟩ := hOA_od.2.nonempty
      exact (hη_Ds_gen.specializes trivial).mem_open hOA_od.1 hp0
    let W_V : Set (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
      dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV ''
        (dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD ⁻¹' U_D)
    have hWV_open : IsOpen W_V := hpZV_open _ (hOA_od.1.preimage hpZD_cont)
    have hWV_ne : W_V.Nonempty := ⟨η_Vs, z_s, by show _ ∈ U_D; rwa [hpZD_zs], hz_s⟩
    have hWV_dense : Dense W_V := hWV_open.dense hWV_ne
    let WV_sub : {s : Set (dmFiniteTypeProperStacks.points V_s.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack) s} :=
      ⟨W_V, hWV_open, hWV_dense⟩
    let : Category (denseOpenEtaleSubcategory V_s.W.toStack WV_sub) :=
      ObjectProperty.FullSubcategory.category _
    -- Every `p ∈ W_V` has `fVsV₀ p ∈ Ω`, and any `q ∈ |D_s|` with `fNu (D_s.W.pointsMap q) = fVsV₀ p` lies in `U_D`.
    have hWV_Ω : ∀ p ∈ W_V, fVsV₀ p ∈ Ω := by
      rintro p ⟨z, -, rfl⟩
      exact hpZV_in_Ω z
    have hWV_UD : ∀ (p : dmFiniteTypeProperStacks.points V_s.W.toStack), p ∈ W_V →
        ∀ (q : dmFiniteTypeProperStacks.points D_s.W.toStack),
          fNu (D_s.W.pointsMap q) = fVsV₀ p → q ∈ U_D := by
      rintro p ⟨z, hzUD, rfl⟩ q hq
      have hq_eq : q = dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack Z_V p_ZD z := by
        apply hιDs_emb.injective
        apply section_case_norm_open_points_inj X V₀ a U_int q_int hq_int U_tilde π q_tilde
          hCart U_s hIsoUs fNu hfNu_scheme
        · exact hq.trans (hpZD_to_V₀ z).symm
        · rw [hpZD_to_V₀ z]; exact hpZV_in_Ω z
      rwa [hq_eq]
    -- Helper: lift any `y : h_T ⟶ V_s` whose points land in `W_V` to `x_D : h_T ⟶ D_s` and `u : T ⟶ U_A.1`.
    have hLiftScheme : ∀ (T : Scheme.{u})
        (y : StackInGroupoids.Hom (schemeStack T) V_s.W.toStack),
        (∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T y t ∈ W_V) →
        ∃ (x_D : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack) (u : T ⟶ U_A.1),
          Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
              (x_D.vcomp incDs).vcomp nuL) ≅ y.vcomp ιVsV₀) ∧
          yoneda.map u ≫ jUA =
            homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D) := by
      intro T y hyW
      have hy_in : ∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T (y.vcomp ιVsV₀) t ∈ Ω := by
        intro t
        rw [← hfVsV₀_scheme T y t]
        exact hWV_Ω _ (hyW t)
      obtain ⟨x_a, ⟨ex_a⟩⟩ := (section_case_norm_open_unique_lift X V₀ a U_int q_int hq_int
        U_tilde π q_tilde hCart U_s hIsoUs (y.vcomp ιVsV₀) hy_in).1
      have hx_Ds : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (v : (schemeStack T).toSchPseudofunctor.obj S),
          D_s.W.objects.prop S ((x_a.app S).toFunctor.obj v) := by
        intro S v
        let φ : S.as.unop ⟶ T := v.down.as
        let xφ : StackInGroupoids.Hom (schemeStack S.as.unop) a.source.X :=
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).vcomp x_a
        have hxφ_obj : (xφ.app S).toFunctor.obj ⟨⟨𝟙 S.as.unop⟩⟩ = (x_a.app S).toFunctor.obj v := by
          change (x_a.app S).toFunctor.obj ⟨⟨𝟙 S.as.unop ≫ φ⟩⟩ = (x_a.app S).toFunctor.obj v
          rw [Category.id_comp]; rfl
        rw [← hxφ_obj]
        apply section_case_norm_open_closedSubstack_mem X V₀ a U_int q_int hq_int U_tilde π q_tilde
          hCart U_s hIsoUs u_s hu_s V_s hVs_le hVs_gen D_s hDs_gen xφ
        · intro s
          have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S.as.unop (xφ.vcomp nuL) s =
              dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S.as.unop
                ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).vcomp (y.vcomp ιVsV₀)) s := by
            let exφ : (show (schemeStack S.as.unop).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
                xφ.vcomp nuL) ≅
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).vcomp (y.vcomp ιVsV₀) :=
              @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc _ _ _) ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)) ex_a
            let idS : (schemeStack S.as.unop).toSchPseudofunctor.obj ⟨op S.as.unop⟩ := ⟨⟨𝟙 S.as.unop⟩⟩
            change StackPoints.ofObj (((xφ.vcomp nuL).app ⟨op S.as.unop⟩).toFunctor.obj idS) s =
              StackPoints.ofObj ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).vcomp (y.vcomp ιVsV₀)).app
                ⟨op S.as.unop⟩).toFunctor.obj idS) s
            rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
            refine Quot.sound ⟨Spec (S.as.unop.residueField s),
              ⟨S.as.unop.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
              ((V₀.W.toStack.toSchPseudofunctor.map (S.as.unop.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
                { hom := (exφ.hom.as.app ⟨op S.as.unop⟩).toNatTrans.app idS
                  inv := (exφ.inv.as.app ⟨op S.as.unop⟩).toNatTrans.app idS
                  hom_inv_id := congrArg (fun m => (m.as.app ⟨op S.as.unop⟩).toNatTrans.app idS) exφ.hom_inv_id
                  inv_hom_id := congrArg (fun m => (m.as.app ⟨op S.as.unop⟩).toNatTrans.app idS) exφ.inv_hom_id })
          rw [h1, pointOfScheme_vcomp_ofPresheafHom φ (y.vcomp ιVsV₀) s]
          exact hy_in (φ s)
        · have hobj : (((xφ.vcomp (nuL.vcomp incV₀)).app S).toFunctor.obj ⟨⟨𝟙 S.as.unop⟩⟩) =
              (incV₀.app S).toFunctor.obj (((x_a.vcomp nuL).app S).toFunctor.obj v) := by
            change (incV₀.app S).toFunctor.obj ((nuL.app S).toFunctor.obj ((x_a.app S).toFunctor.obj ⟨⟨𝟙 S.as.unop ≫ φ⟩⟩)) =
              (incV₀.app S).toFunctor.obj ((nuL.app S).toFunctor.obj ((x_a.app S).toFunctor.obj v))
            rw [Category.id_comp]; rfl
          have e_iso : (incV₀.app S).toFunctor.obj (((x_a.vcomp nuL).app S).toFunctor.obj v) ≅
              (incVs.app S).toFunctor.obj ((y.app S).toFunctor.obj v) :=
            (incV₀.app S).toFunctor.mapIso
              { hom := (ex_a.hom.as.app S).toNatTrans.app v
                inv := (ex_a.inv.as.app S).toNatTrans.app v
                hom_inv_id := congrArg (fun m => (m.as.app S).toNatTrans.app v) ex_a.hom_inv_id
                inv_hom_id := congrArg (fun m => (m.as.app S).toNatTrans.app v) ex_a.inv_hom_id }
          have := V_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms S
          exact (V_s.W.objects.prop S).prop_of_iso (eqToIso hobj ≪≫ e_iso).symm ((y.app S).toFunctor.obj v).property
      let x_D : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack := D_s.W.lift x_a hx_Ds
      have hxD_comp : x_D.vcomp incDs = x_a := D_s.W.lift_comp_inclusion x_a hx_Ds
      have hxD_pts : ∀ t : T,
          Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D))
            (schemePoint T t) ∈ Set.range (Points.map jUA) := by
        intro t
        have hq_in : dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack T x_D t ∈ U_D := by
          apply hWV_UD (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T y t) (hyW t)
          rw [show D_s.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack T x_D t) =
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T (x_D.vcomp incDs) t from
              ClosedSubstack.pointsMap_ofScheme a.source D_s.W T x_D t,
            hxD_comp, hfNu_scheme T x_a t, hfVsV₀_scheme T y t]
          let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
          change StackPoints.ofObj (((x_a.vcomp nuL).app ⟨op T⟩).toFunctor.obj idT) t =
            StackPoints.ofObj (((y.vcomp ιVsV₀).app ⟨op T⟩).toFunctor.obj idT) t
          rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
          refine Quot.sound ⟨Spec (T.residueField t),
            ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
            ((V₀.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso
              { hom := (ex_a.hom.as.app ⟨op T⟩).toNatTrans.app idT
                inv := (ex_a.inv.as.app ⟨op T⟩).toNatTrans.app idT
                hom_inv_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app idT) ex_a.hom_inv_id
                inv_hom_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app idT) ex_a.inv_hom_id })
        rw [hCoarsePt π_D T x_D t]
        exact hq_in
      obtain ⟨u, hu⟩ := hFactorOpen jUA hjUA
        (homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D)) hxD_pts
      exact ⟨x_D, u, ⟨eqToIso (congrArg (·.vcomp nuL) hxD_comp) ≪≫ ex_a⟩, hu⟩
    -- Uniqueness of the `u : T ⟶ U_A.1` for any `x_D` lifting `y`.
    have hLiftUnique : ∀ {T : Scheme.{u}}
        (y : StackInGroupoids.Hom (schemeStack T) V_s.W.toStack)
        (hyW : ∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T y t ∈ W_V)
        (x₁ x₂ : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack)
        (e₁ : (show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
            (x₁.vcomp incDs).vcomp nuL) ≅ y.vcomp ιVsV₀)
        (e₂ : (show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
            (x₂.vcomp incDs).vcomp nuL) ≅ y.vcomp ιVsV₀),
        homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x₁.vcomp π_D) =
          homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x₂.vcomp π_D) := by
      intro T y hyW x₁ x₂ e₁ e₂
      ext S φ
      let S' : Scheme.{u} := S.unop
      let φ' : S' ⟶ T := φ
      let yφ : StackInGroupoids.Hom (schemeStack S') V₀.W.toStack :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ')).vcomp (y.vcomp ιVsV₀)
      have hyφ_in : ∀ s : S', dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S' yφ s ∈ Ω := by
        intro s
        rw [pointOfScheme_vcomp_ofPresheafHom φ' (y.vcomp ιVsV₀) s, ← hfVsV₀_scheme T y (φ' s)]
        exact hWV_Ω _ (hyW (φ' s))
      let o₁ : a.source.X.toSchPseudofunctor.obj ⟨S⟩ := (incDs.app ⟨S⟩).toFunctor.obj ((x₁.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩)
      let o₂ : a.source.X.toSchPseudofunctor.obj ⟨S⟩ := (incDs.app ⟨S⟩).toFunctor.obj ((x₂.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩)
      have hφ_id : ((yφ.app ⟨S⟩).toFunctor.obj ⟨⟨𝟙 S'⟩⟩) = ((y.vcomp ιVsV₀).app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩ := by
        change ((y.vcomp ιVsV₀).app ⟨S⟩).toFunctor.obj ⟨⟨𝟙 S' ≫ φ⟩⟩ = _
        rw [Category.id_comp]
      let he₁ : (nuL.app ⟨S⟩).toFunctor.obj o₁ ≅ ((y.vcomp ιVsV₀).app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩ :=
        { hom := (e₁.hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩
          inv := (e₁.inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩
          hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩) e₁.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩) e₁.inv_hom_id }
      let he₂ : (nuL.app ⟨S⟩).toFunctor.obj o₂ ≅ ((y.vcomp ιVsV₀).app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩ :=
        { hom := (e₂.hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩
          inv := (e₂.inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩
          hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩) e₂.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ⟩⟩) e₂.inv_hom_id }
      obtain ⟨α, -, -⟩ := (section_case_norm_open_unique_lift X V₀ a U_int q_int hq_int
        U_tilde π q_tilde hCart U_s hIsoUs yφ hyφ_in).2 o₁ o₂
        (he₂ ≪≫ eqToIso hφ_id.symm) (he₁ ≪≫ he₂.symm)
      let αD : ((x₁.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩) ≅ ((x₂.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩) :=
        { hom := ObjectProperty.homMk α.hom
          inv := ObjectProperty.homMk α.inv
          hom_inv_id := InducedCategory.hom_ext α.hom_inv_id
          inv_hom_id := InducedCategory.hom_ext α.inv_hom_id }
      exact hom_eq M_D.obj ((π_D.app ⟨S⟩).toFunctor.map αD.hom)
    -- Step 3: Build the natural presheaf morphism `lift U : U.1.V.obj ⟶ yoneda.obj U_A.1` for each `U` over `W_V`.
    have hLiftObj : ∀ (U : denseOpenEtaleSubcategory V_s.W.toStack WV_sub),
        ∃ L : U.1.V.obj ⟶ yoneda.obj U_A.1,
          ∀ (T : Scheme.{u}) (g_T : yoneda.obj T ⟶ U.1.V.obj)
            (x_D : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack),
            Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
                (x_D.vcomp incDs).vcomp nuL) ≅
              ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v).vcomp ιVsV₀) →
            g_T ≫ L ≫ jUA = homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D) := by
      intro U
      have hU_W : ∀ (T : Scheme.{u}) (g_T : yoneda.obj T ⟶ U.1.V.obj) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T
            ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v) t ∈ W_V := by
        intro T g_T t
        exact U.2 T ⟨g_T⟩ t
      let app_u : ∀ (T : Scheme.{u}ᵒᵖ), U.1.V.obj.obj T → (T.unop ⟶ U_A.1) := fun T t =>
        Classical.choose (Classical.choose_spec
          (hLiftScheme T.unop ((HodgeAtoms.Stack.ofPresheafHom (yonedaEquiv.symm t)).vcomp U.1.v)
            (hU_W T.unop (yonedaEquiv.symm t))))
      have happ_spec : ∀ (T : Scheme.{u}) (g_T : yoneda.obj T ⟶ U.1.V.obj)
          (x_D : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack),
          Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
              (x_D.vcomp incDs).vcomp nuL) ≅
            ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v).vcomp ιVsV₀) →
          yoneda.map (app_u (op T) (yonedaEquiv g_T)) ≫ jUA =
            homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D) := by
        intro T g_T x_D ⟨exD⟩
        let y_T := (HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v
        have hspec := Classical.choose_spec (Classical.choose_spec
          (hLiftScheme T y_T (hU_W T g_T)))
        obtain ⟨⟨ex₀⟩, hu₀⟩ := hspec
        have hEq_u : app_u (op T) (yonedaEquiv g_T) =
            Classical.choose (Classical.choose_spec (hLiftScheme T y_T (hU_W T g_T))) := by
          dsimp only [app_u, y_T]
          rw [Equiv.symm_apply_apply]
        rw [hEq_u, hu₀]
        exact hLiftUnique y_T (hU_W T g_T) _ x_D ex₀ exD
      let L : U.1.V.obj ⟶ yoneda.obj U_A.1 :=
        { app := fun T => TypeCat.ofHom (app_u T)
          naturality := by
            intro T₁ T₂ φ
            ext t
            let g₁ : yoneda.obj T₁.unop ⟶ U.1.V.obj := yonedaEquiv.symm t
            let g₂ : yoneda.obj T₂.unop ⟶ U.1.V.obj := yoneda.map φ.unop ≫ g₁
            have ht₂ : U.1.V.obj.map φ t = yonedaEquiv g₂ := by
              have hgt : t = yonedaEquiv g₁ := (Equiv.apply_symm_apply yonedaEquiv t).symm
              rw [hgt]
              change U.1.V.obj.map φ (yonedaEquiv g₁) = yonedaEquiv (yoneda.map φ.unop ≫ g₁)
              rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
              simp only [yonedaEquiv_apply]
              exact (g₁.naturality_apply φ (𝟙 T₁.unop)).symm.trans (by
                change g₁.app T₂ (φ.unop ≫ 𝟙 T₁.unop) = g₁.app T₂ φ.unop
                rw [Category.comp_id])
            obtain ⟨x₁, u₁, ⟨ex₁⟩, hu₁⟩ :=
              hLiftScheme T₁.unop ((HodgeAtoms.Stack.ofPresheafHom g₁).vcomp U.1.v) (hU_W T₁.unop g₁)
            let x₂ : StackInGroupoids.Hom (schemeStack T₂.unop) D_s.W.toStack :=
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)).vcomp x₁
            have hx₂_comm : Nonempty ((show (schemeStack T₂.unop).toSchPseudofunctor ⟶
                  V₀.W.toStack.toSchPseudofunctor from (x₂.vcomp incDs).vcomp nuL) ≅
                ((HodgeAtoms.Stack.ofPresheafHom g₂).vcomp U.1.v).vcomp ιVsV₀) := by
              have hL1 : (x₂.vcomp incDs).vcomp nuL =
                  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)).vcomp ((x₁.vcomp incDs).vcomp nuL) :=
                (congrArg (·.vcomp nuL)
                  (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)) x₁ incDs)).trans
                  (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)) (x₁.vcomp incDs) nuL)
              have hR1 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)).vcomp
                    (((HodgeAtoms.Stack.ofPresheafHom g₁).vcomp U.1.v).vcomp ιVsV₀) =
                  ((HodgeAtoms.Stack.ofPresheafHom g₂).vcomp U.1.v).vcomp ιVsV₀ :=
                ((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop))
                    ((HodgeAtoms.Stack.ofPresheafHom g₁).vcomp U.1.v) ιVsV₀).symm).trans
                  (congrArg (·.vcomp ιVsV₀)
                    (((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop))
                        (HodgeAtoms.Stack.ofPresheafHom g₁) U.1.v).symm).trans
                      (congrArg (·.vcomp U.1.v)
                        (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj T₂.unop)
                          (B := AlgSpace.ofScheme.obj T₁.unop) (C := U.1.V) (yoneda.map φ.unop) g₁).symm)))
              exact ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hL1 ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ.unop)) ex₁ ≪≫
                @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hR1⟩
            have h1 := happ_spec T₁.unop g₁ x₁ ⟨ex₁⟩
            have h2 := happ_spec T₂.unop g₂ x₂ hx₂_comm
            have hφ_eq : yoneda.map (φ.unop ≫ app_u T₁ t) ≫ jUA =
                yoneda.map (app_u T₂ (U.1.V.obj.map φ t)) ≫ jUA := by
              have hg1t : yonedaEquiv g₁ = t := Equiv.apply_symm_apply _ _
              have hL2 : yoneda.map (φ.unop ≫ app_u T₁ t) ≫ jUA =
                  yoneda.map φ.unop ≫ homOfStrongTrans (X := yoneda.obj T₁.unop) (Y := M_D.obj) (x₁.vcomp π_D) := by
                rw [Functor.map_comp, Category.assoc, ← hg1t, h1]
              have hR2 : yoneda.map (app_u T₂ (U.1.V.obj.map φ t)) ≫ jUA =
                  homOfStrongTrans (X := yoneda.obj T₂.unop) (Y := M_D.obj) (x₂.vcomp π_D) := by
                rw [ht₂, h2]
              rw [hL2, hR2]
              ext S ψ
              change pt M_D.obj (((x₁.vcomp π_D).app ⟨S⟩).toFunctor.obj ⟨⟨ψ ≫ φ.unop⟩⟩) =
                pt M_D.obj (((x₂.vcomp π_D).app ⟨S⟩).toFunctor.obj ⟨⟨ψ⟩⟩)
              rfl
            exact (yoneda.map_injective ((cancel_mono jUA).mp hφ_eq)).symm }
      refine ⟨L, fun T g_T x_D hxD => ?_⟩
      have h1 : g_T ≫ L = yoneda.map (app_u (op T) (yonedaEquiv g_T)) := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        rfl
      rw [← Category.assoc, h1]
      exact happ_spec T g_T x_D hxD
    let liftA : ∀ U : denseOpenEtaleSubcategory V_s.W.toStack WV_sub,
        U.1.V.obj ⟶ yoneda.obj U_A.1 := fun U => Classical.choose (hLiftObj U)
    have hliftA_spec : ∀ (U : denseOpenEtaleSubcategory V_s.W.toStack WV_sub)
        (T : Scheme.{u}) (g_T : yoneda.obj T ⟶ U.1.V.obj)
        (x_D : StackInGroupoids.Hom (schemeStack T) D_s.W.toStack),
        Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
            (x_D.vcomp incDs).vcomp nuL) ≅
          ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v).vcomp ιVsV₀) →
        g_T ≫ liftA U ≫ jUA =
          homOfStrongTrans (X := yoneda.obj T) (Y := M_D.obj) (x_D.vcomp π_D) :=
      fun U => Classical.choose_spec (hLiftObj U)
    have hliftA_nat : ∀ {U U' : denseOpenEtaleSubcategory V_s.W.toStack WV_sub} (m : U ⟶ U'),
        (EtaleSiteHom.φ m.hom).hom ≫ liftA U' = liftA U := by
      intro U U' m
      apply (cancel_mono jUA).mp
      ext T t
      let g_T : yoneda.obj T.unop ⟶ U.1.V.obj := yonedaEquiv.symm t
      let g'_T : yoneda.obj T.unop ⟶ U'.1.V.obj := g_T ≫ (EtaleSiteHom.φ m.hom).hom
      have hU_W : ∀ s : T.unop, dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T.unop
          ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v) s ∈ W_V :=
        fun s => U.2 T.unop ⟨g_T⟩ s
      obtain ⟨x_D, -, ⟨exD⟩, -⟩ :=
        hLiftScheme T.unop ((HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v) hU_W
      have he_m : (show (schemeStack T.unop).toSchPseudofunctor ⟶ V_s.W.toStack.toSchPseudofunctor from
          (HodgeAtoms.Stack.ofPresheafHom g_T).vcomp U.1.v) ≅
          (HodgeAtoms.Stack.ofPresheafHom g'_T).vcomp U'.1.v := by
        have hcomp : (HodgeAtoms.Stack.ofPresheafHom g'_T).vcomp U'.1.v =
            (HodgeAtoms.Stack.ofPresheafHom g_T).vcomp
              ((HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ m.hom).hom).vcomp U'.1.v) :=
          (congrArg (·.vcomp U'.1.v)
            (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj T.unop)
              (B := U.1.V) (C := U'.1.V) g_T (EtaleSiteHom.φ m.hom).hom)).trans
            (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom g_T)
              (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ m.hom).hom) U'.1.v)
        let h2cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
            U.1.v ((HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ m.hom).hom).vcomp U'.1.v) :=
          m.hom.iso
        exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (HodgeAtoms.Stack.ofPresheafHom g_T) h2cell ≪≫
          @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp.symm
      have exD' : Nonempty ((show (schemeStack T.unop).toSchPseudofunctor ⟶
            V₀.W.toStack.toSchPseudofunctor from (x_D.vcomp incDs).vcomp nuL) ≅
          ((HodgeAtoms.Stack.ofPresheafHom g'_T).vcomp U'.1.v).vcomp ιVsV₀) :=
        ⟨exD ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) he_m ιVsV₀⟩
      have h1 := hliftA_spec U T.unop g_T x_D ⟨exD⟩
      have h2 := hliftA_spec U' T.unop g'_T x_D exD'
      have hEq : g_T ≫ ((EtaleSiteHom.φ m.hom).hom ≫ liftA U') ≫ jUA = g_T ≫ liftA U ≫ jUA := by
        calc g_T ≫ ((EtaleSiteHom.φ m.hom).hom ≫ liftA U') ≫ jUA
            = g'_T ≫ liftA U' ≫ jUA := by simp only [g'_T, Category.assoc]
          _ = homOfStrongTrans (X := yoneda.obj T.unop) (Y := M_D.obj) (x_D.vcomp π_D) := h2
          _ = g_T ≫ liftA U ≫ jUA := h1.symm
      have happ := congrArg (fun k : yoneda.obj T.unop ⟶ M_D.obj => k.app T (𝟙 T.unop)) hEq
      have hg_id : g_T.app T (𝟙 T.unop) = t := by
        change yonedaEquiv g_T = t
        exact Equiv.apply_symm_apply _ _
      simp only [NatTrans.comp_app, types_comp_apply, hg_id] at happ
      exact happ
    -- Step 4: Form the rational section `z_V : rationalSection V_s 𝒪_{V_s}` and pull back via `e_B.symm`.
    let repA : rationalSectionRepresentative V_s.W.toStack
        (SheafOfModules.unit (structureSheaf V_s.W.toStack.toSchPseudofunctor)) := by
      refine rationalSectionRepresentative.mk WV_sub ?_
      refine ⟨fun U =>
        (toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
          (structurePresheaf V_s.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
            (op U.unop.1) (globalFunctionsMap (liftA U.unop) s_A), ?_⟩
      intro U U' m
      change (structureSheaf V_s.W.toStack.toSchPseudofunctor).obj.map m.unop.hom.op
          ((toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
            (structurePresheaf V_s.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
              (op U.unop.1) (globalFunctionsMap (liftA U.unop) s_A)) = _
      erw [← NatTrans.naturality_apply
        (toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
          (structurePresheaf V_s.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
      congr 1
      change globalFunctionsMap (EtaleSiteHom.φ m.unop.hom).hom
          (globalFunctionsMap (liftA U.unop) s_A) = globalFunctionsMap (liftA U'.unop) s_A
      rw [globalFunctionsMap_comp_apply]
      exact congrArg (fun k => globalFunctionsMap k s_A) (hliftA_nat m.unop)
    let y : B.functionField := e_B.symm (rationalSection.mk repA)
    obtain ⟨U_B, i_B, hi_B, s_B, hy_eq⟩ :=
      coarsePair_allRegularGerms_exists_germRepr (V := B) ⟨hB_aff, hB_ne, hB_int⟩ y
    let : IsOpenImmersion i_B := hi_B
    let : Nonempty U_B.1 := U_B.2.2
    let : Nonempty i_B.opensRange :=
      Nonempty.map (fun t : U_B.1 =>
        (⟨i_B t, Scheme.Hom.mem_opensRange.mpr ⟨t, rfl⟩⟩ : i_B.opensRange)) U_B.2.2
    have hmk_eq : rationalSection.mk repA =
        coarsePairSectionToRationalGerm X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B
          ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense U_B i_B
          (coarsePairPointPreimage_open_dense X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B
            ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense U_B i_B)
          (coarsePairPullback_imageContainment X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B
            ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense U_B i_B
            (coarsePairPointPreimage_open_dense X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B
              ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense U_B i_B)) s_B := by
      calc rationalSection.mk repA
          = e_B y := (e_B.apply_symm_apply _).symm
        _ = e_B (B.germToFunctionField i_B.opensRange
              ((IsOpenImmersion.ΓIsoTop i_B).hom (representedGlobalSectionsEvaluation U_B.1 s_B))) :=
            congrArg e_B hy_eq
        _ = _ := he_B U_B i_B s_B
    obtain ⟨Bd, hBd, hAgree⟩ := coarsePairSectionToRationalGerm_agreement_of_mk_eq
      X V_s M_V hDM_V hSep_V hFT_V π_V hc_V B ⟨hB_aff, hB_ne, hB_int⟩ jB hjB hjB_dense
      U_B i_B _ _ s_B repA hmk_eq
    -- Step 5: Pick an integral affine open `T_0 ⊆ Z_V` inside `p_ZV⁻¹(Bd)` containing a generic point over `η_Vs`.
    have hη_in_Bd : η_Vs ∈ Bd.1 := by
      obtain ⟨p0, hp0⟩ := Bd.2.2.nonempty
      exact (hη_Vs_gen.specializes trivial).mem_open Bd.2.1 hp0
    let O_ZV : Set Z_V := dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV ⁻¹' Bd.1
    have hOZV_open : IsOpen O_ZV := Bd.2.1.preimage hpZV_cont
    have hzs_OZV : z_s ∈ O_ZV := by show _ ∈ Bd.1; rwa [hz_s]
    obtain ⟨_, ⟨T_1_raw, hT1_aff, rfl⟩, hzs_T1, hT1_le⟩ :=
      Z_V.isBasis_affineOpens.exists_subset_of_mem_open hzs_OZV hOZV_open
    let T_1 : Z_V.Opens := T_1_raw
    have : IsAffine T_1.toScheme := hT1_aff
    have : IsLocallyNoetherian T_1.toScheme := inferInstance
    have : CompactSpace T_1.toScheme := inferInstance
    have : IsNoetherian T_1.toScheme := ⟨⟩
    have : IsReduced T_1.toScheme := inferInstance
    have hFinComp : (irreducibleComponents T_1.toScheme).Finite :=
      AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
    let z_1 : T_1.toScheme := ⟨z_s, hzs_T1⟩
    let C : Set T_1.toScheme := irreducibleComponent z_1
    have hC_comp : C ∈ irreducibleComponents T_1.toScheme :=
      irreducibleComponent_mem_irreducibleComponents z_1
    have hz1_C : z_1 ∈ C := mem_irreducibleComponent
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC_comp
    have hC_irr : IsIrreducible C := hC_comp.1
    obtain ⟨ξ_C, hξ_C⟩ := QuasiSober.sober hC_irr hC_closed
    let F_other : Set T_1.toScheme := ⋃ C' ∈ (irreducibleComponents T_1.toScheme) \ {C}, C'
    have hF_closed : IsClosed F_other :=
      (hFinComp.sdiff).isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents C' hC'.1
    have hξ_notF : ξ_C ∉ F_other := by
      intro hmem
      simp only [F_other, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
      obtain ⟨C', ⟨hC'comp, hC'ne⟩, hξC'⟩ := hmem
      have hle : C ⊆ C' := by
        rw [← hξ_C]
        exact (isClosed_of_mem_irreducibleComponents C' hC'comp).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hξC')
      exact hC'ne (hC_comp.eq_of_le hC'comp.1 hle).symm
    obtain ⟨_, ⟨T_0_raw, hT0_aff, rfl⟩, hξ_T0, hT0_sub⟩ :=
      T_1.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hξ_notF hF_closed.isOpen_compl
    let T_0 : T_1.toScheme.Opens := T_0_raw
    have hT0_in_C : (T_0 : Set T_1.toScheme) ⊆ C := by
      intro w hw
      by_cases hEq : irreducibleComponent w = C
      · exact hEq ▸ mem_irreducibleComponent
      · exact absurd (Set.mem_iUnion₂.mpr ⟨irreducibleComponent w,
          ⟨irreducibleComponent_mem_irreducibleComponents w, hEq⟩,
          mem_irreducibleComponent⟩) (hT0_sub hw)
    have hT0_irr : IrreducibleSpace T_0.toScheme := by
      have : PreirreducibleSpace T_0.toScheme := ⟨by
        intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
        have hU' : IsOpen (Subtype.val '' U : Set T_1.toScheme) :=
          T_0.isOpen.isOpenMap_subtypeVal U hU
        have hV' : IsOpen (Subtype.val '' V : Set T_1.toScheme) :=
          T_0.isOpen.isOpenMap_subtypeVal V hV
        obtain ⟨z, hzC, ⟨a, haU, haz⟩, ⟨b, hbV, hbz⟩⟩ := hC_irr.isPreirreducible
          (Subtype.val '' U) (Subtype.val '' V) hU' hV'
          ⟨x.1, hT0_in_C x.2, x, hxU, rfl⟩ ⟨y.1, hT0_in_C y.2, y, hyV, rfl⟩
        exact ⟨a, trivial, haU, Subtype.ext (haz.trans hbz.symm) ▸ hbV⟩⟩
      exact { toNonempty := ⟨⟨ξ_C, hξ_T0⟩⟩ }
    have hT0_red : IsReduced T_0.toScheme := inferInstance
    have hT0_int : AlgebraicGeometry.IsIntegral T_0.toScheme :=
      isIntegral_of_irreducibleSpace_of_isReduced T_0.toScheme
    let j_0 : T_0.toScheme ⟶ Z_V := T_0.ι ≫ T_1.ι
    have hξ0_gen : (⟨ξ_C, hξ_T0⟩ : T_0.toScheme) = genericPoint T_0.toScheme := by
      have hgp : IsGenericPoint (⟨ξ_C, hξ_T0⟩ : T_0.toScheme) Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro w
        simp only [Set.mem_univ, iff_true]
        exact Topology.IsInducing.subtypeVal.specializes_iff.mp (hξ_C.specializes (hT0_in_C w.2))
      exact hgp.eq (genericPoint_spec T_0.toScheme)
    have hpZV_ξ0 : dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV
        (j_0 (genericPoint T_0.toScheme)) = η_Vs := by
      have hspec1 : ξ_C ⤳ z_1 := hξ_C.specializes hz1_C
      have hspec2 : T_1.ι ξ_C ⤳ z_s := hspec1.map T_1.ι.continuous
      have hspec3 : dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV (T_1.ι ξ_C) ⤳ η_Vs := by
        rw [← hz_s]
        exact hspec2.map hpZV_cont
      have hgen_ξ : IsGenericPoint (dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV (T_1.ι ξ_C))
          Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro w
        simp only [Set.mem_univ, iff_true]
        exact hspec3.trans (hη_Vs_gen.specializes trivial)
      have hEq_j0 : j_0 (genericPoint T_0.toScheme) = T_1.ι ξ_C := by
        rw [← hξ0_gen]; rfl
      rw [hEq_j0]
      exact stackPoints_generic_eq_qs_base (V_s.W.toStackOver X)
        ⟨hDM_V, hSep_V, hFT_V⟩ _ η_Vs hgen_ξ hη_Vs_gen
    -- Step 6: Evaluate the agreement on the étale object `S_0 = (T_0, j_0 ≫ p_ZV)` over `Bd`.
    let p_T0 : StackInGroupoids.Hom (schemeStack T_0.toScheme) V_s.W.toStack :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp p_ZV
    let p_T0_D : StackInGroupoids.Hom (schemeStack T_0.toScheme) D_s.W.toStack :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp p_ZD
    have hpT0_et : IsRepresentableWith (HoldsViaSome @Etale) p_T0 :=
      isRepresentableWith_etale_ofPresheafHom_vcomp j_0 p_ZV hpZV_et
    let S0_et : AlgebraicSpaceEtaleObject V_s.W.toStack.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj T_0.toScheme,
        @Eq.rec _ (schemeStack T_0.toScheme)
          (fun Z _ => Z.toSchPseudofunctor.StrongTrans V_s.W.toStack.toSchPseudofunctor)
          p_T0 (ofAlgSpace (AlgSpace.ofScheme.obj T_0.toScheme))
          (ofAlgSpace_ofScheme_eq_schemeStack T_0.toScheme).symm,
        by
          have heq := (ofAlgSpace_ofScheme_eq_schemeStack T_0.toScheme).symm
          cases heq
          exact hpT0_et⟩
    have hS0_v : S0_et.v = p_T0 := by
      dsimp [S0_et]
    have hS0_in_Bd : ∀ (T : Scheme.{u}) (g_T : AlgSpace.ofScheme.obj T ⟶ S0_et.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g_T.hom) S0_et.v) t ∈ Bd.1 := by
      intro T g_T t
      let φ : T ⟶ T_0.toScheme := yoneda.preimage g_T.hom
      have hφ : g_T.hom = yoneda.map φ := (yoneda.map_preimage g_T.hom).symm
      have h1 : (HodgeAtoms.Stack.ofPresheafHom g_T.hom).vcomp S0_et.v =
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (φ ≫ j_0))).vcomp p_ZV := by
        have hcomp : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) =
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map (φ ≫ j_0)) :=
          (congrArg₂ Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.schemeStackMap_def φ).symm (HodgeAtoms.schemeStackMap_def j_0).symm).trans
            ((HodgeAtoms.Stack.schemeStackMap_comp_eq φ j_0).symm.trans
              (HodgeAtoms.schemeStackMap_def (φ ≫ j_0)))
        exact (congrArg₂ Pseudofunctor.StrongTrans.vcomp (congrArg HodgeAtoms.Stack.ofPresheafHom hφ) hS0_v).trans
          (((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ))
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZV).symm).trans
            (congrArg (·.vcomp p_ZV) hcomp))
      have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g_T.hom) S0_et.v) t =
          dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack Z_V p_ZV ((φ ≫ j_0) t) :=
        (congrArg (fun m => dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T m t) h1).trans
          (pointOfScheme_vcomp_ofPresheafHom (φ ≫ j_0) p_ZV t)
      rw [hpt_eq]
      exact hT1_le ((φ ≫ T_0.ι) t).2
    let S0_Bd : denseOpenEtaleSubcategory V_s.W.toStack Bd := ⟨S0_et, hS0_in_Bd⟩
    let S0_WV : denseOpenEtaleSubcategory V_s.W.toStack WV_sub :=
      ⟨S0_et, fun T g_T t => (hBd (hS0_in_Bd T g_T t)).1⟩
    -- Build `u_A : T_0 ⟶ U_A.1` and `u_B : T_0 ⟶ U_B.1`.
    let u_A : T_0.toScheme ⟶ U_A.1 := yoneda.preimage (liftA S0_WV)
    have huA_eq : yoneda.map u_A = liftA S0_WV := yoneda.map_preimage _
    have hid_j0 : (HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0) := by
      have hid : 𝟙 (yoneda.obj T_0.toScheme) = yoneda.map (𝟙 T_0.toScheme) :=
        (yoneda.map_id T_0.toScheme).symm
      rw [hid]
      exact (congrArg₂ Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.schemeStackMap_def (𝟙 T_0.toScheme)).symm (HodgeAtoms.schemeStackMap_def j_0).symm).trans
        ((HodgeAtoms.Stack.schemeStackMap_comp_eq (𝟙 T_0.toScheme) j_0).symm.trans
          ((congrArg HodgeAtoms.schemeStackMap (Category.id_comp j_0)).trans
            (HodgeAtoms.schemeStackMap_def j_0)))
    have hpT0D_comm : Nonempty ((show (schemeStack T_0.toScheme).toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from (p_T0_D.vcomp incDs).vcomp nuL) ≅
        ((HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme))).vcomp S0_WV.1.v).vcomp ιVsV₀) := by
      have hL1 : (p_T0_D.vcomp incDs).vcomp nuL =
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp (q_tilde_ZV.vcomp nuL) :=
        (congrArg (·.vcomp nuL)
          ((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZD incDs).trans
            (congrArg ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp ·) hpZD_comp))).trans
          (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) q_tilde_ZV nuL)
      have hR1 : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp (p_ZV.vcomp ιVsV₀) =
          ((HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme))).vcomp S0_WV.1.v).vcomp ιVsV₀ :=
        ((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZV ιVsV₀).symm).trans
          (congrArg (·.vcomp ιVsV₀)
            ((congrArg (·.vcomp p_ZV) hid_j0.symm).trans
              ((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme)))
                  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZV).trans
                (congrArg ((HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme))).vcomp ·) hS0_v.symm))))
      exact ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hL1 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) e_qZV ≪≫
        @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hR1⟩
    have huA_fac : yoneda.map u_A ≫ jUA =
        homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_D.obj) (p_T0_D.vcomp π_D) := by
      have h1 := hliftA_spec S0_WV T_0.toScheme (𝟙 (yoneda.obj T_0.toScheme)) p_T0_D hpT0D_comm
      have h1' : (liftA S0_WV ≫ jUA) =
          homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_D.obj) (p_T0_D.vcomp π_D) :=
        (Category.id_comp (f := (liftA S0_WV ≫ jUA : yoneda.obj T_0.toScheme ⟶ M_D.obj))).symm.trans h1
      exact (congrArg (· ≫ jUA) huA_eq).trans h1'
    let jUB : yoneda.obj U_B.1 ⟶ M_V.obj := yoneda.map i_B ≫ jB
    have hjUB : (@IsOpenImmersion).presheaf jUB :=
      MorphismProperty.comp_mem _ _ _
        (MorphismProperty.relative_map_iff.mpr inferInstance) hjB
    have hT0_in_UB : ∀ t : T_0.toScheme,
        Points.map (homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_V.obj) (p_T0.vcomp π_V))
          (schemePoint T_0.toScheme t) ∈ Set.range (Points.map jUB) := by
      intro t
      have hpt : dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T_0.toScheme p_T0 t ∈
          coarseOpenPointPreimage (M := M_V.obj) π_V jUB := by
        let idT0 : AlgSpace.ofScheme.obj T_0.toScheme ⟶ S0_et.V :=
          𝟙 (AlgSpace.ofScheme.obj T_0.toScheme)
        have hm := hS0_in_Bd T_0.toScheme idT0 t
        have h1 : (HodgeAtoms.Stack.ofPresheafHom idT0.hom).vcomp S0_et.v = p_T0 :=
          (congrArg ((HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme))).vcomp ·) hS0_v).trans
            (((strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (𝟙 (yoneda.obj T_0.toScheme)))
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZV).symm).trans
              (congrArg (·.vcomp p_ZV) hid_j0))
        have hm' : dmFiniteTypeProperStacks.pointOfScheme V_s.W.toStack T_0.toScheme p_T0 t ∈ Bd.1 :=
          h1 ▸ hm
        exact (hBd hm').2
      rw [hCoarsePt π_V T_0.toScheme p_T0 t]
      exact hpt
    obtain ⟨u_B, huB_fac⟩ := hFactorOpen jUB hjUB
      (homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_V.obj) (p_T0.vcomp π_V)) hT0_in_UB
    -- Step 7: Show `u_A ≫ i_A ≫ g = u_B ≫ i_B` and `IsDominant (u_A ≫ i_A)`.
    have hu_comm : u_A ≫ i_A ≫ g = u_B ≫ i_B := by
      apply yoneda.map_injective
      apply (cancel_mono jB).mp
      have hL : yoneda.map (u_A ≫ i_A ≫ g) ≫ jB =
          homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_D.obj) (p_T0_D.vcomp π_D) ≫ f.left.hom := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hgjB,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ f.left.hom) huA_fac
      have hR : yoneda.map (u_B ≫ i_B) ≫ jB =
          homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_V.obj) (p_T0.vcomp π_V) := by
        rw [Functor.map_comp, Category.assoc]
        exact huB_fac
      rw [hL, hR]
      ext S φ
      change f.left.hom.app S (pt M_D.obj ((π_D.app ⟨S⟩).toFunctor.obj ((p_T0_D.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩))) =
        pt M_V.obj ((π_V.app ⟨S⟩).toFunctor.obj ((p_T0.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩))
      have hmod : f.left.hom.app S (pt M_D.obj ((π_D.app ⟨S⟩).toFunctor.obj ((p_T0_D.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩))) =
          pt M_V.obj ((π_V.app ⟨S⟩).toFunctor.obj ((rL.app ⟨S⟩).toFunctor.obj ((p_T0_D.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩))) :=
        hom_eq M_V.obj ((mod_f.app ⟨S⟩).toNatTrans.app ((p_T0_D.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩))
      rw [hmod]
      -- `rL (p_T0_D φ) ≅ p_T0 φ` in `V_s(S)` because their images in `X(S)` are isomorphic!
      let o_D := (p_T0_D.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩
      let e_X1 : (incVs.app ⟨S⟩).toFunctor.obj ((rL.app ⟨S⟩).toFunctor.obj o_D) ≅
          (incV₀.app ⟨S⟩).toFunctor.obj ((nuL.app ⟨S⟩).toFunctor.obj ((incDs.app ⟨S⟩).toFunctor.obj o_D)) :=
        { hom := (er_comm.hom.as.app ⟨S⟩).toNatTrans.app o_D
          inv := (er_comm.inv.as.app ⟨S⟩).toNatTrans.app o_D
          hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app o_D) er_comm.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app o_D) er_comm.inv_hom_id }
      have hincD_obj : (incDs.app ⟨S⟩).toFunctor.obj o_D = (q_tilde_ZV.app ⟨S⟩).toFunctor.obj ⟨⟨φ ≫ j_0⟩⟩ := by
        have hcomp : p_T0_D.vcomp incDs = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp q_tilde_ZV :=
          (strongTrans_vcomp_assoc (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)) p_ZD incDs).trans
            (congrArg ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_0)).vcomp ·) hpZD_comp)
        exact congrArg (fun ψ : (schemeStack T_0.toScheme).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor =>
          (ψ.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩) hcomp
      let e_X2 : (incV₀.app ⟨S⟩).toFunctor.obj ((nuL.app ⟨S⟩).toFunctor.obj ((incDs.app ⟨S⟩).toFunctor.obj o_D)) ≅
          (incVs.app ⟨S⟩).toFunctor.obj ((p_T0.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩) :=
        (incV₀.app ⟨S⟩).toFunctor.mapIso
          ((nuL.app ⟨S⟩).toFunctor.mapIso (eqToIso hincD_obj) ≪≫
            { hom := (e_qZV.hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ ≫ j_0⟩⟩
              inv := (e_qZV.inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ ≫ j_0⟩⟩
              hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ ≫ j_0⟩⟩) e_qZV.hom_inv_id
              inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app ⟨⟨φ ≫ j_0⟩⟩) e_qZV.inv_hom_id })
      let e_X := e_X1 ≪≫ e_X2
      let e_Vs : (rL.app ⟨S⟩).toFunctor.obj o_D ≅ (p_T0.app ⟨S⟩).toFunctor.obj ⟨⟨φ⟩⟩ :=
        { hom := ObjectProperty.homMk e_X.hom
          inv := ObjectProperty.homMk e_X.inv
          hom_inv_id := InducedCategory.hom_ext e_X.hom_inv_id
          inv_hom_id := InducedCategory.hom_ext e_X.inv_hom_id }
      exact hom_eq M_V.obj ((π_V.app ⟨S⟩).toFunctor.map e_Vs.hom)
    have huA_dom : IsDominant (u_A ≫ i_A) := by
      refine ⟨?_⟩
      change Dense (Set.range (u_A ≫ i_A))
      rw [dense_iff_inter_open]
      intro O hO hOne
      obtain ⟨w₀, hw₀⟩ := hOne
      obtain ⟨_, ⟨O_0_raw, hO0_aff, rfl⟩, hw0_O0, hO0_le⟩ :=
        A.isBasis_affineOpens.exists_subset_of_mem_open hw₀ hO
      let O_0 : A.Opens := O_0_raw
      let U0 : { U : Scheme.{u} // IsAffine U ∧ Nonempty U } :=
        ⟨O_0.toScheme, hO0_aff, ⟨⟨w₀, hw0_O0⟩⟩⟩
      have hO0_od := coarsePairPointPreimage_open_dense a.source D_s M_D hDM_D hSep_D hFT_D π_D hc_D
        A ⟨hA_aff, hA_ne, hA_int⟩ jA hjA hjA_dense U0 O_0.ι
      have hη_in_O0 : η_Ds ∈ coarseOpenPointPreimage (M := M_D.obj) π_D (yoneda.map O_0.ι ≫ jA) := by
        obtain ⟨p0, hp0⟩ := hO0_od.2.nonempty
        exact (hη_Ds_gen.specializes trivial).mem_open hO0_od.1 hp0
      have hpT0D_gen : dmFiniteTypeProperStacks.pointOfScheme D_s.W.toStack T_0.toScheme
            p_T0_D (genericPoint T_0.toScheme) = η_Ds := by
        rw [pointOfScheme_vcomp_ofPresheafHom j_0 p_ZD (genericPoint T_0.toScheme)]
        apply hιDs_emb.injective
        apply section_case_norm_open_points_inj X V₀ a U_int q_int hq_int U_tilde π q_tilde
          hCart U_s hIsoUs fNu hfNu_scheme
        · rw [hpZD_to_V₀, hpZV_ξ0, hη_Ds_nu]
          apply hιV₀_emb.injective
          rw [hfVsV₀_to_X, hη_Vs]
        · rw [hη_Ds_nu]; exact hu_s_Ω
      have hpt_mem : Points.map (yoneda.map (u_A ≫ i_A) ≫ jA)
            (schemePoint T_0.toScheme (genericPoint T_0.toScheme)) ∈
          Set.range (Points.map (yoneda.map O_0.ι ≫ jA)) := by
        rw [Functor.map_comp, Category.assoc]
        change Points.map (yoneda.map u_A ≫ jUA) _ ∈ _
        rw [huA_fac]
        rw [hCoarsePt π_D T_0.toScheme p_T0_D (genericPoint T_0.toScheme), hpT0D_gen]
        exact hη_in_O0
      obtain ⟨q, hq⟩ := hpt_mem
      revert hq
      refine Points.ind ?_ q
      intro a_pt hq
      let xy := T_0.toScheme.fromSpecResidueField (genericPoint T_0.toScheme)
      obtain ⟨L, hL, iL, kL, he⟩ :=
        (points_mk_eq_iff (X := M_D.obj)
          (a := ⟨a_pt.S, a_pt.isSpecOfField, (yoneda.map O_0.ι ≫ jA).app _ a_pt.x⟩)
          (b := ⟨Spec (T_0.toScheme.residueField (genericPoint T_0.toScheme)),
            ⟨T_0.toScheme.residueField (genericPoint T_0.toScheme), Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (yoneda.map (u_A ≫ i_A) ≫ jA).app _ xy⟩)).1
          (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
      have hEq : yoneda.map (iL ≫ a_pt.x ≫ O_0.ι) ≫ jA =
          yoneda.map (kL ≫ xy ≫ (u_A ≫ i_A)) ≫ jA := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        calc jA.app (op L) (iL ≫ a_pt.x ≫ O_0.ι)
            = (yoneda.map O_0.ι ≫ jA).app (op L) ((yoneda.obj O_0.toScheme).map iL.op a_pt.x) := by
              simp only [NatTrans.comp_app, types_comp_apply, yoneda_map_app, yoneda_obj_map]
              rfl
          _ = M_D.obj.map iL.op ((yoneda.map O_0.ι ≫ jA).app (op a_pt.S) a_pt.x) := by
              simpa using ((yoneda.map O_0.ι ≫ jA).naturality_apply iL.op a_pt.x)
          _ = M_D.obj.map kL.op ((yoneda.map (u_A ≫ i_A) ≫ jA).app _ xy) := he
          _ = (yoneda.map (u_A ≫ i_A) ≫ jA).app (op L) ((yoneda.obj T_0.toScheme).map kL.op xy) := by
              simpa using ((yoneda.map (u_A ≫ i_A) ≫ jA).naturality_apply kL.op xy).symm
          _ = jA.app (op L) (kL ≫ xy ≫ (u_A ≫ i_A)) := by
              simp only [NatTrans.comp_app, types_comp_apply, yoneda_map_app, yoneda_obj_map]
              rfl
      have hm_eq : iL ≫ a_pt.x ≫ O_0.ι = kL ≫ xy ≫ (u_A ≫ i_A) :=
        yoneda.map_injective ((cancel_mono jA).mp hEq)
      obtain ⟨KL, hKL, ⟨eKL⟩⟩ := hL
      let : Field KL := hKL.toField
      let pL : L := eKL.inv (IsLocalRing.closedPoint KL)
      let ax : a_pt.S ⟶ O_0.toScheme := a_pt.x
      have hptA : (u_A ≫ i_A) (genericPoint T_0.toScheme) = O_0.ι (ax (iL pL)) := by
        have h1 := congrArg (fun φ : L ⟶ A => φ pL) hm_eq
        change O_0.ι (ax (iL pL)) = (u_A ≫ i_A) (xy (kL pL)) at h1
        rw [Scheme.fromSpecResidueField_apply (genericPoint T_0.toScheme) (kL pL)] at h1
        exact h1.symm
      exact ⟨(u_A ≫ i_A) (genericPoint T_0.toScheme),
        hO0_le (hptA ▸ (ax (iL pL)).2),
        ⟨genericPoint T_0.toScheme, rfl⟩⟩
    have huB_dom : IsDominant (u_B ≫ i_B) := by
      rw [← hu_comm, ← Category.assoc]
      have : IsDominant (u_A ≫ i_A) := huA_dom
      infer_instance
    -- Step 8: Cancel `toSheafify` on `S0_et`, evaluate at `𝟙 T_0`, and take germs in `T_0.functionField`!
    have hSheafEq := hAgree (op S0_Bd) (yoneda.map u_B) (by
      change yoneda.map u_B ≫ jUB = homOfStrongTrans (X := S0_et.V.obj) (Y := M_V.obj) (S0_et.v.vcomp π_V)
      have h1 : homOfStrongTrans (X := S0_et.V.obj) (Y := M_V.obj) (S0_et.v.vcomp π_V) =
          homOfStrongTrans (X := yoneda.obj T_0.toScheme) (Y := M_V.obj) (p_T0.vcomp π_V) := by
        rw [hS0_v]; rfl
      rw [h1]
      exact huB_fac)
    have hIsoSh : IsIso (toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
        (structurePresheaf V_s.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) :=
      isIso_toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
        (structurePresheaf_isSheaf V_s.W.toStack)
    let fSh := (toSheafify (etaleTopology V_s.W.toStack.toSchPseudofunctor)
        (structurePresheaf V_s.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op S0_et)
    have hIsoApp : IsIso fSh := inferInstance
    have hGF_eq : globalFunctionsMap (yoneda.map u_A) s_A = globalFunctionsMap (yoneda.map u_B) s_B := by
      have h0 : fSh (globalFunctionsMap (yoneda.map u_A) s_A) =
          fSh (globalFunctionsMap (yoneda.map u_B) s_B) :=
        (congrArg (fun φ => fSh (globalFunctionsMap φ s_A)) huA_eq).trans hSheafEq
      have h1 := congrArg (inv fSh) h0
      have hL : inv fSh (fSh (globalFunctionsMap (yoneda.map u_A) s_A)) =
          globalFunctionsMap (yoneda.map u_A) s_A := by
        change (fSh ≫ inv fSh) _ = _
        rw [IsIso.hom_inv_id]; rfl
      have hR : inv fSh (fSh (globalFunctionsMap (yoneda.map u_B) s_B)) =
          globalFunctionsMap (yoneda.map u_B) s_B := by
        change (fSh ≫ inv fSh) _ = _
        rw [IsIso.hom_inv_id]; rfl
      exact hL.symm.trans (h1.trans hR)
    -- Evaluate at `𝟙 T_0` and apply `T_0.germToFunctionField ⊤`.
    have heval : u_A.app ⊤ (representedGlobalSectionsEvaluation U_A.1 s_A) =
        u_B.app ⊤ (representedGlobalSectionsEvaluation U_B.1 s_B) := by
      have h1 := congrArg (fun s => representedGlobalSectionsEvaluation T_0.toScheme s) hGF_eq
      have hEvalMap : ∀ {U : Scheme.{u}} (u : T_0.toScheme ⟶ U) (s : globalFunctions (yoneda.obj U)),
          representedGlobalSectionsEvaluation T_0.toScheme (globalFunctionsMap (yoneda.map u) s) =
            u.app ⊤ (representedGlobalSectionsEvaluation U s) := by
        intro U u s
        have h2 := s.2 (j := Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U))
          (j' := Functor.elementsMk (yoneda.obj U) (op T_0.toScheme)
            ((yoneda.map u).app (op T_0.toScheme) (𝟙 T_0.toScheme)))
          { hom := u.op, map_val := by simp }
        change (globalFunctionsMap (yoneda.map u) s).1
            (Functor.elementsMk (yoneda.obj T_0.toScheme) (op T_0.toScheme) (𝟙 T_0.toScheme)) = _
        rw [HodgeAtoms.Stack.globalFunctionsMap_apply_val]
        exact h2.symm
      rwa [hEvalMap u_A s_A, hEvalMap u_B s_B] at h1
    have hpull_germ : ∀ {V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V]
        {U : Scheme.{u}} [Nonempty U] (i : U ⟶ V) [IsOpenImmersion i]
        (u : T_0.toScheme ⟶ U) [IsDominant (u ≫ i)] (r_U : Γ(U, ⊤)),
        letI : Nonempty i.opensRange :=
          Nonempty.map (fun t : U => (⟨i t, Scheme.Hom.mem_opensRange.mpr ⟨t, rfl⟩⟩ : i.opensRange))
            inferInstance
        T_0.toScheme.germToFunctionField ⊤ (u.app ⊤ r_U) =
          (u ≫ i).functionFieldMap
            (V.germToFunctionField i.opensRange ((IsOpenImmersion.ΓIsoTop i).hom r_U)) := by
      intro V _ U _ i _ u _ r_U
      let : Nonempty i.opensRange :=
        Nonempty.map (fun t : U => (⟨i t, Scheme.Hom.mem_opensRange.mpr ⟨t, rfl⟩⟩ : i.opensRange))
          inferInstance
      have hle : (⊤ : T_0.toScheme.Opens) ≤ (u ≫ i) ⁻¹ᵁ i.opensRange := by
        intro t _
        exact Scheme.Hom.mem_opensRange.mpr ⟨u t, rfl⟩
      have happ : (u ≫ i).appLE i.opensRange ⊤ hle ((IsOpenImmersion.ΓIsoTop i).hom r_U) = u.app ⊤ r_U := by
        have hcomp := Scheme.Hom.appLE_comp_appLE (f := u) (g := i) (U := i.opensRange) (V := ⊤) (W := ⊤)
          (by intro w _; exact Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩) (by intro t _; trivial)
        rw [← hcomp]
        have hInv : (IsOpenImmersion.ΓIsoTop i).inv =
            i.appLE i.opensRange ⊤ (by intro w _; exact Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩) := by
          simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
            eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
        have hi_app : i.appLE i.opensRange ⊤
              (by intro w _; exact Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩)
              ((IsOpenImmersion.ΓIsoTop i).hom r_U) = r_U := by
          rw [← hInv]
          change ((IsOpenImmersion.ΓIsoTop i).hom ≫ (IsOpenImmersion.ΓIsoTop i).inv) r_U = r_U
          rw [Iso.hom_inv_id]; rfl
        rw [CommRingCat.comp_apply, hi_app]
        exact congrArg (fun φ => φ r_U) (Scheme.Hom.appLE_eq_app u (U := ⊤))
      have hfg := congrArg (fun φ => φ ((IsOpenImmersion.ΓIsoTop i).hom r_U))
        (AlgebraicGeometry.Scheme.Hom.appLE_germToFunctionField (u ≫ i) i.opensRange ⊤ hle)
      change T_0.toScheme.germToFunctionField ⊤
          ((u ≫ i).appLE i.opensRange ⊤ hle ((IsOpenImmersion.ΓIsoTop i).hom r_U)) =
        (u ≫ i).functionFieldMap (V.germToFunctionField i.opensRange ((IsOpenImmersion.ΓIsoTop i).hom r_U)) at hfg
      rwa [happ] at hfg
    have hff_eq : (u_A ≫ i_A).functionFieldMap x = (u_B ≫ i_B).functionFieldMap y := by
      have h1 := congrArg (T_0.toScheme.germToFunctionField ⊤) heval
      rw [hpull_germ i_A u_A _, hpull_germ i_B u_B _, ← hx_eq, ← hy_eq] at h1
      exact h1
    have hff_eq2 : (u_A ≫ i_A).functionFieldMap x =
        (u_A ≫ i_A).functionFieldMap (g.functionFieldMap y) := by
      rw [hff_eq]
      have hcomp := AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp (u_A ≫ i_A) g
      have hcongr : ∀ {f₁ f₂ : T_0.toScheme ⟶ B} [IsDominant f₁] [IsDominant f₂],
          f₁ = f₂ → f₁.functionFieldMap = f₂.functionFieldMap := fun h => by subst h; rfl
      have h3 : (u_B ≫ i_B).functionFieldMap = ((u_A ≫ i_A) ≫ g).functionFieldMap :=
        hcongr (by rw [Category.assoc, hu_comm])
      rw [h3, hcomp]
      rfl
    exact ⟨y, ((u_A ≫ i_A).functionFieldMap.hom.injective hff_eq2).symm⟩
  -- Step 9: Conclude `d = Module.finrank B.functionField A.functionField = 1`.
  have hbij : Function.Bijective (Algebra.linearMap B.functionField A.functionField) :=
    ⟨(AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.injective, hSurj_g⟩
  let eLin : B.functionField ≃ₗ[B.functionField] A.functionField :=
    LinearEquiv.ofBijective (Algebra.linearMap B.functionField A.functionField) hbij
  rw [← hfinrank, ← eLin.finrank_eq, Module.finrank_self]

/-- Over the open subset where the pulled-back normalization `π ∣_ U_s` is an isomorphism, there
exists a unique dimension-`k` integral closed substack `D_s` of `a.source` mapping into `V_s`
(namely the strict transform with generic point `u_tilde_s`), and proper pushforward along the
normalization sends `[D_s]` to `[V_s]` with coefficient `1`. -/
theorem section_case_norm_pushforward
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u}) [IsLocallyNoetherian U_int]
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    (u_s : U_int) (hu_s : u_s ∈ U_s)
    (V_s : IntegralClosedSubstack X) (hVs_le : V_s.W ≤ V₀.W)
    (k : ℤ) (hVs_dim : V_s.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hVs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s))
      (Set.range V_s.W.pointsMap)) :
    ∃ (D_s : IntegralClosedSubstack a.source)
      (hDs_dim : D_s.dimension = WithBot.some (Int.toNat k : ℕ∞)),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
        (dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde
          ((π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)))
        (Set.range D_s.W.pointsMap) ∧
      (∀ (D : IntegralClosedSubstack a.source),
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        (∀ (T : Scheme.{u}) (x : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
          V_s.W.objects.prop ⟨op T⟩
            ((((D.W.inclusionOver a.source).left.vcomp
              (a.nu.left.vcomp (V₀.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
        D = D_s) ∧
      cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
        ⟨V₀.isDeligneMumford, V₀.isSeparated, V₀.isFiniteType⟩
        (show a.source.toOver ⟶ X.toOver from a.nu ≫ ClosedSubstack.inclusionOver X V₀.W)
        (normalization_pushforward_proper X V₀ a)
        k (Finsupp.single ⟨D_s, hDs_dim, hk⟩ 1) =
        Finsupp.single ⟨V_s, hVs_dim, hk⟩ 1 := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points V_s.W.toStack) := V_s.irreducible
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let : V₀.W.objects.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
  let : V_s.W.objects.IsClosedUnderMapObj := V_s.W.isClosedUnderMapObj
  let : V_s.W.objects.IsClosedUnderIsomorphisms := V_s.W.isClosedUnderIsomorphisms
  let hSrc : IsDeligneMumford a.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack a.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack a.source :=
    ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
  let hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X :=
    ⟨V₀.isDeligneMumford, V₀.isSeparated, V₀.isFiniteType⟩
  let p_norm : a.source.toOver ⟶ X.toOver := a.nu ≫ ClosedSubstack.inclusionOver X V₀.W
  let hp_norm : IsProperMorphismDMStacks hSrc hX p_norm :=
    normalization_pushforward_proper X V₀ a
  let incV₀ : StackInGroupoids.Hom V₀.W.toStack X.X := (V₀.W.inclusionOver X).left
  let incVs : StackInGroupoids.Hom V_s.W.toStack X.X := (V_s.W.inclusionOver X).left
  let nuL : StackInGroupoids.Hom a.source.X V₀.W.toStack := a.nu.left
  let q_Us : StackInGroupoids.Hom (schemeStack U_s.toScheme) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int
  let Ω : Set (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme q_Us)
  have hΩ_open : IsOpen Ω := by
    have hqUs_et : IsRepresentableWith (HoldsViaSome @Etale) q_Us :=
      isRepresentableWith_etale_ofPresheafHom_vcomp U_s.ι q_int hq_int
    have hfl : IsRepresentableWith
        (HoldsViaSome (fun {V W : Scheme.{u}} (φ : V ⟶ W) =>
          Flat φ ∧ LocallyOfFinitePresentation φ)) q_Us := by
      refine ⟨hqUs_et.1, hqUs_et.2.1, fun T t => ?_⟩
      obtain ⟨R, π', hπ'⟩ := hqUs_et.2.2 T t
      have : Etale (yoneda.preimage (π'.a ≫ R.toBase)) := hπ'
      exact ⟨R, π', inferInstance, inferInstance⟩
    change @IsOpen (StackPoints V₀.W.toStack) (StackPoints.instTopologicalSpace V₀.W.toStack)
      (Set.range (StackPoints.ofScheme q_Us))
    simpa only [Set.image_univ] using etaleAtlas_isOpenMap q_Us hfl Set.univ isOpen_univ
  obtain ⟨fNu, hfNu_cont, hfNu_mk⟩ := stackPoints_map_continuous nuL
  have hfNu_scheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fNu (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T (t.vcomp nuL) s := by
    intro T t s
    let idObj : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    change fNu (StackPoints.ofObj ((t.app ⟨op T⟩).toFunctor.obj idObj) s) =
      StackPoints.ofObj (((t.vcomp nuL).app ⟨op T⟩).toFunctor.obj idObj) s
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine (hfNu_mk ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (a.source.X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj idObj)⟩).trans ?_
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (nuL.naturality (T.fromSpecResidueField s).op.toLoc)).app
        ((t.app ⟨op T⟩).toFunctor.obj idObj))
  obtain ⟨ιV₀, hιV₀_emb, hιV₀_mk⟩ := V₀.W.exists_isClosedEmbedding_points
  have hιV₀_eq : ιV₀ = V₀.W.pointsMap := funext (Quot.ind hιV₀_mk)
  rw [hιV₀_eq] at hιV₀_emb
  obtain ⟨ιVs, hιVs_emb, hιVs_mk⟩ := V_s.W.exists_isClosedEmbedding_points
  have hιVs_eq : ιVs = V_s.W.pointsMap := funext (Quot.ind hιVs_mk)
  rw [hιVs_eq] at hιVs_emb
  let u_tilde_s : U_tilde := (π ⁻¹ᵁ U_s).ι (inv (π ∣_ U_s) ⟨u_s, hu_s⟩)
  let x_tilde_s : dmFiniteTypeProperStacks.points a.source.X :=
    dmFiniteTypeProperStacks.pointOfScheme a.source.X U_tilde q_tilde u_tilde_s
  have hu_s_Ω : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s ∈ Ω :=
    ⟨⟨u_s, hu_s⟩, StackPoints.ofScheme_precomp q_int U_s.ι ⟨u_s, hu_s⟩⟩
  have hx_tilde_nu : fNu x_tilde_s =
      dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s := by
    rw [hfNu_scheme U_tilde q_tilde u_tilde_s]
    obtain ⟨cell_c⟩ := hCart.twoCell
    have h1 : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
          (q_tilde.vcomp nuL) u_tilde_s =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_tilde
          ((HodgeAtoms.schemeStackMap π).vcomp q_int) u_tilde_s := by
      let idU : (schemeStack U_tilde).toSchPseudofunctor.obj ⟨op U_tilde⟩ := ⟨⟨𝟙 U_tilde⟩⟩
      change StackPoints.ofObj (((q_tilde.vcomp nuL).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s =
        StackPoints.ofObj ((((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op U_tilde⟩).toFunctor.obj idU) u_tilde_s
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (U_tilde.residueField u_tilde_s),
        ⟨U_tilde.residueField u_tilde_s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (V₀.W.toStack.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((V₀.W.toStack.toSchPseudofunctor.map (U_tilde.fromSpecResidueField u_tilde_s).op.toLoc).toFunctor.mapIso
          { hom := (cell_c.hom.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            inv := (cell_c.inv.as.app ⟨op U_tilde⟩).toNatTrans.app idU
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op U_tilde⟩).toNatTrans.app idU) cell_c.inv_hom_id })
    have hπu : π u_tilde_s = u_s := by
      change (inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι ≫ π) ⟨u_s, hu_s⟩ = u_s
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      rfl
    rw [h1, HodgeAtoms.schemeStackMap_def]
    exact (pointOfScheme_vcomp_ofPresheafHom π q_int u_tilde_s).trans
      (congrArg (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int) hπu)
  -- Step 1: Produce `D_s` via `cyclePushforward_strict_transform_substack` and show its reduced image is `V_s`.
  obtain ⟨D_s, hDs_gen⟩ := cyclePushforward_strict_transform_substack hSrc x_tilde_s
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D_s.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D_s.W.toStack
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points D_s.W.toStack) := D_s.irreducible
  obtain ⟨ιDs, hιDs_emb, hιDs_mk⟩ := D_s.W.exists_isClosedEmbedding_points
  have hιDs_eq : ιDs = D_s.W.pointsMap := funext (Quot.ind hιDs_mk)
  rw [hιDs_eq] at hιDs_emb
  obtain ⟨η_Ds, hη_Ds⟩ : ∃ η_Ds : dmFiniteTypeProperStacks.points D_s.W.toStack,
      D_s.W.pointsMap η_Ds = x_tilde_s := hDs_gen.mem
  have hη_Ds_gen : IsGenericPoint η_Ds Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    exact hιDs_emb.isInducing.specializes_iff.mp (hη_Ds.symm ▸ hDs_gen.specializes ⟨y, rfl⟩)
  -- Identify the reduced image of `D_s` under `p_norm` with `V_s`.
  have hRedImg_eq_Vs : ∀ (V' : IntegralClosedSubstack X)
      (r' : StackOver.Hom (D_s.W.toStackOver a.source) (V'.W.toStackOver X)),
      Nonempty (((show D_s.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from r'.left) ≫
          (show V'.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (V'.W.inclusionOver X).left)) ≅
        (show D_s.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor from
          (D_s.W.inclusionOver a.source).left) ≫
          (show a.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p_norm.left)) →
      @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ b : StackFieldPoint D_s.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField, (r'.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} →
      V' = V_s := by
    intro V' r' ⟨er'⟩ hr'_dense
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X V'.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver a.source D_s.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology D_s.W.toStack
    obtain ⟨ιV', hιV'_emb, hιV'_mk⟩ := V'.W.exists_isClosedEmbedding_points
    have hιV'_eq : ιV' = V'.W.pointsMap := funext (Quot.ind hιV'_mk)
    rw [hιV'_eq] at hιV'_emb
    obtain ⟨fr', hfr'_cont, hfr'_mk⟩ := stackPoints_map_continuous r'.left
    have hfr'_X : ∀ p : dmFiniteTypeProperStacks.points D_s.W.toStack,
        V'.W.pointsMap (fr' p) = V₀.W.pointsMap (fNu (D_s.W.pointsMap p)) := by
      intro p
      induction p using Quot.ind with
      | mk b =>
        have h1 : V'.W.pointsMap (fr' (Quot.mk _ b)) =
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              ((V'.W.inclusionOver X).left.app ⟨op b.S⟩).toFunctor.obj
                ((r'.left.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
          (congrArg V'.W.pointsMap (hfr'_mk b)).trans
            (V'.W.pointsMap_mk b.S b.isSpecOfField ((r'.left.app ⟨op b.S⟩).toFunctor.obj b.x))
        have h2 : V₀.W.pointsMap (fNu (D_s.W.pointsMap (Quot.mk _ b))) =
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (incV₀.app ⟨op b.S⟩).toFunctor.obj ((nuL.app ⟨op b.S⟩).toFunctor.obj b.x.obj)⟩ :=
          (congrArg (fun q => V₀.W.pointsMap (fNu q)) (D_s.W.pointsMap_mk b.S b.isSpecOfField b.x)).trans
            ((congrArg V₀.W.pointsMap (hfNu_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩)).trans
              (V₀.W.pointsMap_mk b.S b.isSpecOfField ((nuL.app ⟨op b.S⟩).toFunctor.obj b.x.obj)))
        refine h1.trans ((?_ : _ = _).trans h2.symm)
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (X.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          { hom := (er'.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x
            inv := (er'.inv.as.app ⟨op b.S⟩).toNatTrans.app b.x
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er'.hom_inv_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er'.inv_hom_id }
    -- `fr' η_Ds` is a generic point of `|V'|`.
    have hfr'_η_gen : IsGenericPoint (fr' η_Ds) Set.univ := by
      have h1 : closure (Set.range fr') = Set.univ := by
        refine Set.eq_univ_of_subset (closure_mono ?_) hr'_dense.closure_eq
        rintro _ ⟨b, rfl⟩
        exact ⟨Quot.mk _ b, hfr'_mk b⟩
      have h2 : Set.range fr' ⊆ closure ({fr' η_Ds} : Set _) := by
        rintro _ ⟨p, rfl⟩
        exact ((hη_Ds_gen.specializes (Set.mem_univ p)).map hfr'_cont).mem_closure
      change closure ({fr' η_Ds} : Set _) = Set.univ
      exact Set.eq_univ_of_subset (closure_minimal h2 isClosed_closure) h1
    -- Therefore `Set.range V'.W.pointsMap = closure {V'.W.pointsMap (fr' η_Ds)} = Set.range V_s.W.pointsMap`!
    have hRange_eq : Set.range V'.W.pointsMap = Set.range V_s.W.pointsMap := by
      have hpt : V'.W.pointsMap (fr' η_Ds) =
          V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) := by
        rw [hfr'_X, hη_Ds, hx_tilde_nu]
      have h1 : Set.range V'.W.pointsMap = closure ({V'.W.pointsMap (fr' η_Ds)} : Set _) := by
        have hcl : closure ({V'.W.pointsMap (fr' η_Ds)} : Set _) ⊆ Set.range V'.W.pointsMap :=
          hιV'_emb.isClosed_range.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨fr' η_Ds, rfl⟩)
        refine Set.Subset.antisymm ?_ hcl
        rintro _ ⟨y, rfl⟩
        exact ((hfr'_η_gen.specializes (Set.mem_univ y)).map hιV'_emb.continuous).mem_closure
      rw [h1, hpt, hVs_gen]
    have hle1 : V'.W ≤ V_s.W := by
      intro T x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints V' (V'.W.inclusionOver X).left V_s.W
        (fun b => by
          have hm : V'.W.pointsMap (Quot.mk _ b) ∈ Set.range V_s.W.pointsMap :=
            hRange_eq ▸ ⟨Quot.mk _ b, rfl⟩
          obtain ⟨q, hq⟩ := hm
          induction q using Quot.ind with
          | mk b_s =>
            rw [V'.W.pointsMap_mk, V_s.W.pointsMap_mk] at hq
            exact ClosedSubstack.mem_of_points_eq V_s.W
              ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨b_s.S, b_s.isSpecOfField, b_s.x.obj⟩
              hq.symm b_s.x.property) T ⟨x, hx⟩
    have hle2 : V_s.W ≤ V'.W := by
      intro T x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints V_s (V_s.W.inclusionOver X).left V'.W
        (fun b => by
          have hm : V_s.W.pointsMap (Quot.mk _ b) ∈ Set.range V'.W.pointsMap :=
            hRange_eq.symm ▸ ⟨Quot.mk _ b, rfl⟩
          obtain ⟨q, hq⟩ := hm
          induction q using Quot.ind with
          | mk b' =>
            rw [V_s.W.pointsMap_mk, V'.W.pointsMap_mk] at hq
            exact ClosedSubstack.mem_of_points_eq V'.W
              ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨b'.S, b'.isSpecOfField, b'.x.obj⟩
              hq.symm b'.x.property) T ⟨x, hx⟩
    exact integralClosedSubstack_eq_of_W_eq (le_antisymm hle1 hle2)
  -- Compute `D_s.dimension = k` using `reducedImageFactorization` + `finite_substack_dimension_eq`.
  have hDs_dim : D_s.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
    obtain ⟨V', -, -, r', -, hr'_comm, hr'_dense⟩ := reducedImageFactorization hSrc hX p_norm hp_norm D_s
    have hV'_eq : V' = V_s := hRedImg_eq_Vs V' r' hr'_comm hr'_dense
    subst V'
    exact (finite_substack_dimension_eq X V₀ a D_s V_s r' hr'_comm hr'_dense).trans hVs_dim
  -- Step 2: Prove the uniqueness clause for dimension-`k` `D` mapping into `V_s`.
  have hUnique : ∀ (D : IntegralClosedSubstack a.source),
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      (∀ (T : Scheme.{u}) (x : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
        V_s.W.objects.prop ⟨op T⟩
          ((((D.W.inclusionOver a.source).left.vcomp
            (a.nu.left.vcomp (V₀.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
      D = D_s := by
    intro D hD_dim hD_in_Vs
    obtain ⟨V', -, -, r', -, hr'_comm, hr'_dense⟩ := reducedImageFactorization hSrc hX p_norm hp_norm D
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V'.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X V_s.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver a.source D.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology D.W.toStack
    obtain ⟨er'⟩ := hr'_comm
    have hV'_le_Vs : V'.W ≤ V_s.W := by
      intro T x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints V' (V'.W.inclusionOver X).left V_s.W
        (fun b => by
          obtain ⟨ιV', hιV'_emb, hιV'_mk⟩ := V'.W.exists_isClosedEmbedding_points
          have hιV'_eq : ιV' = V'.W.pointsMap := funext (Quot.ind hιV'_mk)
          rw [hιV'_eq] at hιV'_emb
          let S_cl : Set (dmFiniteTypeProperStacks.points V'.W.toStack) :=
            V'.W.pointsMap ⁻¹' Set.range V_s.W.pointsMap
          have hS_cl : IsClosed S_cl := hιVs_emb.isClosed_range.preimage hιV'_emb.continuous
          have hSub : {y | ∃ c : StackFieldPoint D.W.toStack.toSchPseudofunctor,
                y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                  Quot.mk _ ⟨c.S, c.isSpecOfField, (r'.left.app ⟨op c.S⟩).toFunctor.obj c.x⟩)} ⊆ S_cl := by
            rintro _ ⟨c, rfl⟩
            show V'.W.pointsMap _ ∈ Set.range V_s.W.pointsMap
            have hpm : V'.W.pointsMap (Quot.mk _ ⟨c.S, c.isSpecOfField, (r'.left.app ⟨op c.S⟩).toFunctor.obj c.x⟩) =
                Quot.mk _ ⟨c.S, c.isSpecOfField,
                  ((V'.W.inclusionOver X).left.app ⟨op c.S⟩).toFunctor.obj
                    ((r'.left.app ⟨op c.S⟩).toFunctor.obj c.x)⟩ :=
              V'.W.pointsMap_mk c.S c.isSpecOfField ((r'.left.app ⟨op c.S⟩).toFunctor.obj c.x)
            rw [hpm]
            have hmem_Vs : V_s.W.objects.prop ⟨op c.S⟩
                (((V'.W.inclusionOver X).left.app ⟨op c.S⟩).toFunctor.obj
                  ((r'.left.app ⟨op c.S⟩).toFunctor.obj c.x)) := by
              have e_c : ((V'.W.inclusionOver X).left.app ⟨op c.S⟩).toFunctor.obj
                    ((r'.left.app ⟨op c.S⟩).toFunctor.obj c.x) ≅
                  (((D.W.inclusionOver a.source).left.vcomp (nuL.vcomp incV₀)).app ⟨op c.S⟩).toFunctor.obj c.x :=
                { hom := (er'.hom.as.app ⟨op c.S⟩).toNatTrans.app c.x
                  inv := (er'.inv.as.app ⟨op c.S⟩).toNatTrans.app c.x
                  hom_inv_id := congrArg (fun m => (m.as.app ⟨op c.S⟩).toNatTrans.app c.x) er'.hom_inv_id
                  inv_hom_id := congrArg (fun m => (m.as.app ⟨op c.S⟩).toNatTrans.app c.x) er'.inv_hom_id }
              have := V_s.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op c.S⟩
              exact (V_s.W.objects.prop ⟨op c.S⟩).prop_of_iso e_c.symm (hD_in_Vs c.S c.x)
            exact ⟨Quot.mk _ ⟨c.S, c.isSpecOfField,
              ⟨((V'.W.inclusionOver X).left.app ⟨op c.S⟩).toFunctor.obj
                ((r'.left.app ⟨op c.S⟩).toFunctor.obj c.x), hmem_Vs⟩⟩, rfl⟩
          have hS_univ : S_cl = Set.univ := by
            rw [← hS_cl.closure_eq]
            exact Set.eq_univ_of_subset (closure_mono hSub) hr'_dense.closure_eq
          have hb_mem : (show dmFiniteTypeProperStacks.points V'.W.toStack from Quot.mk _ b) ∈ S_cl := by
            rw [hS_univ]; trivial
          obtain ⟨q, hq⟩ := hb_mem
          induction q using Quot.ind with
          | mk b_s =>
            rw [V'.W.pointsMap_mk, V_s.W.pointsMap_mk] at hq
            exact ClosedSubstack.mem_of_points_eq V_s.W
              ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨b_s.S, b_s.isSpecOfField, b_s.x.obj⟩
              hq.symm b_s.x.property) T ⟨x, hx⟩
    have hV'_dim : V'.dimension = V_s.dimension := by
      rw [← finite_substack_dimension_eq X V₀ a D V' r' ⟨er'⟩ hr'_dense, hD_dim, hVs_dim]
    have hV'_fin : V_s.dimension < ⊤ := by
      rw [hVs_dim]
      change WithBot.some (Int.toNat k : ℕ∞) < WithBot.some (⊤ : ℕ∞)
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hV'_eq : V' = V_s :=
      closedSubstack_eq_of_le_of_dimension_le V' V_s hV'_le_Vs hV'_fin (le_of_eq hV'_dim.symm)
    subst V'
    -- Compare the generic points of `D` and `D_s`.
    obtain ⟨η_D, hη_D_gen⟩ := integral_points_generic D
    obtain ⟨fr', hfr'_cont, hfr'_mk⟩ := stackPoints_map_continuous r'.left
    have hfr'_η_gen : IsGenericPoint (fr' η_D) Set.univ := by
      have h1 : closure (Set.range fr') = Set.univ := by
        refine Set.eq_univ_of_subset (closure_mono ?_) hr'_dense.closure_eq
        rintro _ ⟨c, rfl⟩
        exact ⟨Quot.mk _ c, hfr'_mk c⟩
      have h2 : Set.range fr' ⊆ closure ({fr' η_D} : Set _) := by
        rintro _ ⟨p, rfl⟩
        exact ((hη_D_gen.specializes (Set.mem_univ p)).map hfr'_cont).mem_closure
      change closure ({fr' η_D} : Set _) = Set.univ
      exact Set.eq_univ_of_subset (closure_minimal h2 isClosed_closure) h1
    obtain ⟨η_Vs, hη_Vs⟩ : ∃ η_Vs : dmFiniteTypeProperStacks.points V_s.W.toStack,
        V_s.W.pointsMap η_Vs =
          V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s) :=
      hVs_gen.mem
    have hη_Vs_gen : IsGenericPoint η_Vs Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      simp only [Set.mem_univ, iff_true]
      exact hιVs_emb.isInducing.specializes_iff.mp (hη_Vs.symm ▸ hVs_gen.specializes ⟨y, rfl⟩)
    have hfr'_eq : fr' η_D = η_Vs :=
      stackPoints_generic_eq_qs_base (V_s.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X V_s) (fr' η_D) η_Vs hfr'_η_gen hη_Vs_gen
    have hD_pt_nu : fNu (D.W.pointsMap η_D) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s := by
      apply hιV₀_emb.injective
      rw [← hη_Vs, ← hfr'_eq]
      induction η_D using Quot.ind with
      | mk b =>
        have h1 : V_s.W.pointsMap (fr' (Quot.mk _ b)) =
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              ((V_s.W.inclusionOver X).left.app ⟨op b.S⟩).toFunctor.obj
                ((r'.left.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
          (congrArg V_s.W.pointsMap (hfr'_mk b)).trans
            (V_s.W.pointsMap_mk b.S b.isSpecOfField ((r'.left.app ⟨op b.S⟩).toFunctor.obj b.x))
        have h2 : V₀.W.pointsMap (fNu (D.W.pointsMap (Quot.mk _ b))) =
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (incV₀.app ⟨op b.S⟩).toFunctor.obj ((nuL.app ⟨op b.S⟩).toFunctor.obj b.x.obj)⟩ :=
          (congrArg (fun q => V₀.W.pointsMap (fNu q)) (D.W.pointsMap_mk b.S b.isSpecOfField b.x)).trans
            ((congrArg V₀.W.pointsMap (hfNu_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩)).trans
              (V₀.W.pointsMap_mk b.S b.isSpecOfField ((nuL.app ⟨op b.S⟩).toFunctor.obj b.x.obj)))
        refine h2.trans ((?_ : _ = _).trans h1.symm)
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (X.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          { hom := (er'.inv.as.app ⟨op b.S⟩).toNatTrans.app b.x
            inv := (er'.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x
            hom_inv_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er'.inv_hom_id
            inv_hom_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x) er'.hom_inv_id }
    have hgen_eq : D.W.pointsMap η_D = x_tilde_s :=
      section_case_norm_open_points_inj X V₀ a U_int q_int hq_int U_tilde π q_tilde
        hCart U_s hIsoUs fNu hfNu_scheme (hD_pt_nu.trans hx_tilde_nu.symm)
        (hx_tilde_nu.symm ▸ hu_s_Ω)
    obtain ⟨ιD, hιD_emb, hιD_mk⟩ := D.W.exists_isClosedEmbedding_points
    have hιD_eq : ιD = D.W.pointsMap := funext (Quot.ind hιD_mk)
    rw [hιD_eq] at hιD_emb
    have hRange_D : Set.range D.W.pointsMap = Set.range D_s.W.pointsMap := by
      have h1 : Set.range D.W.pointsMap = closure ({D.W.pointsMap η_D} : Set _) := by
        have hcl : closure ({D.W.pointsMap η_D} : Set _) ⊆ Set.range D.W.pointsMap :=
          hιD_emb.isClosed_range.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η_D, rfl⟩)
        refine Set.Subset.antisymm ?_ hcl
        rintro _ ⟨y, rfl⟩
        have hy : y ∈ closure ({η_D} : Set _) := by rw [hη_D_gen]; trivial
        have hcl2 := image_closure_subset_closure_image hιD_emb.continuous ⟨y, hy, rfl⟩
        rw [Set.image_singleton] at hcl2
        exact hcl2
      rw [h1, hgen_eq, hDs_gen]
    have hle1 : D.W ≤ D_s.W := by
      intro T x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints D (D.W.inclusionOver a.source).left D_s.W
        (fun b => by
          have hm : D.W.pointsMap (Quot.mk _ b) ∈ Set.range D_s.W.pointsMap :=
            hRange_D ▸ ⟨Quot.mk _ b, rfl⟩
          obtain ⟨q, hq⟩ := hm
          induction q using Quot.ind with
          | mk b_s =>
            rw [D.W.pointsMap_mk, D_s.W.pointsMap_mk] at hq
            exact ClosedSubstack.mem_of_points_eq D_s.W
              ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨b_s.S, b_s.isSpecOfField, b_s.x.obj⟩
              hq.symm b_s.x.property) T ⟨x, hx⟩
    have hle2 : D_s.W ≤ D.W := by
      intro T x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints D_s (D_s.W.inclusionOver a.source).left D.W
        (fun b => by
          have hm : D_s.W.pointsMap (Quot.mk _ b) ∈ Set.range D.W.pointsMap :=
            hRange_D.symm ▸ ⟨Quot.mk _ b, rfl⟩
          obtain ⟨q, hq⟩ := hm
          induction q using Quot.ind with
          | mk b' =>
            rw [D_s.W.pointsMap_mk, D.W.pointsMap_mk] at hq
            exact ClosedSubstack.mem_of_points_eq D.W
              ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨b'.S, b'.isSpecOfField, b'.x.obj⟩
              hq.symm b'.x.property) T ⟨x, hx⟩
    exact integralClosedSubstack_eq_of_W_eq (le_antisymm hle1 hle2)
  -- Step 3: Compute `cyclePushforward ... (single ⟨D_s, hDs_dim, hk⟩ 1) = single ⟨V_s, hVs_dim, hk⟩ 1`.
  refine ⟨D_s, hDs_dim, hDs_gen, hUnique, ?_⟩
  obtain ⟨V', r', d, -, hr'_comm, hr'_dense, hd, hpf_eq, -⟩ :=
    cyclePushforward_single_spec hSrc hX p_norm hp_norm k ⟨D_s, hDs_dim, hk⟩
  dsimp only at r' hr'_comm hr'_dense hd hpf_eq
  have hV'_eq : V' = V_s := hRedImg_eq_Vs V' r' hr'_comm hr'_dense
  subst V'
  have hd_eq : d = 1 :=
    section_case_norm_coarseDegree_one X V₀ a U_int q_int hq_int U_tilde π q_tilde
      hCart U_s hIsoUs u_s hu_s V_s hVs_le hVs_gen D_s hDs_gen r' hr'_comm d hd
  -- Show `genericStabilizerOrder a.source D_s = genericStabilizerOrder X V_s`.
  have hStab_eq : genericStabilizerOrder a.source D_s = genericStabilizerOrder X V_s := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver a.source D_s.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology D_s.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X V_s.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology V_s.W.toStack
    obtain ⟨U_D, i_D, f_D, hiD_imm, hfD_compat, hfD_dense, hcard_D⟩ :=
      Classical.epsilon_spec (genericStabilizerOrder_existsUnique a.source D_s).exists
    obtain ⟨U_V, i_V, f_V, hiV_imm, hfV_compat, hfV_dense, hcard_V⟩ :=
      Classical.epsilon_spec (genericStabilizerOrder_existsUnique X V_s).exists
    have hO1_open : IsOpen (Set.range f_D) :=
      representableOpenImmersion_points_range_isOpen i_D.left hiD_imm.2.2.2.2.2.2 f_D hfD_compat
    have hO1_ne : (Set.range f_D).Nonempty := by
      have := hfD_dense.nonempty
      exact Set.range_nonempty f_D
    have hOV_open : IsOpen (Set.range f_V) :=
      representableOpenImmersion_points_range_isOpen i_V.left hiV_imm.2.2.2.2.2.2 f_V hfV_compat
    have hOV_ne : (Set.range f_V).Nonempty := by
      have := hfV_dense.nonempty
      exact Set.range_nonempty f_V
    obtain ⟨fr', hfr'_cont, hfr'_mk⟩ := stackPoints_map_continuous r'.left
    have hO2_open : IsOpen (fr' ⁻¹' Set.range f_V) := hOV_open.preimage hfr'_cont
    have hO2_ne : (fr' ⁻¹' Set.range f_V).Nonempty := by
      have hdense_fr' : Dense (Set.range fr') := by
        refine Dense.mono ?_ hr'_dense
        rintro _ ⟨b, rfl⟩
        exact ⟨Quot.mk _ b, hfr'_mk b⟩
      obtain ⟨_, hpV, ⟨p, rfl⟩⟩ := hdense_fr'.inter_open_nonempty _ hOV_open hOV_ne
      exact ⟨p, hpV⟩
    have hO3_open : IsOpen ((fun p : dmFiniteTypeProperStacks.points D_s.W.toStack =>
        fNu (D_s.W.pointsMap p)) ⁻¹' Ω) :=
      hΩ_open.preimage (hfNu_cont.comp hιDs_emb.continuous)
    have hO3_ne : ((fun p : dmFiniteTypeProperStacks.points D_s.W.toStack =>
        fNu (D_s.W.pointsMap p)) ⁻¹' Ω).Nonempty :=
      ⟨η_Ds, by show fNu (D_s.W.pointsMap η_Ds) ∈ Ω; rw [hη_Ds, hx_tilde_nu]; exact hu_s_Ω⟩
    have hO12_open : IsOpen (Set.range f_D ∩ (fr' ⁻¹' Set.range f_V)) := hO1_open.inter hO2_open
    have hO12_ne : (Set.range f_D ∩ (fr' ⁻¹' Set.range f_V)).Nonempty := by
      rw [Set.inter_comm]
      exact (hO1_open.dense hO1_ne).inter_open_nonempty _ hO2_open hO2_ne
    obtain ⟨p, hp3, hp1, hp2⟩ :=
      (hO12_open.dense hO12_ne).inter_open_nonempty _ hO3_open hO3_ne
    obtain ⟨⟨S, hS, y⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨k0, hk0, ⟨eS⟩⟩ := id hS
    let : Field k0 := hk0.toField
    let L : Type u := AlgebraicClosure k0
    let φ : Spec (.of L) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap k0 L)) ≫ eS.inv
    let w : D_s.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩ :=
      (D_s.W.toStack.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj y
    have hclass : (show dmFiniteTypeProperStacks.points D_s.W.toStack from
        Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, w⟩) =
        Quot.mk _ ⟨S, hS, y⟩ :=
      Quot.sound ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, 𝟙 _, φ,
        ⟨(Cat.Hom.toNatIso (D_s.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (.of L)))))).app w⟩⟩
    obtain ⟨x_D, ⟨ex_D⟩⟩ := representableOpenImmersion_lift_field_point i_D.left
      hiD_imm.2.2.2.2.2.2 f_D hfD_compat L w (Set.mem_of_eq_of_mem hclass hp1)
    have hclass_V : (show dmFiniteTypeProperStacks.points V_s.W.toStack from
        Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩,
          (r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w⟩) ∈ Set.range f_V := by
      have h1 : fr' (show dmFiniteTypeProperStacks.points D_s.W.toStack from
            Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, w⟩) =
          Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩,
            (r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w⟩ :=
        hfr'_mk ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, w⟩
      exact Set.mem_of_eq_of_mem (h1.symm.trans (congrArg fr' hclass)) hp2
    obtain ⟨x_V, ⟨ex_V⟩⟩ := representableOpenImmersion_lift_field_point i_V.left
      hiV_imm.2.2.2.2.2.2 f_V hfV_compat L ((r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w) hclass_V
    -- Build `Aut w ≃* Aut (r' w)` using `section_case_norm_open_aut_equiv`.
    have hw_in_Ω : (show dmFiniteTypeProperStacks.points V₀.W.toStack from
        Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩,
          (nuL.app ⟨op (Spec (.of L))⟩).toFunctor.obj w.obj⟩) ∈ Ω := by
      have h1 : fNu (D_s.W.pointsMap (show dmFiniteTypeProperStacks.points D_s.W.toStack from
            Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, w⟩)) =
          Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩,
            (nuL.app ⟨op (Spec (.of L))⟩).toFunctor.obj w.obj⟩ :=
        (congrArg fNu (D_s.W.pointsMap_mk (Spec (.of L)) ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩ w)).trans
          (hfNu_mk ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, w.obj⟩)
      exact Set.mem_of_eq_of_mem (h1.symm.trans (congrArg (fun q => fNu (D_s.W.pointsMap q)) hclass)) hp3
    obtain ⟨eAut_nu⟩ := section_case_norm_open_aut_equiv X V₀ a U_int q_int hq_int U_tilde π q_tilde
      hCart U_s hIsoUs L w.obj hw_in_Ω
    obtain ⟨er'⟩ := hr'_comm
    let e_X : ((V_s.W.inclusionOver X).left.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w) ≅
        (incV₀.app ⟨op (Spec (.of L))⟩).toFunctor.obj ((nuL.app ⟨op (Spec (.of L))⟩).toFunctor.obj w.obj) :=
      { hom := (er'.hom.as.app ⟨op (Spec (.of L))⟩).toNatTrans.app w
        inv := (er'.inv.as.app ⟨op (Spec (.of L))⟩).toNatTrans.app w
        hom_inv_id := congrArg (fun m => (m.as.app ⟨op (Spec (.of L))⟩).toNatTrans.app w) er'.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨op (Spec (.of L))⟩).toNatTrans.app w) er'.inv_hom_id }
    let eAut_incD : Aut w ≃ Aut w.obj :=
      { toFun := fun α => Aut.of ⟨α.asIso.hom.hom, α.asIso.inv.hom,
          congrArg InducedCategory.Hom.hom α.asIso.hom_inv_id,
          congrArg InducedCategory.Hom.hom α.asIso.inv_hom_id⟩
        invFun := fun β => Aut.of ⟨ObjectProperty.homMk β.asIso.hom, ObjectProperty.homMk β.asIso.inv,
          InducedCategory.hom_ext β.asIso.hom_inv_id, InducedCategory.hom_ext β.asIso.inv_hom_id⟩
        left_inv := fun _ => Aut.ext (Iso.ext (InducedCategory.hom_ext rfl))
        right_inv := fun _ => Aut.ext (Iso.ext rfl) }
    let eAut_incV₀ : Aut ((nuL.app ⟨op (Spec (.of L))⟩).toFunctor.obj w.obj) ≃
        Aut ((incV₀.app ⟨op (Spec (.of L))⟩).toFunctor.obj ((nuL.app ⟨op (Spec (.of L))⟩).toFunctor.obj w.obj)) :=
      { toFun := fun α => Aut.of ⟨α.asIso.hom.hom, α.asIso.inv.hom,
          congrArg InducedCategory.Hom.hom α.asIso.hom_inv_id,
          congrArg InducedCategory.Hom.hom α.asIso.inv_hom_id⟩
        invFun := fun β => Aut.of ⟨ObjectProperty.homMk β.asIso.hom, ObjectProperty.homMk β.asIso.inv,
          InducedCategory.hom_ext β.asIso.hom_inv_id, InducedCategory.hom_ext β.asIso.inv_hom_id⟩
        left_inv := fun _ => Aut.ext (Iso.ext (InducedCategory.hom_ext rfl))
        right_inv := fun _ => Aut.ext (Iso.ext rfl) }
    let eAut_incVs : Aut ((V_s.W.inclusionOver X).left.app ⟨op (Spec (.of L))⟩ |>.toFunctor.obj
          ((r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w)) ≃
        Aut ((r'.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj w) :=
      { toFun := fun β => Aut.of ⟨ObjectProperty.homMk β.asIso.hom, ObjectProperty.homMk β.asIso.inv,
          InducedCategory.hom_ext β.asIso.hom_inv_id, InducedCategory.hom_ext β.asIso.inv_hom_id⟩
        invFun := fun α => Aut.of ⟨α.asIso.hom.hom, α.asIso.inv.hom,
          congrArg InducedCategory.Hom.hom α.asIso.hom_inv_id,
          congrArg InducedCategory.Hom.hom α.asIso.inv_hom_id⟩
        left_inv := fun _ => Aut.ext (Iso.ext rfl)
        right_inv := fun _ => Aut.ext (Iso.ext (InducedCategory.hom_ext rfl)) }
    let autEquivOfIso : ∀ {C : Type (u + 1)} [Category.{u} C] {A B : C}, (A ≅ B) → Aut A ≃ Aut B :=
      fun h =>
        { toFun := fun e => Aut.of (h.symm ≪≫ e.asIso ≪≫ h)
          invFun := fun e => Aut.of (h ≪≫ e.asIso ≪≫ h.symm)
          left_inv := fun e => Aut.ext (Iso.ext (by simp))
          right_inv := fun e => Aut.ext (Iso.ext (by simp)) }
    let eAut_all : Aut ((i_D.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x_D) ≃
        Aut ((i_V.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x_V) :=
      ((autEquivOfIso ex_D).trans
        (eAut_incD.trans
          (eAut_nu.toEquiv.trans
            (eAut_incV₀.trans
              ((autEquivOfIso e_X.symm).trans
                (eAut_incVs.trans (autEquivOfIso ex_V.symm)))))))
    have hD_card := (hcard_D L x_D).2
    have hV_card := (hcard_V L x_V).2
    change Classical.epsilon _ = Classical.epsilon _
    rw [← hD_card, ← hV_card]
    exact Nat.card_congr eAut_all
  rw [hpf_eq ⟨hVs_dim, hk⟩, hd_eq, hStab_eq]
  have hpos : (genericStabilizerOrder X V_s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (genericStabilizerOrder_pos X V_s))
  rw [Nat.cast_one, one_mul, div_self hpos]

end HodgeAtoms.Stack
