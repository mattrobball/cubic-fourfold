module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import TauCeti.Topology.Spectral.Quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Hironaka.Scheme.Smooth.EtaleCover
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_fibre_generic_lifts_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Generic points of `Z` lying over the Noetherian affine base neighbourhood `B₀` are
unique: two scheme points of `Z` that are generic and whose structural images lie over
`B₀` define the same point of `Z`. The proof presents `Z` by a finite-type atlas over
`B₀`, covers the compact set of points over `B₀` by finitely many affine opens of an
étale atlas, forms the self-product relation scheme by Noetherian stratification, and
reads uniqueness in the spectral quotient topology. -/
theorem genericPoint_eq_of_mem_base {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X : StackOver B} (Z : IntegralClosedSubstack X) (B0o : B.affineOpens)
    (hB0noeth : IsNoetherian B0o.1.toScheme) :
    ∀ {T T' : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T)
      (t' : StackInGroupoids.Hom (schemeStack T') Z.W.toStack) (x' : T'),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x') Set.univ →
      ((Z.W.toStackOver X).str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) x ∈ Set.range B0o.1.ι →
      ((Z.W.toStackOver X).str ((t'.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))) x' ∈ Set.range B0o.1.ι →
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x' =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x := by
  let B0 : Scheme.{u} := B0o.1.toScheme
  let ιB0 : B0 ⟶ B := B0o.1.ι
  haveI : IsNoetherian B0 := hB0noeth
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let 𝒵 : StackOver B := Z.W.toStackOver X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points 𝒵.X) :=
    dmFiniteTypeProperStacks.pointsTopology 𝒵.X
  obtain ⟨hZalg, AZ, hAZqc, hAZlft⟩ := (closedSubstack_inherits_stack_properties X Z).2.2
  let sAZ : AZ.U ⟶ B := 𝒵.atlasStr AZ
  let U0 : Scheme.{u} := (sAZ ⁻¹ᵁ B0o.1).toScheme
  let incl0 : U0 ⟶ AZ.U := (sAZ ⁻¹ᵁ B0o.1).ι
  have hrange0 : Set.range (incl0 ≫ sAZ) ⊆ Set.range ιB0 := by
    intro b hb
    obtain ⟨a, rfl⟩ := hb
    rw [Scheme.Hom.comp_apply]
    exact ⟨⟨sAZ (incl0 a), a.2⟩, rfl⟩
  let sU0 : U0 ⟶ B0 := IsOpenImmersion.lift ιB0 (incl0 ≫ sAZ) hrange0
  have hsU0fac : sU0 ≫ ιB0 = incl0 ≫ sAZ := IsOpenImmersion.lift_fac ιB0 _ _
  let p0 : StackInGroupoids.Hom (schemeStack U0) Z.W.toStack :=
    (schemeStackMap incl0).vcomp AZ.map
  let f0 : U0 → dmFiniteTypeProperStacks.points Z.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U0 p0
  have hf0_eq : ∀ a : U0, f0 a = dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map (incl0 a) := by
    intro a
    show StackPoints.ofScheme ((schemeStackMap incl0).vcomp AZ.map) a = _
    rw [schemeStackMap_def]
    exact StackPoints.ofScheme_precomp AZ.map incl0 a
  have hf0_fun : f0 = (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map) ∘ incl0 :=
    funext hf0_eq
  have hf0_cont : Continuous f0 := by
    rw [hf0_fun]
    exact (points_atlas_and_space_agreement.2 AZ).1.comp incl0.continuous
  have hf0_open : IsOpenMap f0 := by
    rw [hf0_fun]
    exact (points_atlas_and_space_agreement.2 AZ).2.1.comp
      (sAZ ⁻¹ᵁ B0o.1).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  let S0set : Set (dmFiniteTypeProperStacks.points Z.W.toStack) := f0 '' Set.univ
  have hS0open : IsOpen S0set := hf0_open _ isOpen_univ
  have hmemS0_of_base : ∀ {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (t : T),
      (𝒵.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) t ∈ Set.range ιB0 →
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T c t ∈ S0set := by
    intro T c t ht
    obtain ⟨aA, haA⟩ := (points_atlas_and_space_agreement.2 AZ).2.2
      (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T c t)
    have haA_mem : sAZ aA ∈ Set.range ιB0 := by
      have e1 : sAZ aA = (𝒵.str ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩))) aA := rfl
      rw [e1, aux_hstr_of_point_eq AZ.map aA c t haA]
      exact ht
    have haA_mem' : sAZ aA ∈ B0o.1 := by
      obtain ⟨⟨x, hx⟩, hxeq⟩ := haA_mem
      rw [← hxeq]
      exact hx
    refine ⟨⟨aA, ?_⟩, Set.mem_univ _, ?_⟩
    · show sAZ aA ∈ B0o.1
      exact haA_mem'
    · exact (hf0_eq ⟨aA, haA_mem'⟩).trans haA
  have hU0spec : TauCeti.IsLocallySpectralSpace U0 := by
    rw [TauCeti.isLocallySpectralSpace_iff]
    intro x
    obtain ⟨_, ⟨Vopen, hVaff, rfl⟩, hxV, _⟩ :=
      U0.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    haveI : IsAffine (Scheme.Opens.toScheme Vopen) := hVaff
    exact ⟨Vopen, Vopen.isOpen, hxV,
      @Topology.IsOpenEmbedding.spectralSpace
        ↥(Scheme.Opens.toScheme Vopen)
        ↥(Spec Γ(Scheme.Opens.toScheme Vopen, ⊤)) _ _ _
        ({ } : SpectralSpace (PrimeSpectrum Γ(Scheme.Opens.toScheme Vopen, ⊤)))
        (Scheme.Opens.toScheme Vopen).isoSpec.hom.homeomorph.symm.compactSpace
        (Scheme.Opens.toScheme Vopen).isoSpec.hom.homeomorph.isOpenEmbedding⟩
  let 𝒜 : StackOver B := ⟨schemeStack AZ.U, schemeStackMap sAZ⟩
  have h𝒵dm : IsDeligneMumford 𝒵.X := (closedSubstack_inherits_stack_properties X Z).1
  have h𝒵sep : dmFiniteTypeProperStacks.IsSeparatedStack 𝒵 :=
    (closedSubstack_inherits_stack_properties X Z).2.1
  have h𝒜dm : IsDeligneMumford 𝒜.X := schemeStack_isDeligneMumford AZ.U
  have h𝒜ft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒜 := by
    refine ⟨(schemeStack_isDeligneMumford AZ.U).isAlgebraicStack,
      ⟨AZ.U, schemeStackMap (𝟙 AZ.U), ?_, ?_⟩, ?_, ?_⟩
    · exact repEtale_to_repSmooth _ (by
        rw [HodgeAtoms.schemeStackMap_def]
        exact schemeMap_isRepresentableWith (𝟙 AZ.U) (by infer_instance))
    · exact aux_hrep_surj_schemeStackMap (𝟙 AZ.U) (by infer_instance)
    · exact hAZqc
    · exact hAZlft
  let chartA : StackOver.Hom 𝒜 𝒵 := StackOver.Hom.mk' AZ.map (by
    intro T x
    obtain ⟨⟨g⟩⟩ := x
    have hobj : (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ AZ.U))) =
        ((schemeStackMap g).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) := by
      apply pt_injective (P := yoneda.obj AZ.U) (T := T)
      change g = 𝟙 T ≫ g
      exact (Category.id_comp g).symm
    rw [hobj]
    calc 𝒵.str ((AZ.map.app (.mk (op T))).toFunctor.obj
          (((schemeStackMap g).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
        = g ≫ 𝒵.str ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩)) :=
          aux_hchart_str (𝒳 := 𝒵) AZ.map g
      _ = 𝒜.str ⟨⟨g⟩⟩ := rfl)
  let 𝒭 : StackOver B := StackOver.twoFibreProduct chartA chartA
  have h𝒭dm : IsDeligneMumford 𝒭.X :=
    dmStackFibreProduct_isDeligneMumford chartA.left chartA.left h𝒜dm h𝒵dm h𝒜dm
  have h𝒭ft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒭 :=
    ⟨h𝒭dm.isAlgebraicStack,
      twoFibreProduct_existsFiniteAtlas chartA chartA h𝒵dm h𝒵sep h𝒜ft h𝒜ft⟩
  -- Finite subcover of the compact set of points over `B₀` by affine opens of an étale atlas.
  have hfin_cover : ∀ (𝒳 : StackOver B), IsDeligneMumford 𝒳.X →
      dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 →
      ∃ (U : Scheme.{u}) (pU : StackInGroupoids.Hom (schemeStack U) 𝒳.X),
        IsRepresentableWith (HoldsViaSome @Etale) pU ∧
        IsRepresentableWith (HoldsViaSome @Surjective) pU ∧
        ∃ (K : Set (dmFiniteTypeProperStacks.points 𝒳.X))
          (_ : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology 𝒳.X) K)
          (s : Finset {W : U.affineOpens //
            (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0}),
          (∀ ξ ∈ K, ∃ i ∈ s, ∃ u : U, u ∈ (i.1 : Set U) ∧
            dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU u = ξ) ∧
          (∀ {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (t : T),
            (𝒳.str ((c.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) t ∈ Set.range ιB0 →
            dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T c t ∈ K) := by
    intro 𝒳 h𝒳dm h𝒳ft
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points 𝒳.X) :=
      dmFiniteTypeProperStacks.pointsTopology 𝒳.X
    obtain ⟨hAlg, A0, hA0qc, hA0lft⟩ := h𝒳ft
    obtain ⟨U, pU, hpU_E, hpU_S⟩ := h𝒳dm.exists_etale_atlas
    let AU : SmoothAtlas 𝒳.X.toSchPseudofunctor := ⟨U, pU, repEtale_to_repSmooth pU hpU_E, hpU_S⟩
    haveI : QuasiCompact (𝒳.atlasStr A0) := hA0qc
    have hιB0open : IsOpen (Set.range ιB0) := IsOpenImmersion.isOpen_range (f := B0o.1.ι)
    let K : Set (dmFiniteTypeProperStacks.points 𝒳.X) :=
      dmFiniteTypeProperStacks.pointOfScheme 𝒳.X A0.U A0.map ''
        ((𝒳.atlasStr A0) ⁻¹' Set.range ιB0)
    have hKcompact : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology 𝒳.X) K :=
      (QuasiCompact.isCompact_preimage _ hιB0open (isCompact_range ιB0.continuous)).image
        (points_atlas_and_space_agreement.2 A0).1
    have hcover : ∀ ξ ∈ K, ∃ (W : U.affineOpens),
        (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0 ∧
        ξ ∈ dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU '' (W : Set U) := by
      intro ξ hξ
      obtain ⟨aA0, haA0mem, haA0eq⟩ : ∃ a ∈ ((𝒳.atlasStr A0) ⁻¹' Set.range ιB0),
          dmFiniteTypeProperStacks.pointOfScheme 𝒳.X A0.U A0.map a = ξ := hξ
      obtain ⟨u, hu⟩ := (points_atlas_and_space_agreement.2 AU).2.2 ξ
      have hu_mem : u ∈ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0 := by
        show (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) u ∈ Set.range ιB0
        rw [aux_hstr_of_point_eq pU u A0.map aA0 (hu.trans haA0eq.symm)]
        exact haA0mem
      obtain ⟨_, ⟨Wopen, hWaff, rfl⟩, huW, hWsub⟩ :=
        U.isBasis_affineOpens.exists_subset_of_mem_open hu_mem
          ((𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).continuous.isOpen_preimage _
            hιB0open)
      exact ⟨⟨Wopen, hWaff⟩, hWsub, ⟨u, huW, hu⟩⟩
    obtain ⟨s, hscover⟩ := hKcompact.elim_finite_subcover
      (fun i : {W : U.affineOpens // (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0} =>
        dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU '' (i.1 : Set U))
      (fun i => (points_atlas_and_space_agreement.2 AU).2.1 _ i.1.1.isOpen)
      (by
        intro ξ hξ
        obtain ⟨W, hWsub, hξW⟩ := hcover ξ hξ
        exact Set.mem_iUnion.mpr ⟨⟨W, hWsub⟩, hξW⟩)
    refine ⟨U, pU, hpU_E, hpU_S, K, hKcompact, s, ?_, ?_⟩
    · intro ξ hξ
      have hξ' := hscover hξ
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hξ'
      obtain ⟨i, hi, u, huW, hu⟩ := hξ'
      exact ⟨i, hi, u, huW, hu⟩
    · intro T c t ht
      obtain ⟨aA0, haA0⟩ := (points_atlas_and_space_agreement.2 A0).2.2
        (dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T c t)
      refine ⟨aA0, ?_, haA0⟩
      show (𝒳.atlasStr A0) aA0 ∈ Set.range ιB0
      rw [show (𝒳.atlasStr A0) aA0 =
          (𝒳.str ((A0.map.app (.mk (op A0.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A0.U ⟶ A0.U)) from ⟨⟨𝟙 A0.U⟩⟩))) aA0 from rfl,
        aux_hstr_of_point_eq A0.map aA0 c t haA0]
      exact ht
  obtain ⟨U𝒭, p𝒭, hp𝒭_E, hp𝒭_S, K𝒭, hK𝒭compact, s𝒭, hs𝒭cover, hK𝒭mem⟩ :=
    hfin_cover 𝒭 h𝒭dm h𝒭ft
  let Rfam : s𝒭 → Scheme.{u} := fun i => i.1.1.1.toScheme
  let Rincl : ∀ i : s𝒭, Rfam i ⟶ U𝒭 := fun i => i.1.1.1.ι
  let R0 : Scheme.{u} := Limits.sigmaObj Rfam
  let φ𝒭 : R0 ⟶ U𝒭 := Limits.Sigma.desc Rincl
  obtain ⟨A𝒭, hA𝒭qc, hA𝒭lft⟩ := h𝒭ft.exists_atlas
  let AU𝒭 : SmoothAtlas 𝒭.X.toSchPseudofunctor := ⟨U𝒭, p𝒭, repEtale_to_repSmooth p𝒭 hp𝒭_E, hp𝒭_S⟩
  haveI : LocallyOfFiniteType (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) :=
    finite_type_atlas_lft_transfer 𝒭 h𝒭ft.isAlgebraicStack A𝒭 AU𝒭 hA𝒭lft
  haveI : IsLocallyNoetherian U𝒭 :=
    LocallyOfFiniteType.isLocallyNoetherian (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩)))
  have hRnoeth : ∀ i : s𝒭, IsNoetherian (Rfam i) := by
    intro i
    have : IsLocallyNoetherian (Rfam i) := by infer_instance
    have : CompactSpace (Rfam i) := by
      haveI : IsAffine (Scheme.Opens.toScheme i.1.1.1) := i.1.1.2
      exact Scheme.compactSpace_of_isAffine _
    exact AlgebraicGeometry.IsNoetherian.mk
  have hR0noeth : IsNoetherian R0 := by
    haveI : ∀ i : s𝒭, CompactSpace (Rfam i) := fun i => by
      haveI : IsAffine (Scheme.Opens.toScheme i.1.1.1) := i.1.1.2
      exact Scheme.compactSpace_of_isAffine _
    haveI : IsLocallyNoetherian R0 := by
      apply isLocallyNoetherian_of_affine_cover
        (S := fun i : s𝒭 => ⟨Scheme.Hom.opensRange (Limits.Sigma.ι Rfam i),
          isAffineOpen_opensRange _⟩)
      · exact Scheme.OpenCover.iSup_opensRange (sigmaOpenCover Rfam)
      · intro i
        haveI : IsNoetherian (Rfam i) := hRnoeth i
        haveI : IsAffine (Rfam i) := i.1.1.2
        haveI : IsNoetherianRing Γ(Rfam i, ⊤) :=
          IsLocallyNoetherian.component_noetherian (X := Rfam i) ⟨⊤, isAffineOpen_top _⟩
        apply isNoetherianRing_of_ringEquiv (R := Γ(Rfam i, ⊤))
        apply CategoryTheory.Iso.commRingCatIsoToRingEquiv
        exact IsOpenImmersion.ΓIsoTop (Limits.Sigma.ι Rfam i)
    haveI : CompactSpace R0 := by
      haveI : ∀ i : s𝒭, CompactSpace (Rfam i) := fun i => by
        haveI : IsAffine (Scheme.Opens.toScheme i.1.1.1) := i.1.1.2
        exact ((Scheme.Opens.toScheme i.1.1.1).isoSpec.hom.homeomorph.symm).compactSpace
      refine ⟨?_⟩
      have hunion : (Set.univ : Set R0) = ⋃ i ∈ Finset.univ, Set.range (Limits.Sigma.ι Rfam i) := by
        have h := Scheme.OpenCover.iSup_opensRange (sigmaOpenCover Rfam)
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, true_and]
        have hx : x ∈ (⨆ i, Scheme.Hom.opensRange (Limits.Sigma.ι Rfam i)) := by
          have hx0 : x ∈ (⊤ : R0.Opens) := Set.mem_univ x
          rw [← h] at hx0
          exact hx0
        rw [TopologicalSpace.Opens.mem_iSup] at hx
        obtain ⟨i, hi⟩ := hx
        exact ⟨fun _ => ⟨i, trivial, hi⟩, fun _ => Set.mem_univ x⟩
      rw [hunion]
      exact Finset.isCompact_biUnion _ fun i _ =>
        isCompact_range (Limits.Sigma.ι Rfam i).continuous
    exact AlgebraicGeometry.IsNoetherian.mk
  haveI : IsNoetherian R0 := hR0noeth
  let e1' : U𝒭 ⟶ AZ.U := yoneda.preimage (homOfStrongTrans
    (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)))
  let e2' : U𝒭 ⟶ AZ.U := yoneda.preimage (homOfStrongTrans
    (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)))
  have hpt_fst : ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).app
        (.mk (op U𝒭))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩) =
      (show ULift.{u + 1} (Discrete (U𝒭 ⟶ AZ.U)) from ⟨⟨e1'⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op U𝒭)).injective
    change (homOfStrongTrans (p𝒭.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left))).app
        (op U𝒭) (𝟙 U𝒭) = e1'
    rw [← yoneda.map_preimage (homOfStrongTrans (p𝒭.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)))]
    exact Category.id_comp e1'
  have hpt_snd : ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).app
        (.mk (op U𝒭))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩) =
      (show ULift.{u + 1} (Discrete (U𝒭 ⟶ AZ.U)) from ⟨⟨e2'⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op U𝒭)).injective
    change (homOfStrongTrans (p𝒭.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left))).app
        (op U𝒭) (𝟙 U𝒭) = e2'
    rw [← yoneda.map_preimage (homOfStrongTrans (p𝒭.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)))]
    exact Category.id_comp e2'
  have hpt_eq_fst : ∀ r : R0,
      dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e1')) r =
        dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r) := by
    intro r
    rw [aux_hrep_eq, aux_hrep_eq]
    refine Quot.sound ⟨Spec (R0.residueField r),
      ⟨R0.residueField r, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (φ𝒭.residueFieldMap r), ⟨?_⟩⟩
    have hmorph : 𝟙 _ ≫ R0.fromSpecResidueField r ≫ (φ𝒭 ≫ e1') =
        Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r) ≫ e1' := by
      calc 𝟙 _ ≫ R0.fromSpecResidueField r ≫ (φ𝒭 ≫ e1')
          = (R0.fromSpecResidueField r ≫ φ𝒭) ≫ e1' := by
            rw [Category.id_comp, ← Category.assoc]
        _ = (Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r)) ≫ e1' := by
            rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        _ = Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r) ≫ e1' := by
            rw [Category.assoc]
    erw [hpt_fst]
    exact eqToIso (congrArg (fun m : Spec (R0.residueField r) ⟶ AZ.U =>
      (show ULift.{u + 1} (Discrete (Spec (R0.residueField r) ⟶ AZ.U)) from ⟨⟨m⟩⟩)) hmorph)
  have hpt_eq_snd : ∀ r : R0,
      dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e2')) r =
        dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r) := by
    intro r
    rw [aux_hrep_eq, aux_hrep_eq]
    refine Quot.sound ⟨Spec (R0.residueField r),
      ⟨R0.residueField r, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (φ𝒭.residueFieldMap r), ⟨?_⟩⟩
    have hmorph : 𝟙 _ ≫ R0.fromSpecResidueField r ≫ (φ𝒭 ≫ e2') =
        Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r) ≫ e2' := by
      calc 𝟙 _ ≫ R0.fromSpecResidueField r ≫ (φ𝒭 ≫ e2')
          = (R0.fromSpecResidueField r ≫ φ𝒭) ≫ e2' := by
            rw [Category.id_comp, ← Category.assoc]
        _ = (Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r)) ≫ e2' := by
            rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        _ = Spec.map (φ𝒭.residueFieldMap r) ≫ U𝒭.fromSpecResidueField (φ𝒭 r) ≫ e2' := by
            rw [Category.assoc]
    erw [hpt_snd]
    exact eqToIso (congrArg (fun m : Spec (R0.residueField r) ⟶ AZ.U =>
      (show ULift.{u + 1} (Discrete (Spec (R0.residueField r) ⟶ AZ.U)) from ⟨⟨m⟩⟩)) hmorph)
  have he1'range : Set.range (φ𝒭 ≫ e1') ⊆ Set.range incl0 := by
    intro b hb
    obtain ⟨r, rfl⟩ := hb
    rw [Scheme.Hom.comp_apply]
    obtain ⟨i, ri, rfl⟩ := (sigmaOpenCover Rfam).exists_eq r
    have hφr : φ𝒭 (Limits.Sigma.ι Rfam i ri) = Rincl i ri :=
      by exact congrFun (congrArg (fun f : Rfam i ⟶ U𝒭 => (f : Rfam i → U𝒭)) (Limits.Sigma.ι_comp_desc Rincl i)) ri
    have hmem : φ𝒭 (Limits.Sigma.ι Rfam i ri) ∈ (i.1.1.1 : Set U𝒭) := by
      change φ𝒭 (Limits.Sigma.ι Rfam i ri) ∈ (i.1.1.1 : Set U𝒭)
      rw [hφr]
      exact ri.2
    refine ⟨⟨e1' (φ𝒭 (Limits.Sigma.ι Rfam i ri)), ?_⟩, rfl⟩
    show sAZ (e1' (φ𝒭 (Limits.Sigma.ι Rfam i ri))) ∈ B0o.1
    have e1 : sAZ (e1' (φ𝒭 (Limits.Sigma.ι Rfam i ri))) =
        (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) := by
      have step1 : (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) =
          (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) := rfl
      rw [step1, hpt_fst]
      rfl
    rw [e1]
    have hmem2 := i.1.2 hmem
    obtain ⟨⟨x, hx⟩, hxeq⟩ := hmem2
    rw [← hxeq]
    exact hx
  let e1 : R0 ⟶ U0 := IsOpenImmersion.lift incl0 (φ𝒭 ≫ e1') he1'range
  have he2'range : Set.range (φ𝒭 ≫ e2') ⊆ Set.range incl0 := by
    intro b hb
    obtain ⟨r, rfl⟩ := hb
    rw [Scheme.Hom.comp_apply]
    obtain ⟨i, ri, rfl⟩ := (sigmaOpenCover Rfam).exists_eq r
    have hφr : φ𝒭 (Limits.Sigma.ι Rfam i ri) = Rincl i ri :=
      by exact congrFun (congrArg (fun f : Rfam i ⟶ U𝒭 => (f : Rfam i → U𝒭)) (Limits.Sigma.ι_comp_desc Rincl i)) ri
    have hmem : φ𝒭 (Limits.Sigma.ι Rfam i ri) ∈ (i.1.1.1 : Set U𝒭) := by
      change φ𝒭 (Limits.Sigma.ι Rfam i ri) ∈ (i.1.1.1 : Set U𝒭)
      rw [hφr]
      exact ri.2
    refine ⟨⟨e2' (φ𝒭 (Limits.Sigma.ι Rfam i ri)), ?_⟩, rfl⟩
    show sAZ (e2' (φ𝒭 (Limits.Sigma.ι Rfam i ri))) ∈ B0o.1
    have e1 : sAZ (e2' (φ𝒭 (Limits.Sigma.ι Rfam i ri))) =
        (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) := by
      have step1 : (𝒭.str ((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) =
          (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) := rfl
      have step2 : (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) =
          (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) (φ𝒭 (Limits.Sigma.ι Rfam i ri)) := by
        have e1 : (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) =
            𝒵.str ((chartA.left.app (.mk (op U𝒭))).toFunctor.obj
              (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) :=
          (chartA.str_app _ _).symm
        have e2 : (𝒜.str (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) =
            𝒵.str ((chartA.left.app (.mk (op U𝒭))).toFunctor.obj
              (((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
                chartA.left chartA.left)).app (.mk (op U𝒭))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩))) :=
          (chartA.str_app _ _).symm
        rw [e1, e2]
        exact congrArg (fun g : U𝒭 ⟶ B => g (φ𝒭 (Limits.Sigma.ι Rfam i ri)))
          (StacksBridge.mrStr_eq_of_hom 𝒵 (((p𝒭.app (.mk (op U𝒭))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U𝒭 ⟶ U𝒭)) from ⟨⟨𝟙 U𝒭⟩⟩)).iso).hom)
      rw [step1, step2, hpt_snd]
      rfl
    rw [e1]
    have hmem2 := i.1.2 hmem
    obtain ⟨⟨x, hx⟩, hxeq⟩ := hmem2
    rw [← hxeq]
    exact hx
  let e2 : R0 ⟶ U0 := IsOpenImmersion.lift incl0 (φ𝒭 ≫ e2') he2'range
  obtain ⟨φfst_𝒭, hφfst_𝒭_cont, hφfst_𝒭_mk⟩ := exists_continuous_points_map_mk
    (show StackInGroupoids.Hom (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)
  obtain ⟨φsnd_𝒭, hφsnd_𝒭_cont, hφsnd_𝒭_mk⟩ := exists_continuous_points_map_mk
    (show StackInGroupoids.Hom (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)
  obtain ⟨φchart, hφchart_cont, hφchart_mk⟩ := exists_continuous_points_map_mk chartA.left
  have hcompat1 : ∀ r : R0, f0 (e1 r) = dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
      ((schemeStackMap φ𝒭).vcomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left)) r := by
    intro r
    have hfac : incl0 (e1 r) = e1' (φ𝒭 r) := by
      have h : incl0 (e1 r) = e1' (φ𝒭 r) :=
        congrFun (congrArg (fun f : R0 ⟶ AZ.U => (f : R0 → AZ.U))
          (IsOpenImmersion.lift_fac incl0 (φ𝒭 ≫ e1') he1'range)) r
      exact h
    have s1 : f0 (e1 r) = dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map (e1' (φ𝒭 r)) := by
      rw [hf0_eq, hfac]
    have s2 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map (e1' (φ𝒭 r)) =
        StackPoints.ofScheme ((schemeStackMap (φ𝒭 ≫ e1')).vcomp AZ.map) r := by
      show StackPoints.ofScheme AZ.map (e1' (φ𝒭 r)) = _
      erw [schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp AZ.map (φ𝒭 ≫ e1') r).symm
    have s3 : StackPoints.ofScheme ((schemeStackMap (φ𝒭 ≫ e1')).vcomp AZ.map) r =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap (φ𝒭 ≫ e1')).vcomp chartA.left) r := rfl
    have s4 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap (φ𝒭 ≫ e1')).vcomp chartA.left) r =
        φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e1')) r) :=
      (aux_hφ_gen chartA.left φchart hφchart_mk (schemeStackMap (φ𝒭 ≫ e1')) r).symm
    have s5 : φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e1')) r) =
        φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)) :=
      congrArg φchart (hpt_eq_fst r)
    have s6 : φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U𝒭
          ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
            chartA.left) (φ𝒭 r) :=
      aux_hφ_gen chartA.left φchart hφchart_mk
        (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)
    have s7 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U𝒭
          ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
            chartA.left) (φ𝒭 r) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap φ𝒭).vcomp
            ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
              chartA.left)) r := by
      show _ = StackPoints.ofScheme ((schemeStackMap φ𝒭).vcomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left)) r
      erw [schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left) φ𝒭 r).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  have hcompat2 : ∀ r : R0, f0 (e2 r) = dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
      ((schemeStackMap φ𝒭).vcomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left)) r := by
    intro r
    have hfac : incl0 (e2 r) = e2' (φ𝒭 r) := by
      have h : incl0 (e2 r) = e2' (φ𝒭 r) :=
        congrFun (congrArg (fun f : R0 ⟶ AZ.U => (f : R0 → AZ.U))
          (IsOpenImmersion.lift_fac incl0 (φ𝒭 ≫ e2') he2'range)) r
      exact h
    have s1 : f0 (e2 r) = dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map (e2' (φ𝒭 r)) := by
      rw [hf0_eq, hfac]
    have s2 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack AZ.U AZ.map (e2' (φ𝒭 r)) =
        StackPoints.ofScheme ((schemeStackMap (φ𝒭 ≫ e2')).vcomp AZ.map) r := by
      show StackPoints.ofScheme AZ.map (e2' (φ𝒭 r)) = _
      erw [schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp AZ.map (φ𝒭 ≫ e2') r).symm
    have s3 : StackPoints.ofScheme ((schemeStackMap (φ𝒭 ≫ e2')).vcomp AZ.map) r =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap (φ𝒭 ≫ e2')).vcomp chartA.left) r := rfl
    have s4 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap (φ𝒭 ≫ e2')).vcomp chartA.left) r =
        φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e2')) r) :=
      (aux_hφ_gen chartA.left φchart hφchart_mk (schemeStackMap (φ𝒭 ≫ e2')) r).symm
    have s5 : φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e2')) r) =
        φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)) :=
      congrArg φchart (hpt_eq_snd r)
    have s6 : φchart (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
          (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U𝒭
          ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
            chartA.left) (φ𝒭 r) :=
      aux_hφ_gen chartA.left φchart hφchart_mk
        (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 r)
    have s7 : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U𝒭
          ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
            chartA.left) (φ𝒭 r) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack R0
          ((schemeStackMap φ𝒭).vcomp
            ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
              chartA.left)) r := by
      show _ = StackPoints.ofScheme ((schemeStackMap φ𝒭).vcomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left)) r
      erw [schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp
        ((p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)).vcomp
          chartA.left) φ𝒭 r).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  let epair : R0 → U0 × U0 := fun r => (e1 r, e2 r)
  have hrel_image : epair '' Set.univ = {q : U0 × U0 | f0 q.1 = f0 q.2} := by
    apply Set.Subset.antisymm
    · rintro q ⟨r, -, rfl⟩
      show f0 (e1 r) = f0 (e2 r)
      rw [hcompat1, hcompat2, aux_hrep_eq, aux_hrep_eq]
      refine Quot.sound ⟨Spec (R0.residueField r),
        ⟨R0.residueField r, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (LocallyDiscrete.mk (op (Spec (R0.residueField r)))))).app _ ≪≫
        (Z.W.toStack.toSchPseudofunctor.map (R0.fromSpecResidueField r).op.toLoc).toFunctor.mapIso
          ((((schemeStackMap φ𝒭).vcomp p𝒭).app (.mk (op R0))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (R0 ⟶ R0)) from ⟨⟨𝟙 R0⟩⟩)).iso ≪≫
        (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (LocallyDiscrete.mk (op (Spec (R0.residueField r)))))).symm.app _
    · rintro ⟨a, b⟩ hq
      have hrel := (stackPoints_exact (A := Z.W.toStack)
        (a := ⟨Spec (AZ.U.residueField (incl0 a)),
          ⟨AZ.U.residueField (incl0 a), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Z.W.toStack.toSchPseudofunctor.map
            (AZ.U.fromSpecResidueField (incl0 a)).op.toLoc).toFunctor.obj
            ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩))⟩)
        (b := ⟨Spec (AZ.U.residueField (incl0 b)),
          ⟨AZ.U.residueField (incl0 b), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Z.W.toStack.toSchPseudofunctor.map
            (AZ.U.fromSpecResidueField (incl0 b)).op.toLoc).toFunctor.obj
            ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩))⟩)).mp
        ((hf0_eq a).symm.trans ((show f0 a = f0 b from hq).trans (hf0_eq b)))
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hrel
      let obj_a : 𝒜.X.toSchPseudofunctor.obj (.mk (op L)) :=
        (show ULift.{u + 1} (Discrete (L ⟶ AZ.U)) from
          ⟨⟨i ≫ AZ.U.fromSpecResidueField (incl0 a)⟩⟩)
      let obj_b : 𝒜.X.toSchPseudofunctor.obj (.mk (op L)) :=
        (show ULift.{u + 1} (Discrete (L ⟶ AZ.U)) from
          ⟨⟨j ≫ AZ.U.fromSpecResidueField (incl0 b)⟩⟩)
      have iso_a : (chartA.left.app (.mk (op L))).toFunctor.obj obj_a ≅
          (Z.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((Z.W.toStack.toSchPseudofunctor.map
              (AZ.U.fromSpecResidueField (incl0 a)).op.toLoc).toFunctor.obj
              ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩))) := by
        refine eqToIso (congrArg (chartA.left.app (.mk (op L))).toFunctor.obj ?_) ≪≫
          (Cat.Hom.toNatIso (chartA.left.naturality
            (i ≫ AZ.U.fromSpecResidueField (incl0 a)).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapComp
            (AZ.U.fromSpecResidueField (incl0 a)).op.toLoc i.op.toLoc)).app _
        exact congrArg (fun g : L ⟶ AZ.U =>
          (show ULift.{u + 1} (Discrete (L ⟶ AZ.U)) from ⟨⟨g⟩⟩))
          (Category.id_comp (i ≫ AZ.U.fromSpecResidueField (incl0 a)))
      have iso_b : (chartA.left.app (.mk (op L))).toFunctor.obj obj_b ≅
          (Z.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            ((Z.W.toStack.toSchPseudofunctor.map
              (AZ.U.fromSpecResidueField (incl0 b)).op.toLoc).toFunctor.obj
              ((AZ.map.app (.mk (op AZ.U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (AZ.U ⟶ AZ.U)) from ⟨⟨𝟙 AZ.U⟩⟩))) := by
        refine eqToIso (congrArg (chartA.left.app (.mk (op L))).toFunctor.obj ?_) ≪≫
          (Cat.Hom.toNatIso (chartA.left.naturality
            (j ≫ AZ.U.fromSpecResidueField (incl0 b)).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapComp
            (AZ.U.fromSpecResidueField (incl0 b)).op.toLoc j.op.toLoc)).app _
        exact congrArg (fun g : L ⟶ AZ.U =>
          (show ULift.{u + 1} (Discrete (L ⟶ AZ.U)) from ⟨⟨g⟩⟩))
          (Category.id_comp (j ≫ AZ.U.fromSpecResidueField (incl0 b)))
      let pairObj : 𝒭.X.toSchPseudofunctor.obj (.mk (op L)) :=
        ⟨obj_a, obj_b, iso_a ≪≫ e ≪≫ iso_b.symm⟩
      obtain ⟨lL⟩ := (isSpecOfField_subsingleton hL).2
      have hξK : (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) ∈ K𝒭 := by
        rw [← aux_hofScheme_pointTrans hL pairObj lL]
        apply hK𝒭mem
        have h1 : ((pointTrans 𝒭.X.toSchPseudofunctor L pairObj).app (.mk (op L))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩) =
            (𝒭.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj pairObj := rfl
        rw [h1, StacksBridge.str_pullback]
        change (𝒭.str pairObj) lL ∈ Set.range ιB0
        have h2 : (𝒜.str obj_a) lL = sAZ (incl0 a) := by
          show ((i ≫ AZ.U.fromSpecResidueField (incl0 a)) ≫ sAZ) lL = sAZ (incl0 a)
          simp [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        have h3 : (𝒭.str pairObj) lL = (𝒜.str obj_a) lL := rfl
        rw [h3, h2]
        exact ⟨sU0 a, by exact congrFun (congrArg (fun f : U0 ⟶ B => (f : U0 → B)) hsU0fac) a⟩
      obtain ⟨i𝒭, hi𝒭, ri, hri_mem, hri_eq⟩ := hs𝒭cover _ hξK
      have hφr : φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) = Rincl ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)) :=
        congrFun (congrArg (fun f : Rfam ⟨i𝒭, hi𝒭⟩ ⟶ U𝒭 => (f : Rfam ⟨i𝒭, hi𝒭⟩ → U𝒭)) (Limits.Sigma.ι_comp_desc Rincl ⟨i𝒭, hi𝒭⟩)) (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))
      have hfac1 : incl0 (e1 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) = e1' ri := by
        calc incl0 (e1 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))))
            = (φ𝒭 ≫ e1') (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) :=
              congrFun (congrArg (fun f : R0 ⟶ AZ.U => (f : R0 → AZ.U))
                (IsOpenImmersion.lift_fac incl0 (φ𝒭 ≫ e1') he1'range))
                (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))
          _ = e1' (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) := rfl
          _ = e1' ri := congrArg e1' hφr
      have hfac2 : incl0 (e2 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) = e2' ri := by
        calc incl0 (e2 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))))
            = (φ𝒭 ≫ e2') (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) :=
              congrFun (congrArg (fun f : R0 ⟶ AZ.U => (f : R0 → AZ.U))
                (IsOpenImmersion.lift_fac incl0 (φ𝒭 ≫ e2') he2'range))
                (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))
          _ = e2' (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) := rfl
          _ = e2' ri := congrArg e2' hφr
      have hpt1 : StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (e1' ri) =
          StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 a) := by
        have s1 : StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (e1' ri) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e1'))
                (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) := by
          show _ = StackPoints.ofScheme
            ((schemeStackMap φ𝒭).vcomp ((schemeStackMap e1').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)))
            (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))
          exact (StackPoints.ofScheme_precomp
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) e1' ri).symm.trans
            ((congrArg (fun x => StackPoints.ofScheme ((schemeStackMap e1').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)) x)
              hφr.symm).trans
            (StackPoints.ofScheme_precomp ((schemeStackMap e1').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)) φ𝒭
              (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))).symm)
        have s2 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e1'))
              (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) :=
          hpt_eq_fst _
        have s3 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) ri :=
          congrArg (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
            (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left))) hφr
        have s4 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) ri =
            φfst_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X U𝒭 p𝒭 ri) :=
          (aux_hφ_gen (show StackInGroupoids.Hom
              (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)
            φfst_𝒭 hφfst_𝒭_mk p𝒭 ri).symm
        have s5 : φfst_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X U𝒭 p𝒭 ri) =
            φfst_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) := by
          rw [hri_eq]
        have s6 : φfst_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) =
            StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 a) := by
          have stepX : φfst_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X L
              (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL) =
              dmFiniteTypeProperStacks.pointOfScheme 𝒜.X L
                ((pointTrans 𝒭.X.toSchPseudofunctor L pairObj).vcomp
                  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) lL :=
            aux_hφ_gen (show StackInGroupoids.Hom
                (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
              TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)
              φfst_𝒭 hφfst_𝒭_mk (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL
          have e1 : φfst_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) =
              φfst_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X L
                (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL) :=
            congrArg φfst_𝒭 (aux_hofScheme_pointTrans (𝒳 := 𝒭.X) hL pairObj lL).symm
          rw [e1, stepX]
          show dmFiniteTypeProperStacks.pointOfScheme 𝒜.X L
              ((pointTrans 𝒭.X.toSchPseudofunctor L pairObj).vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} chartA.left chartA.left)) lL =
            dmFiniteTypeProperStacks.pointOfScheme (schemeStack AZ.U) AZ.U
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 a)
          rw [aux_hrep_eq, aux_hrep_eq]
          have hpt : (i ≫ AZ.U.fromSpecResidueField (incl0 a)) lL = incl0 a := by
            rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
          have hmorph : L.fromSpecResidueField lL ≫ (i ≫ AZ.U.fromSpecResidueField (incl0 a)) =
              (Spec.map ((i ≫ AZ.U.fromSpecResidueField (incl0 a)).residueFieldMap lL) ≫
                Spec.map (AZ.U.residueFieldCongr hpt).symm.hom) ≫
                AZ.U.fromSpecResidueField (incl0 a) ≫ 𝟙 AZ.U := by
            simp only [Category.assoc, Category.comp_id,
              Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
              Scheme.residueFieldCongr_symm, Scheme.residueFieldCongr_fromSpecResidueField,
              Spec.map_comp]
          refine Quot.sound ⟨Spec (L.residueField lL),
            ⟨L.residueField lL, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
            Spec.map ((i ≫ AZ.U.fromSpecResidueField (incl0 a)).residueFieldMap lL) ≫
              Spec.map (AZ.U.residueFieldCongr hpt).symm.hom, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso ((schemeStack AZ.U).toSchPseudofunctor.mapId
              (.mk (op (Spec (L.residueField lL)))))).app _ ≪≫
            eqToIso (congrArg (fun m : Spec (L.residueField lL) ⟶ AZ.U =>
              (show ULift.{u + 1} (Discrete (Spec (L.residueField lL) ⟶ AZ.U)) from ⟨⟨m⟩⟩)) hmorph)
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      have hpt2 : StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (e2' ri) =
          StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 b) := by
        have s1 : StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (e2' ri) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e2'))
                (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) := by
          show _ = StackPoints.ofScheme
            ((schemeStackMap φ𝒭).vcomp ((schemeStackMap e2').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)))
            (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))
          exact (StackPoints.ofScheme_precomp
            (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) e2' ri).symm.trans
            ((congrArg (fun x => StackPoints.ofScheme ((schemeStackMap e2').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)) x)
              hφr.symm).trans
            (StackPoints.ofScheme_precomp ((schemeStackMap e2').vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor)) φ𝒭
              (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))).symm)
        have s2 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X R0 (schemeStackMap (φ𝒭 ≫ e2'))
              (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩))) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) :=
          hpt_eq_snd _
        have s3 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) (φ𝒭 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) =
            dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) ri :=
          congrArg (dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
            (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left))) hφr
        have s4 : dmFiniteTypeProperStacks.pointOfScheme 𝒜.X U𝒭
              (p𝒭.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) ri =
            φsnd_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X U𝒭 p𝒭 ri) :=
          (aux_hφ_gen (show StackInGroupoids.Hom
              (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)
            φsnd_𝒭 hφsnd_𝒭_mk p𝒭 ri).symm
        have s5 : φsnd_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X U𝒭 p𝒭 ri) =
            φsnd_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) := by
          rw [hri_eq]
        have s6 : φsnd_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) =
            StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 b) := by
          have stepX : φsnd_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X L
              (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL) =
              dmFiniteTypeProperStacks.pointOfScheme 𝒜.X L
                ((pointTrans 𝒭.X.toSchPseudofunctor L pairObj).vcomp
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) lL :=
            aux_hφ_gen (show StackInGroupoids.Hom
                (twoFibreProductStack chartA.left chartA.left) 𝒜.X from
              TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)
              φsnd_𝒭 hφsnd_𝒭_mk (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL
          have e1 : φsnd_𝒭 (show dmFiniteTypeProperStacks.points 𝒭.X from Quot.mk _ ⟨L, hL, pairObj⟩) =
              φsnd_𝒭 (dmFiniteTypeProperStacks.pointOfScheme 𝒭.X L
                (pointTrans 𝒭.X.toSchPseudofunctor L pairObj) lL) :=
            congrArg φsnd_𝒭 (aux_hofScheme_pointTrans (𝒳 := 𝒭.X) hL pairObj lL).symm
          rw [e1, stepX]
          show dmFiniteTypeProperStacks.pointOfScheme 𝒜.X L
              ((pointTrans 𝒭.X.toSchPseudofunctor L pairObj).vcomp
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} chartA.left chartA.left)) lL =
            dmFiniteTypeProperStacks.pointOfScheme (schemeStack AZ.U) AZ.U
              (Pseudofunctor.StrongTrans.id (schemeStack AZ.U).toSchPseudofunctor) (incl0 b)
          rw [aux_hrep_eq, aux_hrep_eq]
          have hpt : (j ≫ AZ.U.fromSpecResidueField (incl0 b)) lL = incl0 b := by
            rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
          have hmorph : L.fromSpecResidueField lL ≫ (j ≫ AZ.U.fromSpecResidueField (incl0 b)) =
              (Spec.map ((j ≫ AZ.U.fromSpecResidueField (incl0 b)).residueFieldMap lL) ≫
                Spec.map (AZ.U.residueFieldCongr hpt).symm.hom) ≫
                AZ.U.fromSpecResidueField (incl0 b) ≫ 𝟙 AZ.U := by
            simp only [Category.assoc, Category.comp_id,
              Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
              Scheme.residueFieldCongr_symm, Scheme.residueFieldCongr_fromSpecResidueField,
              Spec.map_comp]
          refine Quot.sound ⟨Spec (L.residueField lL),
            ⟨L.residueField lL, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
            Spec.map ((j ≫ AZ.U.fromSpecResidueField (incl0 b)).residueFieldMap lL) ≫
              Spec.map (AZ.U.residueFieldCongr hpt).symm.hom, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso ((schemeStack AZ.U).toSchPseudofunctor.mapId
              (.mk (op (Spec (L.residueField lL)))))).app _ ≪≫
            eqToIso (congrArg (fun m : Spec (L.residueField lL) ⟶ AZ.U =>
              (show ULift.{u + 1} (Discrete (Spec (L.residueField lL) ⟶ AZ.U)) from ⟨⟨m⟩⟩)) hmorph)
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      refine ⟨Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)), Set.mem_univ _, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        show incl0 (e1 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) = incl0 a
        rw [hfac1]
        exact aux_hpid_inj hpt1
      · apply Subtype.ext
        show incl0 (e2 (Limits.Sigma.ι Rfam ⟨i𝒭, hi𝒭⟩ (⟨ri, hri_mem⟩ : ↥(Rfam ⟨i𝒭, hi𝒭⟩)))) = incl0 b
        rw [hfac2]
        exact aux_hpid_inj hpt2
  have hR0spec : TauCeti.IsLocallySpectralSpace R0 := by
    rw [TauCeti.isLocallySpectralSpace_iff]
    intro x
    obtain ⟨_, ⟨Vopen, hVaff, rfl⟩, hxV, _⟩ :=
      R0.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    haveI : IsAffine (Scheme.Opens.toScheme Vopen) := hVaff
    exact ⟨Vopen, Vopen.isOpen, hxV,
      @Topology.IsOpenEmbedding.spectralSpace
        ↥(Scheme.Opens.toScheme Vopen)
        ↥(Spec Γ(Scheme.Opens.toScheme Vopen, ⊤)) _ _ _
        ({ } : SpectralSpace (PrimeSpectrum Γ(Scheme.Opens.toScheme Vopen, ⊤)))
        (Scheme.Opens.toScheme Vopen).isoSpec.hom.homeomorph.symm.compactSpace
        (Scheme.Opens.toScheme Vopen).isoSpec.hom.homeomorph.isOpenEmbedding⟩
  have hepair_cont : Continuous epair :=
    (e1.continuous.prodMk e2.continuous)
  have hepair_spectral : IsSpectralMap epair := by
    haveI : TopologicalSpace.NoetherianSpace R0 := AlgebraicGeometry.IsNoetherian.noetherianSpace
    exact ⟨hepair_cont, fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hepair_locallySpectral : TauCeti.IsLocallySpectralMap epair := by
    haveI : TopologicalSpace.NoetherianSpace R0 := AlgebraicGeometry.IsNoetherian.noetherianSpace
    refine TauCeti.IsLocallySpectralMap.of_isSpectralMap_restrict hepair_cont fun U V hUV _ _ _ _ => ?_
    exact ⟨(hepair_cont.comp continuous_subtype_val).codRestrict (fun x => hUV x.2), fun _ _ _ =>
      TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hR : TauCeti.IsLocallyProConstructible {q : U0 × U0 | f0 q.1 = f0 q.2} := by
    rw [← hrel_image]
    exact TauCeti.isLocallyProConstructible_univ.image hR0spec hepair_locallySpectral hepair_spectral
  have hs_open : IsOpenMap (fun q : {q : U0 × U0 // (Setoid.ker f0).r q.1 q.2} => q.val.1) := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨⟨⟨a', b⟩, hab⟩, haW, rfl⟩
    obtain ⟨O, hOopen, rfl⟩ := isOpen_induced_iff.mp hW
    have hmemO : (a', b) ∈ O := haW
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hOopen.mem_nhds hmemO)
    obtain ⟨A0, hAA0, hA0open, haA0⟩ := mem_nhds_iff.mp hA
    obtain ⟨B0, hBB0, hB0open, hbB0⟩ := mem_nhds_iff.mp hB
    refine mem_nhds_iff.mpr ⟨A0 ∩ f0 ⁻¹' (f0 '' B0), ?_,
      hA0open.inter (hf0_cont.isOpen_preimage _ (hf0_open _ hB0open)),
      ⟨haA0, ⟨b, hbB0, hab.symm⟩⟩⟩
    rintro a' ⟨ha'A, hb'⟩
    obtain ⟨b', hb'B, hb'eq⟩ := hb'
    exact ⟨⟨(a', b'), hb'eq.symm⟩, hAB ⟨hAA0 ha'A, hBB0 hb'B⟩, rfl⟩
  haveI : T0Space (Quotient (Setoid.ker f0)) :=
    TauCeti.t0Space_quotient hU0spec hR (TauCeti.generalizingMap_fst_of_isOpenMap hU0spec hR hs_open)
  haveI : T0Space S0set := by
    let f0' : U0 → S0set := Set.codRestrict f0 S0set (fun a => ⟨a, Set.mem_univ a, rfl⟩)
    have hf0'_cont : Continuous f0' := hf0_cont.codRestrict _
    have hf0'_surj : Function.Surjective f0' := by
      rintro ⟨η, hη⟩
      obtain ⟨a, -, rfl⟩ := hη
      exact ⟨a, rfl⟩
    let eQ : Quotient (Setoid.ker f0) → S0set :=
      Quotient.lift f0' (fun a b h => Subtype.ext h)
    have heQ_bij : Function.Bijective eQ := by
      constructor
      · intro x y hxy
        induction x using Quotient.inductionOn with | _ a =>
        induction y using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (Subtype.ext_iff.mp hxy)
      · rintro ⟨η, hη⟩
        obtain ⟨a, -, rfl⟩ := hη
        exact ⟨Quotient.mk _ a, rfl⟩
    have heQ_cont : Continuous eQ := hf0'_cont.quotient_lift _
    have heQ_open : IsOpenMap eQ := by
      intro W hW
      have h1 : IsOpen ((Quotient.mk (Setoid.ker f0)) ⁻¹' W) :=
        isQuotientMap_quot_mk.isOpen_preimage.mpr hW
      have h2 : IsOpen (f0 '' ((Quotient.mk (Setoid.ker f0)) ⁻¹' W)) := hf0_open _ h1
      have h3 : (Subtype.val : S0set → dmFiniteTypeProperStacks.points Z.W.toStack) '' (eQ '' W) =
          f0 '' ((Quotient.mk (Setoid.ker f0)) ⁻¹' W) := by
        ext η
        constructor
        · rintro ⟨ξ, ⟨x, hxW, rfl⟩, rfl⟩
          obtain ⟨a, rfl⟩ := Quotient.exists_rep x
          exact ⟨a, hxW, rfl⟩
        · rintro ⟨a, haW, rfl⟩
          exact ⟨eQ (Quotient.mk _ a), ⟨Quotient.mk _ a, haW, rfl⟩, rfl⟩
      exact (hS0open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen).mpr (h3 ▸ h2)
    exact (⟨heQ_cont, heQ_open, heQ_bij⟩ : IsHomeomorph eQ).homeomorph.symm.isEmbedding.t0Space
  have hgen_eq_of_mem : ∀ η1 η2 : dmFiniteTypeProperStacks.points Z.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) η1 Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) η2 Set.univ →
      η1 ∈ S0set → η2 ∈ S0set → η1 = η2 := by
    intro η1 η2 h1 h2 hm1 hm2
    have e1 : @IsGenericPoint ↥S0set _ ⟨η1, hm1⟩ Set.univ := by
      have hc1 : closure ({η1} : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) = Set.univ := h1
      rw [IsGenericPoint]
      apply Set.ext
      rintro ⟨x, hx⟩
      rw [closure_subtype, Set.image_singleton, hc1]
      exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
    have e2 : @IsGenericPoint ↥S0set _ ⟨η2, hm2⟩ Set.univ := by
      have hc2 : closure ({η2} : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) = Set.univ := h2
      rw [IsGenericPoint]
      apply Set.ext
      rintro ⟨x, hx⟩
      rw [closure_subtype, Set.image_singleton, hc2]
      exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
    have hsub : (⟨η1, hm1⟩ : S0set) = ⟨η2, hm2⟩ := e1.eq e2
    exact congrArg Subtype.val hsub
  intro T T' t x t' x' hg hg' hb hb'
  exact hgen_eq_of_mem _ _ hg' hg (hmemS0_of_base t' x' hb') (hmemS0_of_base t x hb)

end HodgeAtoms.Stack
