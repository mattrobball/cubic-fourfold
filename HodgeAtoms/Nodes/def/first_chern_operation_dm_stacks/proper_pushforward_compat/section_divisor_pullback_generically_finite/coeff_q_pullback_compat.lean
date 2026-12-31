module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat_aux
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalized_divisor_tensor_power_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.comp_mk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat_aux
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat_aux2
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.representative_compare
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.unit_underlying_heq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.of_pointwise
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_section_pair_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackChartSectionTranspose
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_local_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [local irreducible] rationalSectionPullback rationalSectionRepresentative.pullback

theorem coeffQPointsData
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (hφ : φ = factor.left)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left)))) :
    ∃ (fV : dmFiniteTypeProperStacks.points aV.source.X →
        dmFiniteTypeProperStacks.points V.W.toStack)
    (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fV)
    (hfVEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aV.source.X) (x : T),
        fV (dmFiniteTypeProperStacks.pointOfScheme aV.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t aV.nu.left) x)
    (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) (fV ⁻¹' A))
    (fW : dmFiniteTypeProperStacks.points aW.source.X →
        dmFiniteTypeProperStacks.points W.W.toStack)
    (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fW)
    (hfWEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
        fW (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t aW.nu.left) x)
    (hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (fW ⁻¹' A))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
        dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
        qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
            (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A)),
      fV ∘ qPts = fPts ∘ fW
 := by
  obtain ⟨fV, ⟨hfV, hfVEq⟩, -⟩ := points_map_continuous_existsUnique
    (aV.nu.left : StackInGroupoids.Hom aV.source.X V.W.toStack)
  have hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) (fV ⁻¹' A) :=
    fun A hOpen hDense => normalization_points_dense_preimage Y V aV fV hfV hfVEq A hOpen hDense
  obtain ⟨fW, ⟨hfW, hfWEq⟩, -⟩ := points_map_continuous_existsUnique
    (aW.nu.left : StackInGroupoids.Hom aW.source.X W.W.toStack)
  have hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (fW ⁻¹' A) :=
    fun A hOpen hDense => normalization_points_dense_preimage X W aW fW hfW hfWEq A hOpen hDense
  obtain ⟨qPts, hqPts, hqPtsEq⟩ := points_map_continuous q.left
  have hfWmap : fW = stackPointsMap aW.nu.left := by
    apply points_map_unique aW.nu.left hfWEq
    intro T t x
    simpa only [dmFiniteTypeProperStacks_pointOfScheme] using
      stackPointsMap_ofScheme_comp t aW.nu.left x
  have hfVmap : fV = stackPointsMap aV.nu.left := by
    apply points_map_unique aV.nu.left hfVEq
    intro T t x
    simpa only [dmFiniteTypeProperStacks_pointOfScheme] using
      stackPointsMap_ofScheme_comp t aV.nu.left x
  have hqmap : qPts = stackPointsMap q.left := by
    apply points_map_unique q.left hqPtsEq
    intro T t x
    simpa only [dmFiniteTypeProperStacks_pointOfScheme] using
      stackPointsMap_ofScheme_comp t q.left x
  have hfmap : fPts = stackPointsMap φ := by
    apply points_map_unique φ hfPtsEq
    intro T t x
    simpa only [dmFiniteTypeProperStacks_pointOfScheme] using
      stackPointsMap_ofScheme_comp t φ x
  have hsquare : fV ∘ qPts = fPts ∘ fW := by
    rw [hfVmap, hqmap, hfmap, hfWmap, hφ]
    have hleft := stackPointsMap_comp_of_iso q.left aV.nu.left
      (aW.nu.left.vcomp factor.left) hqcomm.some.symm
    have hright := stackPointsMap_comp_of_iso aW.nu.left factor.left
      (aW.nu.left.vcomp factor.left) (Iso.refl _)
    exact hleft.trans hright.symm
  have hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aV.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aV.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    let j := Classical.choose (points_map_continuous aV.birationalOpenMap.left)
    have hjEq := (Classical.choose_spec (points_map_continuous aV.birationalOpenMap.left)).2
    have hEq : ∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aV.nu.left
          aV.birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence := by
      intro b
      exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
        aV.birationalProjectionEquivalence b.unop
    intro A hAOpen hADense
    obtain ⟨B, hBOpen, hBDense, _, hBA⟩ := birational_open_dense_descent
      aV.sourceWhole.isDeligneMumford hVDM aV.birationalOpenImmersion.2.1
      aV.nu.left aV.birationalOpenMap.left aV.birationalOpenImmersion.2.2.2.2.2.2 hEq
      fV hfV hfVEq j hjEq aV.birationalDense A hAOpen hADense
    have hpreOpen : IsOpen (fPts ⁻¹' B) := hfPts.isOpen_preimage B hBOpen
    have hpreDense : Dense (fPts ⁻¹' B) := hPullDense B hBOpen hBDense
    have hsourceDense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (fW ⁻¹' (fPts ⁻¹' B)) :=
      normalization_points_dense_preimage X W aW fW hfW hfWEq _ hpreOpen hpreDense
    apply @Dense.mono _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) _ _ ?_ hsourceDense
    intro x hx
    apply hBA
    change fV (qPts x) ∈ B
    have hsquareX : fV (qPts x) = fPts (fW x) := congrFun hsquare x
    exact hsquareX.symm ▸ hx
  exact ⟨fV, hfV, hfVEq, hPullV, fW, hfW, hfWEq, hPullW, qPts, hqPts, hqPtsEq, hPullQ,
    hsquare⟩


/-- Two section-pair factorizations around the square `νW ≫ φ ≅ q ≫ νV`, obtained by restricting
one section pair along `c`, differ exactly by whiskering with `e⁻¹`. -/
private theorem coeffQ_pair_compare {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (φ : StackInGroupoids.Hom B A) (νW : StackInGroupoids.Hom C B)
    (νV : StackInGroupoids.Hom D A) (q : StackInGroupoids.Hom C D)
    (e : @Iso (C.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (νW.vcomp φ) (q.vcomp νV))
    (V₀ : AlgebraicSpaceEtaleObject A.toSchPseudofunctor)
    {W' W'' : AlgebraicSpaceEtaleObject C.toSchPseudofunctor} (c : W'' ⟶ W')
    (τ : (sectionPairPresheaf (q.vcomp νV) V₀ hA hC).obj (op W'))
    (U₁ : AlgebraicSpaceEtaleObject B.toSchPseudofunctor)
    (s₁ : (sectionPairPresheaf φ V₀ hA hB).obj (op U₁))
    (t₁ : (sectionPairPresheaf νW U₁ hB hC).obj (op W''))
    (U₂ : AlgebraicSpaceEtaleObject D.toSchPseudofunctor)
    (s₂ : (sectionPairPresheaf νV V₀ hA hD).obj (op U₂))
    (t₂ : (sectionPairPresheaf q U₂ hD hC).obj (op W''))
    (ht₁ : etaleCompositeSectionPair φ νW hA hB hC V₀ U₁ W'' s₁ t₁ =
      (sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).map c.op
        ⟨τ.1, τ.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v e.symm⟩)
    (ht₂ : etaleCompositeSectionPair νV q hA hD hC V₀ U₂ W'' s₂ t₂ =
      (sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ) :
    etaleCompositeSectionPair φ νW hA hB hC V₀ U₁ W'' s₁ t₁ =
      ⟨(etaleCompositeSectionPair νV q hA hD hC V₀ U₂ W'' s₂ t₂).1,
        (etaleCompositeSectionPair νV q hA hD hC V₀ U₂ W'' s₂ t₂).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W''.v e.symm⟩ := by
  rw [ht₁, ht₂]
  obtain ⟨β, hβ⟩ := etaleTwoCellSectionPairIso hA hC e.symm
  have hβ₁ : ((β.hom.app V₀).hom.app (op W')) τ =
      ⟨τ.1, τ.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v e.symm⟩ :=
    hβ V₀ W' τ
  have hnat : (β.hom.app V₀).hom.app (op W'')
        ((sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ) =
      (sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).map c.op
        ((β.hom.app V₀).hom.app (op W') τ) :=
    ConcreteCategory.congr_hom ((β.hom.app V₀).hom.naturality c.op) τ
  have hβ₂ : (β.hom.app V₀).hom.app (op W'')
      ((sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ) =
      ⟨((sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ).1,
        ((sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W''.v e.symm⟩ :=
    hβ V₀ W'' ((sectionPairPresheaf (q.vcomp νV) V₀ hA hC).map c.op τ)
  have hstep₁ :
      (sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).map c.op
          ⟨τ.1, τ.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v e.symm⟩ =
        (sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).map c.op
          ((β.hom.app V₀).hom.app (op W') τ) :=
    congrArg ((sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).map c.op) hβ₁.symm
  exact hstep₁.trans (hnat.symm.trans hβ₂)

/-- Two successive étale section pullbacks of a representative's section are heterogeneously the
section of the twice-pulled representative. -/
private theorem coeffQ_iterPullback_heq {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X F)
    (fPts : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Y)
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme Y T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T (Pseudofunctor.StrongTrans.vcomp t f) x)
    (hfDense : ∀ S : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) (fPts ⁻¹' S))
    (gPts : dmFiniteTypeProperStacks.points Z → dmFiniteTypeProperStacks.points Y)
    (hgPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z)
      (dmFiniteTypeProperStacks.pointsTopology Y) gPts)
    (hgPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z) (x : T),
      gPts (dmFiniteTypeProperStacks.pointOfScheme Z T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t g) x)
    (hgDense : ∀ S : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z) (gPts ⁻¹' S))
    (V₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V₀ hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W))
    (hOrig : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V₀.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) V₀.v) x ∈ r.1.1)
    (hU : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ U.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) U.v) x ∈
        (rationalSectionRepresentative.pullback f hY hX F fPts hfPts hfPtsEq hfDense r).1.1)
    (hW : ∀ (T : Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme Z T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x ∈
        (rationalSectionRepresentative.pullback g hZ hY (rationalSectionPullbackTarget f hY hX F)
          gPts hgPts hgPtsEq hgDense
          (rationalSectionRepresentative.pullback f hY hX F fPts hfPts hfPtsEq hfDense r)).1.1) :
    HEq (etaleSectionPullback g hY hZ
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
          (rationalSectionPullbackTarget f hY hX F)) U W t
        (etaleSectionPullback f hX hY
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj F) V₀ U s
          (r.2.1 (op ⟨V₀, hOrig⟩))))
      ((rationalSectionRepresentative.pullback g hZ hY (rationalSectionPullbackTarget f hY hX F)
          gPts hgPts hgPtsEq hgDense
          (rationalSectionRepresentative.pullback f hY hX F fPts hfPts hfPtsEq hfDense r)).2.1
        (op ⟨W, hW⟩)) := by
  have stageA := etaleSectionPullback_pullback_heq hX hY f F r fPts hfPts hfPtsEq hfDense
    V₀ U s hOrig hU
  have stageB := etaleSectionPullback_pullback_heq hY hZ g
    (rationalSectionPullbackTarget f hY hX F)
    (rationalSectionRepresentative.pullback f hY hX F fPts hfPts hfPtsEq hfDense r)
    gPts hgPts hgPtsEq hgDense U W t hU hW
  have hcong : HEq (etaleSectionPullback g hY hZ
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
          (rationalSectionPullbackTarget f hY hX F)) U W t
        (etaleSectionPullback f hX hY
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj F) V₀ U s
          (r.2.1 (op ⟨V₀, hOrig⟩))))
      (etaleSectionPullback g hY hZ
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
          (rationalSectionPullbackTarget f hY hX F)) U W t
        ((rationalSectionRepresentative.pullback f hY hX F fPts hfPts hfPtsEq hfDense r).2.1
          (op ⟨U, hU⟩))) := by
    congr
    exact eq_of_heq stageA
  exact hcong.trans stageB

/-- The pointwise comparison on one étale object, for the square of pullbacks around
`νW ≫ φ ≅ q ≫ νV`, with all stacks abstract. -/
private theorem coeffQSquarePointwise {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (φ : StackInGroupoids.Hom B A) (νW : StackInGroupoids.Hom C B)
    (νV : StackInGroupoids.Hom D A) (q : StackInGroupoids.Hom C D)
    (e : @Iso (C.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (νW.vcomp φ) (q.vcomp νV))
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points B → dmFiniteTypeProperStacks.points A)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology B)
      (dmFiniteTypeProperStacks.pointsTopology A) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme B T t x) =
        dmFiniteTypeProperStacks.pointOfScheme A T (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ S : Set (dmFiniteTypeProperStacks.points A),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) (fPts ⁻¹' S))
    (fV : dmFiniteTypeProperStacks.points D → dmFiniteTypeProperStacks.points A)
    (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology D)
      (dmFiniteTypeProperStacks.pointsTopology A) fV)
    (hfVEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D) (x : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme D T t x) =
        dmFiniteTypeProperStacks.pointOfScheme A T (Pseudofunctor.StrongTrans.vcomp t νV) x)
    (hPullV : ∀ S : Set (dmFiniteTypeProperStacks.points A),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D) (fV ⁻¹' S))
    (fW : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points B)
    (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology C)
      (dmFiniteTypeProperStacks.pointsTopology B) fW)
    (hfWEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C) (x : T),
      fW (dmFiniteTypeProperStacks.pointOfScheme C T t x) =
        dmFiniteTypeProperStacks.pointOfScheme B T (Pseudofunctor.StrongTrans.vcomp t νW) x)
    (hPullW : ∀ S : Set (dmFiniteTypeProperStacks.points B),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology C) (fW ⁻¹' S))
    (qPts : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points D)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology C)
      (dmFiniteTypeProperStacks.pointsTopology D) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme C T t x) =
        dmFiniteTypeProperStacks.pointOfScheme D T (Pseudofunctor.StrongTrans.vcomp t q) x)
    (hPullQ : ∀ S : Set (dmFiniteTypeProperStacks.points D),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology D) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology C) (qPts ⁻¹' S))
    (r : rationalSectionRepresentative A F)
    (hdom : (rationalSectionRepresentative.pullback νW hC hB
        (rationalSectionPullbackTarget φ hB hA F) fW hfW hfWEq hPullW
        (rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq hPullDense r)).1.1 ⊆
      (rationalSectionRepresentative.pullback q hC hD
        (rationalSectionPullbackTarget νV hD hA F) qPts hqPts hqPtsEq hPullQ
        (rationalSectionRepresentative.pullback νV hD hA F fV hfV hfVEq hPullV r)).1.1)
    (T : (denseOpenEtaleSubcategory C (rationalSectionRepresentative.pullback νW hC hB
        (rationalSectionPullbackTarget φ hB hA F) fW hfW hfWEq hPullW
        (rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq
          hPullDense r)).1)ᵒᵖ) :
    (rationalSectionRepresentative.pullback q hC hD
        (rationalSectionPullbackTarget νV hD hA F) qPts hqPts hqPtsEq hPullQ
        (rationalSectionRepresentative.pullback νV hD hA F fV hfV hfVEq hPullV r)).2.1
      (op ⟨T.unop.1, fun S g x => hdom (T.unop.2 S g x)⟩) =
    ((rationalSectionPullbackSquareIso hA hB hC hD φ νW νV q e F).hom.val.app
        (op T.unop.1)).hom
      ((rationalSectionRepresentative.pullback νW hC hB
        (rationalSectionPullbackTarget φ hB hA F) fW hfW hfWEq hPullW
        (rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq
          hPullDense r)).2.1 (op T.unop)) := by
  classical
  let MV := rationalSectionPullbackTarget νV hD hA F
  let N := rationalSectionPullbackTarget φ hB hA F
  let MQ := rationalSectionPullbackTarget q hC hD MV
  let ι := rationalSectionPullbackSquareIso hA hB hC hD φ νW νV q e F
  let rV := rationalSectionRepresentative.pullback νV hD hA F fV hfV hfVEq hPullV r
  let rW := rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq hPullDense r
  let ra := rationalSectionRepresentative.pullback q hC hD MV qPts hqPts hqPtsEq hPullQ rV
  let rb := rationalSectionRepresentative.pullback νW hC hB N fW hfW hfWEq hPullW rW
  have hdV : rV.1.1 = fV ⁻¹' r.1.1 :=
    rationalSectionRepresentative.pullback_domain νV hD hA F fV hfV hfVEq hPullV r
  have hdA : ra.1.1 = qPts ⁻¹' rV.1.1 :=
    rationalSectionRepresentative.pullback_domain q hC hD MV qPts hqPts hqPtsEq hPullQ rV
  have hdW : rW.1.1 = fPts ⁻¹' r.1.1 :=
    rationalSectionRepresentative.pullback_domain φ hB hA F fPts hfPts hfPtsEq hPullDense r
  have hdB : rb.1.1 = fW ⁻¹' rW.1.1 :=
    rationalSectionRepresentative.pullback_domain νW hC hB N fW hfW hfWEq hPullW rW
  have hdAV : ra.1.1 = qPts ⁻¹' (fV ⁻¹' r.1.1) := by rw [hdA, hdV]
  let compPts : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points A :=
    fun x => fV (qPts x)
  have hcompPtsEq : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) C) (x : S),
      compPts (dmFiniteTypeProperStacks.pointOfScheme C S t x) =
        dmFiniteTypeProperStacks.pointOfScheme A S
          (Pseudofunctor.StrongTrans.vcomp t (q.vcomp νV)) x := by
    intro S t x
    have h₁ := congrArg fV (hqPtsEq S t x)
    have h₂ := hfVEq S (Pseudofunctor.StrongTrans.vcomp t q) x
    have h₃ := StackPoints.ofScheme_eq_of_modification
      (Pseudofunctor.StrongTrans.associator t q νV).hom.as x
    exact h₁.trans (h₂.trans h₃)
  have hcompPtsEq' : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) C) (x : S),
      (fun x => fPts (fW x)) (dmFiniteTypeProperStacks.pointOfScheme C S t x) =
        dmFiniteTypeProperStacks.pointOfScheme A S
          (Pseudofunctor.StrongTrans.vcomp t (νW.vcomp φ)) x := by
    intro S t x
    have h₁ := congrArg fPts (hfWEq S t x)
    have h₂ := hfPtsEq S (Pseudofunctor.StrongTrans.vcomp t νW) x
    have h₃ := StackPoints.ofScheme_eq_of_modification
      (Pseudofunctor.StrongTrans.associator t νW φ).hom.as x
    exact h₁.trans (h₂.trans h₃)
  have hPath : ∀ (S : Scheme.{u})
      (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶ T.unop.1.V) (x : S),
      dmFiniteTypeProperStacks.pointOfScheme C S
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) T.unop.1.v) x ∈ compPts ⁻¹' r.1.1 := by
    intro S g x
    have hmem := hdom (T.unop.2 S g x)
    change dmFiniteTypeProperStacks.pointOfScheme C S
      (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom g.hom) T.unop.1.v) x ∈ ra.1.1 at hmem
    rw [hdAV] at hmem
    exact hmem
  obtain ⟨S₀, hS₀, hLift⟩ :=
    inverseImage_denseOpenSubterminal_localLifting (q.vcomp νV) hC hA
      compPts (fun S t x => hcompPtsEq S t x) r.1.1 r.1.2.1 T.unop.1 hPath
  let U : CategoryTheory.Sheaf (etaleTopology C.toSchPseudofunctor) (Type (u + 1)) :=
    (SheafOfModules.toSheaf
      (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology C.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison C).hom).obj MQ)
  let x := ra.2.1 (op ⟨T.unop.1, fun S g x => hdom (T.unop.2 S g x)⟩)
  let y := (ι.hom.val.app (op T.unop.1)).hom (rb.2.1 (op T.unop))
  have hlocal : ∀ ⦃W' : AlgebraicSpaceEtaleObject C.toSchPseudofunctor⦄
      (k : W' ⟶ T.unop.1), S₀.arrows k →
      ∃ S ∈ etaleTopology C.toSchPseudofunctor W',
        ∀ ⦃W'' : AlgebraicSpaceEtaleObject C.toSchPseudofunctor⦄
          (c : W'' ⟶ W'), S c →
          (U.obj.map (c ≫ k).op) x = (U.obj.map (c ≫ k).op) y := by
    intro W' k hk
    obtain ⟨V₀, hV₀, hτ₂⟩ := hLift k hk
    let τ₂' : (sectionPairPresheaf (q.vcomp νV) V₀ hA hC).obj (op W') := Classical.choice hτ₂
    let τ₁ : (sectionPairPresheaf (νW.vcomp φ) V₀ hA hC).obj (op W') :=
      ⟨τ₂'.1, τ₂'.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W'.v e.symm⟩
    obtain ⟨S₁, hS₁, hfactor₁⟩ :=
      etaleCompositeSectionPair_locallySurjective φ νW hA hB hC V₀ W' τ₁
    obtain ⟨S₂, hS₂, hfactor₂⟩ :=
      etaleCompositeSectionPair_locallySurjective νV q hA hD hC V₀ W' τ₂'
    refine ⟨S₁ ⊓ S₂,
      (etaleTopology C.toSchPseudofunctor).intersection_covering hS₁ hS₂, ?_⟩
    intro W'' c hc
    obtain ⟨U₁, s₁, t₁, ht₁⟩ := hfactor₁ c hc.1
    obtain ⟨U₂, s₂, t₂, ht₂⟩ := hfactor₂ c hc.2
    have hpair := coeffQ_pair_compare hA hB hC hD φ νW νV q e V₀ c τ₂' U₁ s₁ t₁ U₂ s₂ t₂
      ht₁ ht₂
    have hOrigV : ∀ (S : Scheme.{u})
        (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S ⟶ V₀.V) (z : S),
        dmFiniteTypeProperStacks.pointOfScheme A S
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom a.hom) V₀.v) z ∈ r.1.1 :=
      (HodgeAtoms.Stack.denseOpenSubterminal_obj_iff r.1.1 V₀).mp hV₀
    have hcompat := rationalSectionPullbackSquareIso_apply hA hB hC hD φ νW νV q e F
      V₀ U₁ U₂ W'' s₁ t₁ s₂ t₂ (r.2.1 (op ⟨V₀, hOrigV⟩)) hpair
    have hU₂ : ∀ (T : Scheme.{u})
        (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ U₂.V) (x : T),
        dmFiniteTypeProperStacks.pointOfScheme D T
          ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp U₂.v) x ∈ rV.1.1 := by
      intro T a x
      rw [hdV]
      exact sectionPair_preimage_mem_of_dense νV hD hA fV hfVEq V₀ U₂ s₂ r.1.1 hOrigV T a x
    have hU₁ : ∀ (T : Scheme.{u})
        (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ U₁.V) (x : T),
        dmFiniteTypeProperStacks.pointOfScheme B T
          ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp U₁.v) x ∈ rW.1.1 := by
      intro T a x
      rw [hdW]
      exact sectionPair_preimage_mem_of_dense φ hB hA fPts hfPtsEq V₀ U₁ s₁ r.1.1 hOrigV T a x
    have hW'' : ∀ (T : Scheme.{u})
        (aT : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W''.V) (x : T),
        dmFiniteTypeProperStacks.pointOfScheme C T
          ((HodgeAtoms.Stack.ofPresheafHom aT.hom).vcomp W''.v) x ∈ ra.1.1 := by
      intro T aT x
      rw [hdAV]
      exact sectionPair_preimage_mem_of_dense (q.vcomp νV) hC hA compPts hcompPtsEq V₀ W''
        (etaleCompositeSectionPair νV q hA hD hC V₀ U₂ W'' s₂ t₂) r.1.1 hOrigV T aT x
    have hW''b : ∀ (T : Scheme.{u})
        (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W''.V) (x : T),
        dmFiniteTypeProperStacks.pointOfScheme C T
          ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp W''.v) x ∈ rb.1.1 := by
      intro T a x
      rw [hdB, hdW]
      exact sectionPair_preimage_mem_of_dense (νW.vcomp φ) hC hA (fun x => fPts (fW x))
        hcompPtsEq' V₀ W'' (etaleCompositeSectionPair φ νW hA hB hC V₀ U₁ W'' s₁ t₁)
        r.1.1 hOrigV T a x
    have hxW : HEq ((U.obj.map (c ≫ k).op) x) (ra.2.1 (op ⟨W'', hW''⟩)) :=
      representative_map_heq MQ ra _ hW'' (c ≫ k)
    have hyW : HEq ((U.obj.map (c ≫ k).op) y)
        ((ι.hom.val.app (op W'')).hom (rb.2.1 (op ⟨W'', hW''b⟩))) :=
      representative_map_iso_heq rb ι _ hW''b (c ≫ k)
    have hleft := coeffQ_iterPullback_heq hA hD hC νV q F r fV hfV hfVEq hPullV
      qPts hqPts hqPtsEq hPullQ V₀ U₂ W'' s₂ t₂ hOrigV hU₂ hW''
    have hright := coeffQ_iterPullback_heq hA hB hC φ νW F r fPts hfPts hfPtsEq hPullDense
      fW hfW hfWEq hPullW V₀ U₁ W'' s₁ t₁ hOrigV hU₁ hW''b
    have hι := congrArg (fun z => (ι.hom.val.app (op W'')).hom z) (eq_of_heq hright)
    exact (hxW.trans (hleft.symm.trans ((heq_of_eq (Eq.symm hcompat)).trans
      (hι.heq.trans hyW.symm)))).eq
  let S := Sieve.bind S₀.arrows fun {W'} {k} hk => (Classical.choose (hlocal k hk))
  have hS : S ∈ etaleTopology C.toSchPseudofunctor T.unop.1 :=
    (etaleTopology C.toSchPseudofunctor).bind_covering hS₀
      (fun {W'} {k} hk => (Classical.choose_spec (hlocal k hk)).1)
  apply Stacks.CategoryTheory.Sheaf.eq_of_eq_on_sieve (X := U) hS x y
  intro W' k hk
  obtain ⟨W'', c, k', hk', hc, rfl⟩ := hk
  exact (Classical.choose_spec (hlocal k' hk')).2 c hc

/-- Pulling a rational section back around the square `νW ≫ φ ≅ q ≫ νV` gives the same section
up to the canonical comparison isomorphism, with all stacks abstract. -/
theorem coeffQSquareCompareGen {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (φ : StackInGroupoids.Hom B A) (νW : StackInGroupoids.Hom C B)
    (νV : StackInGroupoids.Hom D A) (q : StackInGroupoids.Hom C D)
    (e : @Iso (C.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (νW.vcomp φ) (q.vcomp νV))
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points B → dmFiniteTypeProperStacks.points A)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology B)
      (dmFiniteTypeProperStacks.pointsTopology A) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme B T t x) =
        dmFiniteTypeProperStacks.pointOfScheme A T (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ S : Set (dmFiniteTypeProperStacks.points A),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) (fPts ⁻¹' S))
    (fV : dmFiniteTypeProperStacks.points D → dmFiniteTypeProperStacks.points A)
    (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology D)
      (dmFiniteTypeProperStacks.pointsTopology A) fV)
    (hfVEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D) (x : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme D T t x) =
        dmFiniteTypeProperStacks.pointOfScheme A T (Pseudofunctor.StrongTrans.vcomp t νV) x)
    (hPullV : ∀ S : Set (dmFiniteTypeProperStacks.points A),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D) (fV ⁻¹' S))
    (fW : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points B)
    (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology C)
      (dmFiniteTypeProperStacks.pointsTopology B) fW)
    (hfWEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C) (x : T),
      fW (dmFiniteTypeProperStacks.pointOfScheme C T t x) =
        dmFiniteTypeProperStacks.pointOfScheme B T (Pseudofunctor.StrongTrans.vcomp t νW) x)
    (hPullW : ∀ S : Set (dmFiniteTypeProperStacks.points B),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology C) (fW ⁻¹' S))
    (qPts : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points D)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology C)
      (dmFiniteTypeProperStacks.pointsTopology D) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme C T t x) =
        dmFiniteTypeProperStacks.pointOfScheme D T (Pseudofunctor.StrongTrans.vcomp t q) x)
    (hPullQ : ∀ S : Set (dmFiniteTypeProperStacks.points D),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology D) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology C) (qPts ⁻¹' S))
    (hsquare : fV ∘ qPts = fPts ∘ fW)
    (s : rationalSection A F) :
    rationalSectionPullback q hC hD (rationalSectionPullbackTarget νV hD hA F)
        qPts hqPts hqPtsEq hPullQ
        (rationalSectionPullback νV hD hA F fV hfV hfVEq hPullV s) =
      rationalSectionMapIso (rationalSectionPullbackSquareIso hA hB hC hD φ νW νV q e F)
        (rationalSectionPullback νW hC hB (rationalSectionPullbackTarget φ hB hA F)
          fW hfW hfWEq hPullW
          (rationalSectionPullback φ hB hA F fPts hfPts hfPtsEq hPullDense s)) := by
  let MV := rationalSectionPullbackTarget νV hD hA F
  let N := rationalSectionPullbackTarget φ hB hA F
  let ι := rationalSectionPullbackSquareIso hA hB hC hD φ νW νV q e F
  let L (z : rationalSection A F) :=
    rationalSectionPullback q hC hD MV qPts hqPts hqPtsEq hPullQ
      (rationalSectionPullback νV hD hA F fV hfV hfVEq hPullV z)
  let R (z : rationalSection A F) :=
    rationalSectionPullback νW hC hB N fW hfW hfWEq hPullW
      (rationalSectionPullback φ hB hA F fPts hfPts hfPtsEq hPullDense z)
  let a (r : rationalSectionRepresentative A F) :=
    rationalSectionRepresentative.pullback q hC hD MV qPts hqPts hqPtsEq hPullQ
      (rationalSectionRepresentative.pullback νV hD hA F fV hfV hfVEq hPullV r)
  let b (r : rationalSectionRepresentative A F) :=
    rationalSectionRepresentative.pullback νW hC hB N fW hfW hfWEq hPullW
      (rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq hPullDense r)
  have hL : ∀ r, L (rationalSection.mk r) = rationalSection.mk (a r) := fun r =>
    rationalSectionPullback_comp_mk νV q hA hD hC F fV hfV hfVEq hPullV
      qPts hqPts hqPtsEq hPullQ r
  have hR : ∀ r, R (rationalSection.mk r) = rationalSection.mk (b r) := fun r =>
    rationalSectionPullback_comp_mk φ νW hA hB hC F fPts hfPts hfPtsEq hPullDense
      fW hfW hfWEq hPullW r
  have hdom : ∀ r, (b r).1.1 ⊆ (a r).1.1 := by
    intro r
    let rv := rationalSectionRepresentative.pullback νV hD hA F fV hfV hfVEq hPullV r
    let rw₁ := rationalSectionRepresentative.pullback φ hB hA F fPts hfPts hfPtsEq hPullDense r
    have hdA : (a r).1.1 = qPts ⁻¹' rv.1.1 :=
      rationalSectionRepresentative.pullback_domain q hC hD MV qPts hqPts hqPtsEq hPullQ rv
    have hdV : rv.1.1 = fV ⁻¹' r.1.1 :=
      rationalSectionRepresentative.pullback_domain νV hD hA F fV hfV hfVEq hPullV r
    have hdB : (b r).1.1 = fW ⁻¹' rw₁.1.1 :=
      rationalSectionRepresentative.pullback_domain νW hC hB N fW hfW hfWEq hPullW rw₁
    have hdW : rw₁.1.1 = fPts ⁻¹' r.1.1 :=
      rationalSectionRepresentative.pullback_domain φ hB hA F fPts hfPts hfPtsEq hPullDense r
    rw [hdA, hdV, hdB, hdW]
    intro x hx
    change fV (qPts x) ∈ r.1.1
    change fPts (fW x) ∈ r.1.1 at hx
    have hxeq : fV (qPts x) = fPts (fW x) := congrFun hsquare x
    rw [hxeq]
    exact hx
  exact rationalSection_compare_of_representatives ι L R a b hL hR hdom
    (fun r T => coeffQSquarePointwise hA hB hC hD φ νW νV q e F fPts hfPts hfPtsEq hPullDense
      fV hfV hfVEq hPullV fW hfW hfWEq hPullW qPts hqPts hqPtsEq hPullQ r (hdom r) T) s

/-- Section divisors of a rational section and of its transport along an isomorphism of
invertible sheaves agree. -/
private theorem coeffQ_sectionDivisor_eq_of_mapIso
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y) (a : normalizationDatum Y W)
    (F G : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) F)
    (hG : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) G)
    (ι : F ≅ G) (t : rationalSection a.source.X F)
    (ht : t ≠ zeroRationalSection a.source.X F)
    (t' : rationalSection a.source.X G) (ht' : t' ≠ zeroRationalSection a.source.X G)
    (h : t' = rationalSectionMapIso ι t) (d : ℤ) :
    @sectionDivisor _ _ _ _ Y W a F hF t ht d = @sectionDivisor _ _ _ _ Y W a G hG t' ht' d := by
  subst h
  ext D
  rw [@sectionDivisor_apply _ _ _ _ Y W a F hF t ht d D,
    @sectionDivisor_apply _ _ _ _ Y W a G hG _ ht' d D]
  exact congrArg (fun z : ℤ => (z : ℚ))
    (@sectionOrder_rationalSectionMapIso _ _ _ _ Y W a F G hF hG ι t ht D.val).symm

/-- Pullback targets along the same morphism, read through definitionally equal spellings of the
stacks, agree. -/
private theorem coeffQ_target_respell {X X' Y Y' : StackInGroupoids.{u}}
    {φ : StackInGroupoids.Hom X Y} {φ' : StackInGroupoids.Hom X' Y'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hY : IsDeligneMumford Y} {hY' : IsDeligneMumford Y'}
    {F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {F' : SheafOfModules.{u + 1} (structureSheaf Y'.toSchPseudofunctor)}
    (hXX : X = X') (hYY : Y = Y') (hφ : HEq φ φ') (hF : HEq F F') :
    HEq (rationalSectionPullbackTarget φ hX hY F) (rationalSectionPullbackTarget φ' hX' hY' F') := by
  subst hXX hYY
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hF
  exact HEq.rfl

/-- Rational-section pullbacks along the same data, read through definitionally equal spellings
of the stacks, agree. -/
private theorem coeffQ_pullback_respell {X X' Y Y' : StackInGroupoids.{u}}
    {φ : StackInGroupoids.Hom X Y} {φ' : StackInGroupoids.Hom X' Y'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hY : IsDeligneMumford Y} {hY' : IsDeligneMumford Y'}
    {F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {F' : SheafOfModules.{u + 1} (structureSheaf Y'.toSchPseudofunctor)}
    {fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y}
    {fPts' : dmFiniteTypeProperStacks.points X' → dmFiniteTypeProperStacks.points Y'}
    {hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts}
    {hf' : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X')
      (dmFiniteTypeProperStacks.pointsTopology Y') fPts'}
    {hfEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) x}
    {hfEq' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X') (x : T),
      fPts' (dmFiniteTypeProperStacks.pointOfScheme X' T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y' T (Pseudofunctor.StrongTrans.vcomp t φ') x}
    {hD : ∀ S : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' S)}
    {hD' : ∀ S : Set (dmFiniteTypeProperStacks.points Y'),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y') S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y') S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X') (fPts' ⁻¹' S)}
    {s : rationalSection Y F} {s' : rationalSection Y' F'}
    (hXX : X = X') (hYY : Y = Y') (hφ : HEq φ φ') (hF : HEq F F')
    (hfP : HEq fPts fPts') (hs : HEq s s') :
    HEq (rationalSectionPullback φ hX hY F fPts hf hfEq hD s)
      (rationalSectionPullback φ' hX' hY' F' fPts' hf' hfEq' hD' s') := by
  subst hXX hYY
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hfP
  obtain rfl := eq_of_heq hs
  exact HEq.rfl

/-- Nonvanishing transfers along equal sheaves and equal sections. -/
private theorem coeffQ_ne_zero_respell {X : StackInGroupoids.{u}}
    {M M' : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    {t : rationalSection X M} {t' : rationalSection X M'}
    (hMM : HEq M M') (htt : HEq t t') (ht : t ≠ zeroRationalSection X M) :
    t' ≠ zeroRationalSection X M' := by
  obtain rfl := eq_of_heq hMM
  obtain rfl := eq_of_heq htt
  exact ht

/-- Section divisors agree along equal sheaves and equal sections. -/
private theorem coeffQ_sectionDivisor_respell
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {Y : StackOver B} {W : IntegralClosedSubstack Y} {a : normalizationDatum Y W}
    {M M' : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor)}
    {hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M}
    {hM' : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M'}
    {t : rationalSection a.source.X M} {t' : rationalSection a.source.X M'}
    {ht : t ≠ zeroRationalSection a.source.X M} {ht' : t' ≠ zeroRationalSection a.source.X M'}
    {d : ℤ} (hMM : HEq M M') (htt : HEq t t') :
    @sectionDivisor _ _ _ _ Y W a M hM t ht d = @sectionDivisor _ _ _ _ Y W a M' hM' t' ht' d := by
  obtain rfl := eq_of_heq hMM
  obtain rfl := eq_of_heq htt
  rfl

/-- Pullback compatibility of normalized section divisors along a 2-commutative square of
normalizations `aW.nu ≫ factor ≅ q ≫ aV.nu`. -/
@[blueprint "section_divisor_pullback_generically_finite.coeff_q.pullback_compat"]
theorem sectionDivisor_pullback_generically_finite_coeff_q_pullback_compat
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (F : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) F)
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (hφ : φ = factor.left)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (s : rationalSection V.W.toStack F)
    (hs : s ≠ zeroRationalSection V.W.toStack F)
    (hsPull : rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack _)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left)))) :
    let M := rationalSectionPullbackTarget aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F
    let hM := isInvertible_rationalSectionPullbackTarget aV.nu.left
      aV.sourceWhole.isDeligneMumford hVDM F hF
    let Mq := rationalSectionPullbackTarget q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M
    let hMq := isInvertible_rationalSectionPullbackTarget q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford M hM
    ∃ (fV : dmFiniteTypeProperStacks.points aV.source.X →
        dmFiniteTypeProperStacks.points V.W.toStack)
      (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fV)
      (hfVEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aV.source.X) (x : T),
        fV (dmFiniteTypeProperStacks.pointOfScheme aV.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t aV.nu.left) x)
      (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) (fV ⁻¹' A))
      (qPts : dmFiniteTypeProperStacks.points aW.source.X →
        dmFiniteTypeProperStacks.points aV.source.X)
      (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
      (hqPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
        qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
            (Pseudofunctor.StrongTrans.vcomp t q.left) x)
      (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A)),
      let t₁ : rationalSection aV.source.X M :=
        rationalSectionPullback aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F
          fV hfV hfVEq hPullV s
      let t₁Pull : rationalSection aW.source.X Mq :=
        rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford M qPts hqPts hqPtsEq hPullQ t₁
      ∃ (hsV : t₁ ≠ zeroRationalSection aV.source.X M)
        (ht₁Pull : t₁Pull ≠ zeroRationalSection aW.source.X Mq),
        firstChernNormalizedDivisor Y V hVDM F hF s hs aV (m - 1) =
          @sectionDivisor _ _ _ _ Y V aV M hM t₁ hsV (m - 1) ∧
        firstChernNormalizedDivisor X W hWDM _
          (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
          _ hsPull aW (m - 1) =
          @sectionDivisor _ _ _ _ X W aW Mq hMq t₁Pull ht₁Pull (m - 1) := by
  obtain ⟨fV, hfV, hfVEq, hPullV, fW, hfW, hfWEq, hPullW, qPts, hqPts, hqPtsEq, hPullQ,
      hsquare⟩ :=
    coeffQPointsData W V factor hWDM hVDM φ hφ fPts hfPts hfPtsEq hPullDense aW aV q hqcomm
  have e : @Iso (aW.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (aW.nu.left.vcomp φ) (q.left.vcomp aV.nu.left) := by
    subst φ
    exact hqcomm.some
  refine ⟨fV, hfV, hfVEq, hPullV, qPts, hqPts, hqPtsEq, hPullQ, ?_⟩
  -- Everything below is first stated with the plain stacks `V.W.toStack`, `W.W.toStack`,
  -- `aV.source.X`, `aW.source.X`, then moved to the spelling of the statement by the
  -- `respell` lemmas.
  have hCompare := coeffQSquareCompareGen hVDM hWDM aW.sourceWhole.isDeligneMumford
    aV.sourceWhole.isDeligneMumford φ aW.nu.left aV.nu.left q.left e F
    fPts hfPts hfPtsEq hPullDense fV hfV hfVEq hPullV fW hfW hfWEq hPullW
    qPts hqPts hqPtsEq hPullQ hsquare s
  have hN := isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF
  have hMV := isInvertible_rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack)
    aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F hF
  have hNW := isInvertible_rationalSectionPullbackTarget (X := aW.source.X) (Y := W.W.toStack)
    aW.nu.left aW.sourceWhole.isDeligneMumford hWDM
    (rationalSectionPullbackTarget φ hWDM hVDM F) hN
  have hMQ := isInvertible_rationalSectionPullbackTarget (X := aW.source.X) (Y := aV.source.X)
    q.left aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford
    (rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack)
      aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F) hMV
  have hsVp : rationalSectionPullback (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
      aV.sourceWhole.isDeligneMumford hVDM F fV hfV hfVEq hPullV s ≠
      zeroRationalSection aV.source.X
        (rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
          aV.sourceWhole.isDeligneMumford hVDM F) :=
    normalization_rationalSectionPullback_ne_zero_of_eq Y V aV hVDM F aV.nu.left rfl
      fV hfV hfVEq hPullV s hs
  have huWp : rationalSectionPullback (X := aW.source.X) (Y := W.W.toStack) aW.nu.left
      aW.sourceWhole.isDeligneMumford hWDM (rationalSectionPullbackTarget φ hWDM hVDM F)
      fW hfW hfWEq hPullW
      (rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s) ≠
      zeroRationalSection aW.source.X
        (rationalSectionPullbackTarget (X := aW.source.X) (Y := W.W.toStack) aW.nu.left
          aW.sourceWhole.isDeligneMumford hWDM (rationalSectionPullbackTarget φ hWDM hVDM F)) :=
    normalization_rationalSectionPullback_ne_zero_of_eq X W aW hWDM
      (rationalSectionPullbackTarget φ hWDM hVDM F) aW.nu.left rfl fW hfW hfWEq hPullW
      (rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s) hsPull
  have htQp := ne_of_eq_of_ne hCompare
    (rationalSectionMapIso_ne_zero (rationalSectionPullbackSquareIso hVDM hWDM
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford
      φ aW.nu.left aV.nu.left q.left e F) _ huWp)
  have hMeq : HEq
      (rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
        aV.sourceWhole.isDeligneMumford hVDM F)
      (rationalSectionPullbackTarget aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F) :=
    coeffQ_target_respell rfl rfl HEq.rfl HEq.rfl
  have ht₁eq : HEq
      (rationalSectionPullback (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
        aV.sourceWhole.isDeligneMumford hVDM F fV hfV hfVEq hPullV s)
      (rationalSectionPullback aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F
        fV hfV hfVEq hPullV s) :=
    coeffQ_pullback_respell rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  have hMqeq : HEq
      (rationalSectionPullbackTarget (X := aW.source.X) (Y := aV.source.X) q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
          aV.sourceWhole.isDeligneMumford hVDM F))
      (rationalSectionPullbackTarget q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F)) :=
    coeffQ_target_respell rfl rfl HEq.rfl hMeq
  have htQeq : HEq
      (rationalSectionPullback (X := aW.source.X) (Y := aV.source.X) q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
          aV.sourceWhole.isDeligneMumford hVDM F) qPts hqPts hqPtsEq hPullQ
        (rationalSectionPullback (X := aV.source.X) (Y := V.W.toStack) aV.nu.left
          aV.sourceWhole.isDeligneMumford hVDM F fV hfV hfVEq hPullV s))
      (rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford
        (rationalSectionPullbackTarget aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F)
        qPts hqPts hqPtsEq hPullQ
        (rationalSectionPullback aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F
          fV hfV hfVEq hPullV s)) :=
    coeffQ_pullback_respell rfl rfl HEq.rfl hMeq HEq.rfl ht₁eq
  have h1 := coeffQ_ne_zero_respell hMeq ht₁eq hsVp
  have h2 := coeffQ_ne_zero_respell hMqeq htQeq htQp
  have c1 := (firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y V hVDM F hF s hs aV (m - 1)
      aV.nu.left rfl fV hfV hfVEq hPullV hMV hsVp).trans
    (coeffQ_sectionDivisor_respell (hM' := isInvertible_rationalSectionPullbackTarget aV.nu.left
      aV.sourceWhole.isDeligneMumford hVDM F hF) (ht' := h1) hMeq ht₁eq)
  have c2 := ((firstChernNormalizedDivisor_eq_sectionDivisor_of_eq X W hWDM
      (rationalSectionPullbackTarget φ hWDM hVDM F) hN
      (rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s) hsPull aW (m - 1)
      aW.nu.left rfl fW hfW hfWEq hPullW hNW huWp).trans
      (coeffQ_sectionDivisor_eq_of_mapIso X W aW _ _ hNW hMQ _ _ huWp _ htQp hCompare
        (m - 1))).trans
    (coeffQ_sectionDivisor_respell (hM' := isInvertible_rationalSectionPullbackTarget q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford
      (rationalSectionPullbackTarget aV.nu.left aV.sourceWhole.isDeligneMumford hVDM F)
      (isInvertible_rationalSectionPullbackTarget aV.nu.left
        aV.sourceWhole.isDeligneMumford hVDM F hF)) (ht' := h2) hMqeq htQeq)
  exact ⟨h1, h2, c1, c2⟩

end HodgeAtoms.Stack
