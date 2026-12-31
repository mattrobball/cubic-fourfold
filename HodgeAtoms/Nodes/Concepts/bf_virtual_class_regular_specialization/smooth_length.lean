module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover

public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_closed_substack_is_dm_of_atlas
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import StacksFrontier.AlgebraicGeometry.Chow.SmoothComponentMultiplicity
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Basic

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces SchemeFundamentalCyclePreparation
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- On a smooth chart of a closed substack, the multiplicity at a generic point
agrees with the multiplicity on an étale atlas at a point above the same stack point. -/
theorem regularSpecialization_smoothLength {K : Type} [Field K] (C : StackOver (Spec (.of K)))
    (hC : IsSeparatedDMFiniteType C) (F : ClosedSubstack C.X) (U : Scheme.{0}) [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) F.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) (z : U) (hz : z ∈ genericPoints U) :
    ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
      (u : StackInGroupoids.Hom (schemeStack A) F.toStack) (aK : A ⟶ Spec (.of K))
      (_ : LocallyOfFiniteType aK) (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) u) (a : A) (_ : a ∈ genericPoints A),
      StackPoints.ofScheme u a = StackPoints.ofScheme t z ∧
      genericComponentLengthCycle A a = genericComponentLengthCycle U z := by
  obtain ⟨A,c,aK,haK,hcE,hcS⟩ := ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType C hC F
  have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian aK
  have hX := closedSubstack_isDeligneMumford_of_atlas hC.1.isAlgebraicStack F A c hcE hcS
  have hcR : IsRepresentableWith (fun _ _ _ => True) c :=
    ⟨hcE.1, hcE.2.1, fun T t => ⟨(hcE.2.2 T t).choose, trivial⟩⟩
  have hPDM : IsDeligneMumford (twoFibreProductStack t c) :=
    twoFibreProductStack_isDeligneMumford t c (schemeStack_isDeligneMumford U)
      hX.isAlgebraicStack (schemeStack_isAlgebraicStack A) hcR
  obtain ⟨V, d, hdE, hdS⟩ := hPDM.exists_etale_atlas
  let fstP : StackInGroupoids.Hom (twoFibreProductStack t c) (schemeStack U) :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} t c
  let sndP : StackInGroupoids.Hom (twoFibreProductStack t c) (schemeStack A) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} t c
  have hfstPE : IsRepresentableWith (HoldsViaSome @Etale) fstP :=
    isRepresentableEtale_twoFiberProduct_fst hcE (schemeStack U).isGroupoid t
  have hfstPS : IsRepresentableWith (HoldsViaSome @Surjective) fstP :=
    twoFiberProductFst_isRepresentableWith_gen t c (schemeStack U).isGroupoid
      (schemeStack A).isGroupoid hcS
  obtain ⟨v1, hv1, -⟩ := schemeStackHom_representation (d.vcomp fstP)
  obtain ⟨v2, hv2eq, -⟩ := schemeStackHom_representation (d.vcomp sndP)
  have hv1E : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap v1) :=
    hv1 ▸ compositionRepresentableEtale d fstP hdE hfstPE
  have hv1S : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap v1) :=
    hv1 ▸ compositionRepresentableSurjective d fstP hdE hdS hfstPS
  have : Etale v1 := etale_of_isRepresentableWith_etale_schemeStackMap v1 hv1E
  have : Surjective v1 := surjective_of_isRepresentableWith_schemeStackMap v1 hv1S
  let d' : (schemeStack V).toSchPseudofunctor ⟶
    (twoFibreProductStack t c).toSchPseudofunctor := d
  let p1 : (twoFibreProductStack t c).toSchPseudofunctor ⟶
    (schemeStack U).toSchPseudofunctor := fstP
  let p2 : (twoFibreProductStack t c).toSchPseudofunctor ⟶
    (schemeStack A).toSchPseudofunctor := sndP
  let t' : (schemeStack U).toSchPseudofunctor ⟶
    F.toStack.toSchPseudofunctor := t
  let c' : (schemeStack A).toSchPseudofunctor ⟶
    F.toStack.toSchPseudofunctor := c
  have θ : p1 ≫ t' ≅ p2 ≫ c' := twoFibreProductComm.{0, 1} t' c'
  have ψ : (d' ≫ p1) ≫ t' ≅ (d' ≫ p2) ≫ c' :=
    α_ d' p1 t' ≪≫ Bicategory.whiskerLeftIso d' θ ≪≫ (α_ d' p2 c').symm
  have hsnd : IsRepresentableWith (HoldsViaSome @Smooth) sndP :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_snd_fst t c) ht
  have hv2 : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap v2) :=
    hv2eq ▸ compositionRepresentableSmooth d sndP (isRepresentableWith_smooth_of_etale hdE) hsnd
  have : Smooth v2 := schemeMap_smooth_of_isRepresentableSmooth v2 hv2
  obtain ⟨w,hw⟩ := v1.surjective z
  subst z
  have hw' := Stacks.AlgebraicGeometry.mem_genericPoints_of_etale v1 hz
  have ha := Stacks.AlgebraicGeometry.Scheme.Hom.mem_genericPoints_of_flat v2 hw'
  refine ⟨A,hA,c,aK,haK,hcE,hcS,v2 w,ha,?_,?_⟩
  · have h := StackPoints.ofScheme_eq_of_modification (T := V) (Y := F.toStack)
      (f := (d.vcomp fstP).vcomp t) (g := (d.vcomp sndP).vcomp c) ψ.hom.as w
    rw [hv1,hv2eq] at h
    exact (StackPoints.ofScheme_precomp c v2 w).symm.trans
      (h.symm.trans (StackPoints.ofScheme_precomp t v1 w))
  · rw [genericComponentLengthCycle_apply A _ ha, genericComponentLengthCycle_apply U _ hz]
    have e := (Stacks.Chow.length_stalk_eq_length_stalk_of_smooth v2 ⟨w,hw'⟩).trans
      (Stacks.Chow.length_stalk_eq_length_stalk_of_smooth v1 ⟨w,hw'⟩).symm
    exact congrArg (fun n : ENat => (n.toNat : ℤ)) e

end HodgeAtoms.Stack
