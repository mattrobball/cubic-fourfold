module


public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A smooth scheme chart of a flat DM stack over a scheme is flat
over the base, without any surjectivity requirement on this chart. -/
theorem regularSpecialization_smoothParameter {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U' T : Scheme.{0}} (f : StackInGroupoids.Hom X (schemeStack T)) (hf : IsFlatMorphismDMStacks f)
    (l : StackInGroupoids.Hom (schemeStack U') X) (hl : IsRepresentableWith (HoldsViaSome @Smooth) l)
    (φ : U' ⟶ T) (he : l.vcomp f = schemeStackMap φ) : Flat φ := by
  obtain ⟨A, c, hcE, hcS⟩ := hX.exists_etale_atlas
  obtain ⟨σ, hσ, -⟩ := schemeStackHom_representation (c.vcomp f)
  have : Flat σ := flat_of_isFlatMorphismDMStacks f hf c hcE hcS σ hσ
  have hcR : IsRepresentableWith (fun _ _ _ => True) c :=
    ⟨hcE.1, hcE.2.1, fun T t => ⟨(hcE.2.2 T t).choose, trivial⟩⟩
  have hPDM : IsDeligneMumford (twoFibreProductStack l c) :=
    twoFibreProductStack_isDeligneMumford l c (schemeStack_isDeligneMumford U')
      hX.isAlgebraicStack (schemeStack_isAlgebraicStack A) hcR
  obtain ⟨V, d, hdE, hdS⟩ := hPDM.exists_etale_atlas
  let fstP : StackInGroupoids.Hom (twoFibreProductStack l c) (schemeStack U') :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} l c
  let sndP : StackInGroupoids.Hom (twoFibreProductStack l c) (schemeStack A) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} l c
  have hfstPE : IsRepresentableWith (HoldsViaSome @Etale) fstP :=
    isRepresentableEtale_twoFiberProduct_fst hcE (schemeStack U').isGroupoid l
  have hfstPS : IsRepresentableWith (HoldsViaSome @Surjective) fstP :=
    twoFiberProductFst_isRepresentableWith_gen l c (schemeStack U').isGroupoid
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
    (twoFibreProductStack l c).toSchPseudofunctor := d
  let p1 : (twoFibreProductStack l c).toSchPseudofunctor ⟶
    (schemeStack U').toSchPseudofunctor := fstP
  let p2 : (twoFibreProductStack l c).toSchPseudofunctor ⟶
    (schemeStack A).toSchPseudofunctor := sndP
  let l' : (schemeStack U').toSchPseudofunctor ⟶
    X.toSchPseudofunctor := l
  let c' : (schemeStack A).toSchPseudofunctor ⟶
    X.toSchPseudofunctor := c
  have θ : p1 ≫ l' ≅ p2 ≫ c' := twoFibreProductComm.{0, 1} l' c'
  have ψ : (d' ≫ p1) ≫ l' ≅ (d' ≫ p2) ≫ c' :=
    α_ d' p1 l' ≪≫ Bicategory.whiskerLeftIso d' θ ≪≫ (α_ d' p2 c').symm
  have hsnd : IsRepresentableWith (HoldsViaSome @Smooth) sndP :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_snd_fst l c) hl
  have hv2 : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap v2) :=
    hv2eq ▸ compositionRepresentableSmooth d sndP (isRepresentableWith_smooth_of_etale hdE) hsnd
  have : Smooth v2 := schemeMap_smooth_of_isRepresentableSmooth v2 hv2
  have hsq : v1 ≫ φ = v2 ≫ σ := by
    let s' : X.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor := f
    have h : (d.vcomp fstP).vcomp (l.vcomp f) = (d.vcomp sndP).vcomp (c.vcomp f) := by
      refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
      exact (α_ (d' ≫ p1) l' s').symm ≪≫ Bicategory.whiskerRightIso ψ s' ≪≫ α_ (d' ≫ p2) c' s'
    rw [hv1, hv2eq, he, hσ, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq] at h
    obtain ⟨w, -, huniq⟩ := schemeStackHom_representation (schemeStackMap (v1 ≫ φ))
    exact (huniq _ rfl).trans (huniq _ h).symm
  have : Flat (v1 ≫ φ) := by rw [hsq]; infer_instance
  exact Flat.of_comp_surjective v1 φ

end HodgeAtoms.Stack
