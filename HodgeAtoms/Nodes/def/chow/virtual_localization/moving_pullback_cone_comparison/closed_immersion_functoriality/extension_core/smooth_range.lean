module
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.change_ambient
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.CancelEtale

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_cover
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

theorem coneSpecialization_smoothRange
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {W D P : Scheme.{0}} (e : W ⟶ D) [Smooth e] (i : D ⟶ P)
    (q : StackInGroupoids.Hom (schemeStack P) S)
    (h : IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap (e ≫ i)).vcomp q)) :
    ∃ (O : Scheme.{0}) (o : O ⟶ D), IsOpenImmersion o ∧ Set.range e ⊆ Set.range o ∧
      IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap (o ≫ i)).vcomp q) := by
  let U : D.Opens := ⟨Set.range e, e.isOpenMap.isOpen_range⟩
  have hr : Set.range e ⊆ Set.range U.ι := by rw [U.range_ι]; exact Set.Subset.rfl
  let a := IsOpenImmersion.lift U.ι e hr
  have ha : a ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have hcomp : Smooth (a ≫ U.ι) := by rw [ha]; infer_instance
  have hsm := Stacks.AlgebraicGeometry.Smooth.of_comp_of_etale a U.ι
  have hsur : Surjective a := by
    constructor
    intro x
    obtain ⟨w,hw⟩ : U.ι x ∈ Set.range e := x.property
    refine ⟨w, U.ι.isOpenEmbedding.injective ?_⟩
    change (a ≫ U.ι) w = _
    rw [ha,hw]
  refine ⟨U, U.ι, inferInstance, hr, ?_⟩
  let p := (schemeStackMap (U.ι ≫ i)).vcomp q
  have hA : IsRepresentableWith
      (fun _ _ r => HoldsViaSome @Smooth r ∧ HoldsViaSome @Surjective r) (schemeStackMap a) := by
    rw [schemeStackMap_def]
    have hs := schemeMap_isRepresentableWith a (P := @Smooth) hsm
    have hj := schemeMap_isRepresentableWith a (P := @Surjective) hsur
    refine ⟨hs.1, hs.2.1, fun T t => ?_⟩
    obtain ⟨R₁, hR₁⟩ := hs.2.2 T t
    obtain ⟨R₂, hR₂⟩ := hj.2.2 T t
    obtain ⟨j, hj'⟩ := space_representation_iso_over_base R₂ R₁
    exact ⟨R₁, hR₁, holdsViaSome_of_iso_over j hj' hR₂⟩
  rw [← ha, Category.assoc, schemeStackMap_comp_eq] at h
  have hc : IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap a).vcomp p) :=
    isRepresentableWith_of_iso (Bicategory.associator (B := SchPseudofunctor.{0})
      (schemeStackMap a) (schemeStackMap (U.ι ≫ i)) q) h
  have hp := hS.diagonal U p
  refine ⟨hp.1, hp.2.1, fun T t => ?_⟩
  obtain ⟨R,_⟩ := hp.2.2 T t
  obtain ⟨Q, φ, hQ, hφ⟩ := spaceRep_vcomp_of_representable (schemeStackMap a) p t hA R
  obtain ⟨Q₀,hQ₀⟩ := hc.2.2 T t
  obtain ⟨j,hj⟩ := space_representation_iso_over_base Q₀ Q
  refine ⟨R, coneSpecialization_smoothCover Q.isAlgebraicSpace R.isAlgebraicSpace φ R.toBase hφ ?_⟩
  rw [← hQ]
  exact holdsViaSome_of_iso_over j hj hQ₀

end HodgeAtoms.Stack
