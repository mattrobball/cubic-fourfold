module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.square_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.square_gamma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.square_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.square_cover
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_triangle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_tuples
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
/-- The functions of the source of `f` as a module on the target, and the map to them. -/
local notation "fun(" f "," hS "," hX ")" =>
  (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj (𝟙_ (SheafOfModules.{1}
    (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _)))))
local notation "res(" f "," hS "," hX ")" =>
  Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism f hS hX)


/-- The functions on `U` are the pairs of functions on `L` and `R` that agree on `Z`, and functions on
`Z` extend to `L` locally on `U`. -/
abbrev FunctionsGlue {U L R Z : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R) (hZ : IsDeligneMumford Z)
    (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U) (s : StackInGroupoids.Hom Z U) :
    Prop :=
  ∃ (f : fun(l,hU,hL) ⟶ fun(s,hU,hZ)) (g : fun(r,hU,hR) ⟶ fun(s,hU,hZ)),
    res(l,hU,hL) ≫ f = res(s,hU,hZ) ∧ res(r,hU,hR) ≫ g = res(s,hU,hZ) ∧
    IsPullback res(l,hU,hL) res(r,hU,hR) f g ∧ Epi f

private theorem surjective_of_sections {A A' M M' : Type*} [CommRing A] [CommRing A'] [AddCommGroup M]
    [CommRing M'] (e : A ≃+* A') (E : M ≃+ M') (f : A → M) (g : A' →+* M')
    (h : ∀ r, E (f r) = g (e r)) (hg : Function.Surjective g) : Function.Surjective f := by
  intro m
  obtain ⟨a, ha⟩ := hg (E m)
  exact ⟨e.symm a, E.injective (by rw [h, e.apply_symm_apply, ha])⟩

private theorem zero_iff_of_sections {A A' M M' : Type*} [CommRing A] [CommRing A'] [AddCommGroup M]
    [CommRing M'] (e : A ≃+* A') (E : M ≃+ M') (f : A → M) (g : A' →+* M')
    (h : ∀ r, E (f r) = g (e r)) (r : A) : f r = 0 ↔ g (e r) = 0 := by
  rw [← h, map_eq_zero_iff E E.injective]

/-- **Functions on a stack glued from two closed pieces.** Let `l` and `r` be maps to `U` and `s` a
map to `U`, and suppose that on an étale atlas `V` of `U` they become the two legs and the common
part of a pushout of schemes along closed immersions. Then the functions on `U` are the pairs of
functions on the two pieces that agree on the common part, and every function on the common part
extends to the first piece, locally on `U`. -/
theorem structureSheaf_glued_square {U L R Z : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (hZ : IsDeligneMumford Z) (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U)
    (s : StackInGroupoids.Hom Z U) {V VL VR VZ : Scheme.{0}}
    (v : StackInGroupoids.Hom (schemeStack V) U)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hv' : IsRepresentableWith (HoldsViaSome @Surjective) v)
    {jL : VZ ⟶ VL} {jR : VZ ⟶ VR} {iL : VL ⟶ V} {iR : VR ⟶ V}
    [IsClosedImmersion jL] [IsClosedImmersion jR] [IsClosedImmersion iL] [IsClosedImmersion iR]
    (_ : IsPushout jL jR iL iR)
    (_ : ∃ q, IsTwoCartesian q (schemeStackMap iL) l v)
    (_ : ∃ q, IsTwoCartesian q (schemeStackMap iR) r v)
    (_ : ∃ q, IsTwoCartesian q (schemeStackMap (jL ≫ iL)) s v) :
    FunctionsGlue hU hL hR hZ l r s := by
  rename_i hpush cL cR cZ
  obtain ⟨qL, cartL⟩ := cL
  obtain ⟨qR, cartR⟩ := cR
  obtain ⟨qZ, cartZ⟩ := cZ
  suffices h : ∃ (f : fun(l,hU,hL) ⟶ fun(s,hU,hZ)) (g : fun(r,hU,hR) ⟶ fun(s,hU,hZ)),
      res(l,hU,hL) ≫ f = res(s,hU,hZ) ∧ res(r,hU,hR) ≫ g = res(s,hU,hZ) ∧
      IsPullback res(l,hU,hL) res(r,hU,hR) f g ∧ Epi f ∧ Epi g by
    obtain ⟨f, g, hf, hg, hp, ef, -⟩ := h
    exact ⟨f, g, hf, hg, hp, ef⟩
  refine exists_glue_of_charts (J := etaleTopology U.toSchPseudofunctor) res(l,hU,hL) res(r,hU,hR)
    res(s,hU,hZ) (IsAffineAtlasChart v)
    (fun W S hS => affineAtlasChart_cover hU v hv hv' W S (fun _ f h => hS f h)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rintro W ⟨T, eT, t, ⟨θ⟩, _, hT⟩
  · obtain ⟨E, hE⟩ := glued_sections_res (hU := hU) (hX := hL) hv cartL W eT t θ
    exact surjective_of_sections (gluedBaseEquiv W eT) E _ _ hE (gluedGamma_surjective t)
  · obtain ⟨E, hE⟩ := glued_sections_res (hU := hU) (hX := hR) hv cartR W eT t θ
    exact surjective_of_sections (gluedBaseEquiv W eT) E _ _ hE (gluedGamma_surjective t)
  · obtain ⟨E, hE⟩ := glued_sections_res (hU := hU) (hX := hZ) hv cartZ W eT t θ
    exact surjective_of_sections (gluedBaseEquiv W eT) E _ _ hE (gluedGamma_surjective t)
  all_goals
    obtain ⟨EL, hEL⟩ := glued_sections_res (hU := hU) (hX := hL) hv cartL W eT t θ
    obtain ⟨ER, hER⟩ := glued_sections_res (hU := hU) (hX := hR) hv cartR W eT t θ
    obtain ⟨EZ, hEZ⟩ := glued_sections_res (hU := hU) (hX := hZ) hv cartZ W eT t θ
    have kL := zero_iff_of_sections (gluedBaseEquiv W eT) EL _ _ hEL
    have kR := zero_iff_of_sections (gluedBaseEquiv W eT) ER _ _ hER
    have kZ := zero_iff_of_sections (gluedBaseEquiv W eT) EZ _ _ hEZ
    obtain ⟨g0, g1⟩ := gluedGamma_ker hpush t hT
  · intro x h h'
    exact (map_eq_zero_iff _ (gluedBaseEquiv W eT).injective).mp (g0 _ ((kL x).mp h) ((kR x).mp h'))
  · intro x h
    obtain ⟨b, c, hbc, hb, hc⟩ := g1 _ ((kZ x).mp h)
    refine ⟨(gluedBaseEquiv W eT).symm b, (gluedBaseEquiv W eT).symm c, ?_, (kL _).mpr ?_,
      (kR _).mpr ?_⟩
    · apply (gluedBaseEquiv W eT).injective
      rw [hbc]
      exact ((map_add (gluedBaseEquiv W eT) _ _).trans (congrArg₂ (· + ·)
        ((gluedBaseEquiv W eT).apply_symm_apply b) ((gluedBaseEquiv W eT).apply_symm_apply c))).symm
    · rw [RingEquiv.apply_symm_apply]; exact hb
    · rw [RingEquiv.apply_symm_apply]; exact hc
  · intro x h
    exact (kZ x).mpr (gluedGamma_zero_of_comp rfl t _ ((kL x).mp h))
  · intro x h
    exact (kZ x).mpr (gluedGamma_zero_of_comp hpush.w.symm t _ ((kR x).mp h))

end HodgeAtoms
