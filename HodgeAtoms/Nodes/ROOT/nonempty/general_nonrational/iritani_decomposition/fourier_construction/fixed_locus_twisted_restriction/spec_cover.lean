module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.Sites.BigZariski
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Refine two étale covering families simultaneously by spectra of rings. -/
theorem bigJFixed_spec_cover {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {I J : Type*} {X : I → AlgebraicSpaceEtaleObject Q.toSchPseudofunctor}
    {Y : J → AlgebraicSpaceEtaleObject Q.toSchPseudofunctor}
    (hX : (etaleTopology Q.toSchPseudofunctor).CoversTop X)
    (hY : (etaleTopology Q.toSchPseudofunctor).CoversTop Y)
    (V : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor) :
    ∃ S : Presieve V, Sieve.generate S ∈ etaleTopology Q.toSchPseudofunctor V ∧
      ∀ {W} (i : W ⟶ V), S i → ∃ (R : CommRingCat.{0})
        (v : StackInGroupoids.Hom (schemeStack (Spec R)) Q)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
        W = ⟨AlgSpace.ofScheme.obj (Spec R), v, hv⟩ ∧
        (∃ k, Nonempty (W ⟶ X k)) ∧ (∃ l, Nonempty (W ⟶ Y l)) := by
  let S : Presieve V := fun {W} _ => ∃ (R : CommRingCat.{0})
        (v : StackInGroupoids.Hom (schemeStack (Spec R)) Q)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
        W = ⟨AlgSpace.ofScheme.obj (Spec R), v, hv⟩ ∧
        (∃ k, Nonempty (W ⟶ X k)) ∧ (∃ l, Nonempty (W ⟶ Y l))
  refine ⟨S, ?_, fun _ h => h⟩
  let T := etaleTopology Q.toSchPseudofunctor
  refine T.transitive (T.intersection_covering (hX V) (hY V)) _ ?_
  rintro W₁ f ⟨⟨k,⟨a⟩⟩,⟨l,⟨b⟩⟩⟩
  apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
  · intro Z q _
    exact HodgeAtoms.Stack.etaleSiteHom_isEtale Q hQ q
  intro pt
  obtain ⟨A, u, hu⟩ := W₁.V.property.exists_etaleAtlas
  obtain ⟨x, hx⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective u hu pt
  let idx := A.affineCover.idx x
  obtain ⟨R, hR⟩ := A.exists_spec_affineCover_X idx
  let U := Spec R
  let ι : U ⟶ A := eqToHom hR.symm ≫ A.affineCover.f idx
  have hi : Etale ι := by unfold ι; infer_instance
  obtain ⟨s, hs⟩ := A.affineCover.covers x
  obtain ⟨z, hz⟩ := (eqToHom hR.symm).surjective s
  let ψ : yoneda.obj U ⟶ W₁.V.obj := yoneda.map ι ≫ u
  have : (MorphismProperty.presheaf (@Etale :
      MorphismProperty Scheme.{0})).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (P := (@Etale : MorphismProperty Scheme.{0})) (F := yoneda)
  have hψ : MorphismProperty.presheaf @Etale ψ :=
    MorphismProperty.comp_mem (MorphismProperty.presheaf @Etale) (yoneda.map ι) u
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) hi) hu.etale
  let v : StackInGroupoids.Hom (schemeStack U) Q := (ofPresheafHom ψ).vcomp W₁.v
  have hv := HodgeAtoms.Stack.compositionRepresentableEtale (ofPresheafHom ψ) W₁.v
    (HodgeAtoms.Stack.isRepresentableEtale_of_presheaf ψ hψ) W₁.isEtale
  let W : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,v,hv⟩
  let q : W ⟶ W₁ := ⟨⟨ψ⟩, @Iso.refl _ Pseudofunctor.StrongTrans.homCategory v⟩
  refine ⟨W, q, ?_, schemePoint U z, ?_⟩
  swap
  · change Points.map (yoneda.map ι ≫ u) (schemePoint U z) = pt
    have hι : ι z = x := (congrArg (A.affineCover.f idx) hz).trans hs
    rw [pointsMap_comp, schemePoint_map, hι]
    exact hx
  exact Sieve.le_generate S W (q ≫ f) ⟨R,v,hv,rfl,⟨k,⟨q ≫ a⟩⟩,⟨l,⟨q ≫ b⟩⟩⟩
end HodgeAtoms
