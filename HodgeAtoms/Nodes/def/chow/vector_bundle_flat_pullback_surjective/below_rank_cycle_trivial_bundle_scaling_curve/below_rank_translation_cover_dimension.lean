module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.etale_atlas_invariants
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_iso_equiv

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem isRepresentableWith_precomp_presheaf_iso
    {P : BaseHomProperty.{u}} {F Q : SchemePresheaf.{u}} {G : SchPseudofunctor.{u}}
    (e : Q ≅ F)
    (q : (Pseudofunctor.ofPresheaf.{u + 1} F).StrongTrans G)
    (h : IsRepresentableWith P q) :
    IsRepresentableWith P ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).vcomp q) := by
  rw [← presheafIsoEquiv_hom.{u + 1} e]
  exact IsRepresentableWith.comp_equivalence (presheafIsoEquiv.{u + 1} e) h

/-- Naturality of the stack-points map of a scheme morphism with respect to the canonical
homeomorphisms between schemes and their stack point spaces. -/
theorem stackPointsMap_ofPresheaf_ofScheme_id_public {S U : Scheme.{u}} (f : S ⟶ U) (s : S) :
    stackPointsMap (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
        ofPresheafHom (yoneda.map f))
      (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) s) =
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
      (f s) := by
  have hKs : IsSpecOfField (Spec (S.residueField s)) :=
    ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
  have hKz : IsSpecOfField (Spec (U.residueField (f s))) :=
    ⟨U.residueField (f s), Field.toIsField _, ⟨Iso.refl _⟩⟩
  have hr : Spec.map (f.residueFieldMap s) ≫ U.fromSpecResidueField (f s) =
      S.fromSpecResidueField s ≫ f :=
    f.SpecMap_residueFieldMap_fromSpecResidueField s
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
  change stackPointsMap (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
      ofPresheafHom (yoneda.map f))
      (Quot.mk _ (⟨Spec (S.residueField s), hKs,
        ((schemeStack S).toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          (((Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor).app
            (.mk (op S))).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))⟩ :
        StackFieldPoint (schemeStack S).toSchPseudofunctor)) = _
  rw [stackPointsMap_mk]
  refine StackPoints.mk_eq_of_pullback_iso hKs hKz hKs (𝟙 _)
    (Spec.map (f.residueFieldMap s)) (eqToIso ?_)
  apply pt_injective (P := yoneda.obj U)
  change 𝟙 _ ≫ ((S.fromSpecResidueField s ≫ 𝟙 S) ≫ f) =
    Spec.map (f.residueFieldMap s) ≫ U.fromSpecResidueField (f s) ≫ 𝟙 U
  simp only [Category.id_comp, Category.comp_id, hr]

private theorem surjective_of_isRepresentableWith_surjective
    {S U : Scheme.{u}} (f : S ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Surjective)
      (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
        ofPresheafHom (yoneda.map f))) :
    Surjective f := by
  have hpts : Function.Surjective
      (stackPointsMap (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
        ofPresheafHom (yoneda.map f))) := by
    have h' := finiteInertia_sliceQuotientAlgebraic_points S (schemeStack U)
      (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
        ofPresheafHom (yoneda.map f)) h
    -- identify the chosen continuous map with `stackPointsMap`
    have heq : Classical.choose (stackPoints_map_continuous
        (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
          ofPresheafHom (yoneda.map f))) =
        stackPointsMap (show StackInGroupoids.Hom (schemeStack S) (schemeStack U) from
          ofPresheafHom (yoneda.map f)) := by
      rw [← pointsMaps_choose_eq]
      funext q
      induction q using Quot.ind with
      | _ a =>
        obtain ⟨T, hT, x⟩ := a
        rw [stackPointsMap_mk]
        exact pointsMap_mk _ T hT x
    rw [← heq]
    intro y
    have := h' y
    simpa only [Set.mem_range] using this
  have hφS := isHomeomorph_stackPointsOfScheme_id S
  have hφU := isHomeomorph_stackPointsOfScheme_id U
  refine ⟨fun u => ?_⟩
  obtain ⟨y, hy⟩ := hpts (StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) u)
  obtain ⟨s, rfl⟩ := hφS.surjective y
  refine ⟨s, ?_⟩
  have hnat := stackPointsMap_ofPresheaf_ofScheme_id_public f s
  rw [hnat] at hy
  exact hφU.injective hy


/-- Step of `below_rank_translation_map`: a finite surjective scheme cover of an
integral closed substack of dimension `m` has source of topological Krull dimension `m`. -/
@[blueprint "below_rank_translation_cover_dimension"]
theorem belowRankTranslationCoverDimension
    {K : Type u} [Field K] {V : StackOver (Spec (CommRingCat.of K))}
    (hV : IsDeligneMumford V.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
    (m : ℤ) (hm : 0 ≤ m)
    (W : {W : IntegralSubstack.IntegralClosedSubstack V //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (N : Over (Spec (CommRingCat.of K))) (hNint : IsIntegral N.left)
    (ι : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
      (W.1.W.toStackOver V))
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack (W.1.W.toStackOver V) N ι) :
    topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞) := by
  classical
  letI : IsIntegral N.left := hNint
  obtain ⟨U, uw, het, hsj⟩ := W.1.etaleAtlas_exists
  have hWdim : topologicalKrullDim U = W.1.dimension :=
    W.1.dimension_eq_atlas U uw het hsj
  have hrep := hcover.2.2.2.2.2.2.1
  have hpSurj := hcover.2.2.2.2.2.2.2
  obtain ⟨R, hR⟩ := hrep.2.2 U uw
  obtain ⟨hRrep, S, e, hf_fin⟩ := hR
  let f : S ⟶ U := yoneda.preimage (e.hom ≫ R.toBase)
  let g : S ⟶ N.left := yoneda.preimage (e.hom ≫ R.toSource)
  haveI : IsFinite f := hf_fin
  have hF : IsGroupoidValued (schemeStack N.left).toSchPseudofunctor :=
    (schemeStack N.left).isGroupoid
  have hfstE := SpaceRep.firstProjection_isRepresentableWith R hF het
  have hfstS := SpaceRep.firstProjection_isRepresentableWith R hF hsj
  have hfstE' : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom R.toSource) :=
    isRepresentableWith_of_iso (SpaceRep.bicategoricalEquivalenceToSource R) hfstE
  have hfstS' : IsRepresentableWith (HoldsViaSome @Surjective) (ofPresheafHom R.toSource) :=
    isRepresentableWith_of_iso (SpaceRep.bicategoricalEquivalenceToSource R) hfstS
  have hgE : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom (e.hom ≫ R.toSource)) := by
    have h := isRepresentableWith_precomp_presheaf_iso e (ofPresheafHom R.toSource) hfstE'
    exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp e.hom R.toSource).symm h
  have hgS : IsRepresentableWith (HoldsViaSome @Surjective)
      (ofPresheafHom (e.hom ≫ R.toSource)) := by
    have h := isRepresentableWith_precomp_presheaf_iso e (ofPresheafHom R.toSource) hfstS'
    exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp e.hom R.toSource).symm h
  have hg_inv : IsReduced S ∧ topologicalKrullDim S = topologicalKrullDim N.left :=
    schemeWholeSubstack_etaleAtlasInvariants S
      (show StackInGroupoids.Hom (schemeStack S) (schemeStack N.left) from
        ofPresheafHom (e.hom ≫ R.toSource)) hgE hgS
  have hsndS0 : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι.left uw) :=
    twoFibreProductSnd_isRepresentableWith ι.left uw hpSurj
  have hsndS1 : IsRepresentableWith (HoldsViaSome @Surjective)
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι.left uw)) :=
    IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hsndS0
  have hsndS2 : IsRepresentableWith (HoldsViaSome @Surjective) (ofPresheafHom R.toBase) :=
    isRepresentableWith_of_iso (SpaceRep.bicategoricalEquivalenceToBase R) hsndS1
  have hsndS : IsRepresentableWith (HoldsViaSome @Surjective)
      (ofPresheafHom (e.hom ≫ R.toBase)) := by
    have h := isRepresentableWith_precomp_presheaf_iso e (ofPresheafHom R.toBase) hsndS2
    exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp e.hom R.toBase).symm h
  have hmap : yoneda.map f = e.hom ≫ R.toBase := yoneda.map_preimage _
  have hfSurj : Surjective f := by
    apply surjective_of_isRepresentableWith_surjective f
    rw [hmap]
    exact hsndS
  haveI : Surjective f := hfSurj
  have hf_closed : IsClosedMap f :=
    UniversallyClosed.universally_isClosedMap _ _ _ IsPullback.of_id_snd
  have hdimS_U : topologicalKrullDim S = topologicalKrullDim U :=
    f.topologicalKrullDim_eq_of_isClosedMap_of_surjective hf_closed
  rw [← hg_inv.2, hdimS_U, hWdim, W.2.1]

end HodgeAtoms.Stack
