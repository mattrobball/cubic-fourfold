module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Vanishing of rational cycle classes on a bundle total space descends through
the base change by a finite surjective étale cover of the base. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.transfer"]
theorem vectorBundleBelowRankCycleLocalizationTransfer
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E)
    (S : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map S.hom))) Y)
    (hp : IsFiniteSurjectiveSchemeCoverDMStack Y S p)
    (het : IsRepresentableWith (HoldsViaSome @Etale) p.left) :
    let T := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map S.hom))
    ∀ (hT : IsDeligneMumford T.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack T ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack T)
      (bundle' : AlgebraicVectorBundleTotalSpaceZeroSection T.X hT.1 r
        (stackFiniteLocallyFree_pullback p.left E))
      (φ : StackOver.Hom ⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩
        ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩)
      (sq : TwoCartesianSquare bundle.proj p.left)
      (hapex : sq.apex = bundle'.total.toSchPseudofunctor)
      (hfst : HEq sq.fst φ.left) (hsnd : HEq sq.snd bundle'.proj) (m : ℤ),
      let V' : StackOver (Spec (CommRingCat.of K)) := ⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩
      let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
      (∀ (hV' : IsDeligneMumford V'.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V')
          (W' : {W' : IntegralSubstack.IntegralClosedSubstack V' //
            W'.dimension = WithBot.some (m.toNat : ℕ∞) ∧ 0 ≤ m}),
          Finsupp.single W' (1 : ℚ) ∈ rationalEquivalenceSubspace K V' hV' m) →
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
          (W : {W : IntegralSubstack.IntegralClosedSubstack V //
            W.dimension = WithBot.some (m.toNat : ℕ∞) ∧ 0 ≤ m}),
          Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV m := by
  intro T hT bundle' φ sq hapex hfst hsnd m V' V hvan hV W
  have hV' : IsDeligneMumford
        (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
          StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
          StackOver (Spec (CommRingCat.of K))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
          StackOver (Spec (CommRingCat.of K))) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase T hT r _ bundle'
  obtain ⟨_, _, _, _, _, _, hpfin, hpsurj⟩ := hp
  have hCart : IsTwoCartesian φ.left bundle'.proj bundle.proj p.left :=
    ⟨sq, hapex, hfst, hsnd⟩
  have hφfin := isRepresentableWith_fst_of_isTwoCartesian hCart hpfin
  have hφsurj := isRepresentableWith_fst_of_isTwoCartesian hCart hpsurj
  have hφet := isRepresentableWith_fst_of_isTwoCartesian hCart het
  have hpFinite : IsRepresentableWith
      (fun {Y : TauCeti.AlgebraicGeometry.SchemePresheaf} {T : Scheme} (q : Y ⟶ yoneda.obj T) =>
        ∃ (S : Scheme) (e : yoneda.obj S ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q)))
      φ.left := by
    refine ⟨hφfin.1, hφfin.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hφfin.2.2 T t
    exact ⟨R, hR.2⟩
  have hpφ : IsProperMorphismDMStacks hV' hV φ :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hV' hV φ hpFinite,
      isProperMorphismDMStacks_of_representable_finite_lft hV' hV φ hpFinite,
      isProperMorphismDMStacks_of_representable_finite_separated hV' hV φ hpFinite,
      isProperMorphismDMStacks_of_representable_finite_closed hV' hV φ hpFinite⟩
  have key : ∀ {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor.StrongTrans V.X.toSchPseudofunctor)
      {S : Scheme.{u}} {R : SpaceRep φ.left t} (e : yoneda.obj S ≅ R.space),
      Etale (yoneda.preimage (e.hom ≫ R.toBase)) := by
    intro T' t S R e
    obtain ⟨R', hR'⟩ := hφet.2.2 T' t
    obtain ⟨α, hα⟩ := (holdsViaSome_iff_exists R'.toBase).mp hR'
    obtain ⟨θ, hθ⟩ := spaceRep_space_iso R R'
    let c : α.U ⟶ S := yoneda.preimage (α.a ≫ θ.inv ≫ e.inv)
    have hcmap : yoneda.map c = α.a ≫ θ.inv ≫ e.inv := yoneda.map_preimage _
    have hcatlas : EtaleAtlas (yoneda.map c) := by
      simpa only [hcmap, Iso.symm_hom, Category.assoc] using
        (α.isEtaleAtlas.comp_iso θ.symm).comp_iso e.symm
    obtain ⟨hcEt, hcSurj⟩ := (etaleAtlas_yoneda_map_iff c).mp hcatlas
    have e1 : e.inv ≫ (e.hom ≫ R.toBase) = R.toBase := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have e2 : θ.inv ≫ R.toBase = R'.toBase := by
      rw [← hθ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hcomm : c ≫ yoneda.preimage (e.hom ≫ R.toBase) =
        yoneda.preimage (α.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      calc yoneda.map (c ≫ yoneda.preimage (e.hom ≫ R.toBase))
          = α.a ≫ (θ.inv ≫ (e.inv ≫ (e.hom ≫ R.toBase))) := by
            simp only [yoneda.map_comp, hcmap, yoneda.map_preimage, Category.assoc]
        _ = α.a ≫ (θ.inv ≫ R.toBase) := by rw [e1]
        _ = α.a ≫ R'.toBase := by rw [e2]
        _ = yoneda.map (yoneda.preimage (α.a ≫ R'.toBase)) :=
            (yoneda.map_preimage _).symm
    have hcompEt : Etale (c ≫ yoneda.preimage (e.hom ≫ R.toBase)) := hcomm.symm ▸ hα
    exact HodgeAtoms.SmoothArtin.etale_surjective_precomposition_cancellation c _
      hcEt hcSurj hcompEt
  have hfact : ∀ {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor.StrongTrans V.X.toSchPseudofunctor)
      {U : Scheme.{u}}
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ.left t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      ∃ (S : Scheme.{u}) (q : U ⟶ S) (j : S ⟶ T'), Etale q ∧ Etale j ∧
        yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T')
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ.left t))) = q ≫ j := by
    intro T' t U p hpEt
    obtain ⟨R, hR⟩ := hφfin.2.2 T' t
    obtain ⟨hSrep, S, e, hπfin⟩ := hR
    let j : S ⟶ T' := yoneda.preimage (e.hom ≫ R.toBase)
    have hRbase : R.toBase = e.symm.hom ≫ yoneda.map j := by
      simp only [j, yoneda.map_preimage, Iso.symm_hom]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    obtain ⟨q, hqEt, hfac⟩ := etale_factor_of_spaceRep_scheme R e.symm j hRbase p hpEt
    exact ⟨S, q, j, hqEt, key t e, hfac⟩
  have hφflat : IsFlatMorphismDMStacks φ.left := by
    intro T' t U p hpEt _
    obtain ⟨S, q, j, hqEt, hjEt, hfac⟩ := hfact t p hpEt
    haveI : Etale q := hqEt
    haveI : Etale j := hjEt
    rw [hfac]
    exact MorphismProperty.comp_mem (W := @AlgebraicGeometry.Flat.{u}) q j inferInstance inferInstance
  have hφpure : IsPureRelativeDimensionDMStacks φ.left 0 := by
    intro T' t
    constructor
    · exact exists_etale_surjective_atlas_of_dm_base_change hV' hV φ T' t
    · intro U p hpEt _
      obtain ⟨S, q, j, hqEt, hjEt, hfac⟩ := hfact t p hpEt
      haveI : Etale q := hqEt
      haveI : Etale j := hjEt
      have hqlqf : LocallyQuasiFinite q := LocallyQuasiFinite.of_formallyUnramified q
      have hjlqf : LocallyQuasiFinite j := LocallyQuasiFinite.of_formallyUnramified j
      have hcomp : LocallyQuasiFinite (q ≫ j) := inferInstance
      rw [hfac]
      exact PureRelativeDimension.of_locallyQuasiFinite (q ≫ j)
  obtain ⟨Wst, hWdim, hm0⟩ := W
  have hpoint : ∃ (z : dmFiniteTypeProperStacks.points V'.X)
      (η : dmFiniteTypeProperStacks.points Wst.W.toStack),
      (Classical.choose (exists_continuous_points_map_mk φ.left)) z =
        (Classical.choose (exists_continuous_points_map_mk (Wst.W.inclusionOver V).left)) η ∧
      @closure _ (dmFiniteTypeProperStacks.pointsTopology Wst.W.toStack) {η} = Set.univ := by
    classical
    have hWp := closedSubstack_inherits_stack_properties V Wst
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wst.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hIrr : IrreducibleSpace (dmFiniteTypeProperStacks.points Wst.W.toStack) :=
      Wst.irreducible
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (Wst.W.toStackOver V).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨η, hη⟩ := field_stack_generic_point (Wst.W.toStackOver V) hWp hIrr
    have hηcl : @closure _ (dmFiniteTypeProperStacks.pointsTopology Wst.W.toStack) {η} =
        Set.univ :=
      hη
    let a₀ : StackFieldPoint Wst.W.toStack.toSchPseudofunctor := Quot.out η
    have hηrep : (Quot.mk _ a₀ : dmFiniteTypeProperStacks.points Wst.W.toStack) = η :=
      Quot.out_eq η
    have mkHom : ∀ {Z' : StackInGroupoids.{u}} (S : Scheme.{u})
        (x : Z'.toSchPseudofunctor.obj ⟨op S⟩),
        ∃ ψ : StackInGroupoids.Hom (schemeStack S) Z',
          Nonempty ((ψ.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅ x) :=
      fun {Z'} S x =>
        ⟨(StackInGroupoids.yonedaEquiv S Z').inverse.obj x,
          ⟨(Cat.Hom.toNatIso (Z'.toSchPseudofunctor.mapId _)).app x⟩⟩
    obtain ⟨ψ₀, ⟨eψ₀⟩⟩ := mkHom a₀.S a₀.x
    let t : (schemeStack a₀.S).toSchPseudofunctor.StrongTrans V.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp ψ₀ (Wst.W.inclusionOver V).left
    obtain ⟨R, hR⟩ := hφsurj.2.2 a₀.S t
    obtain ⟨π, hπ⟩ := hR
    obtain ⟨K₀, hK₀, ⟨eS₀⟩⟩ := a₀.isSpecOfField
    let _ := hK₀.toField
    let eS₀ : a₀.S ≅ Spec (CommRingCat.of K₀) := eS₀
    let s₀ : a₀.S := eS₀.inv default
    haveI : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    obtain ⟨u, hu⟩ := Scheme.Hom.surjective (yoneda.preimage (π.a ≫ R.toBase)) s₀
    let ξ : R.space.obj (op π.U) := (π.a.app (op π.U)) (𝟙 π.U)
    let pull := (R.equiv (op π.U)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨ξ⟩⟩)
    let z₀ := pull.fst
    let w₀ := pull.snd
    let e := pull.iso
    have hkey : yoneda.preimage (π.a ≫ R.toBase) = (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) := by
      rw [← Yoneda.fullyFaithful_preimage (π.a ≫ R.toBase)]
      apply Yoneda.fullyFaithful.map_injective
      rw [Functor.map_preimage]
      exact (Yoneda.fullyFaithful.map_preimage (π.a ≫ R.toBase)).symm
    have hg : pt (yoneda.obj a₀.S) w₀ = yoneda.preimage (π.a ≫ R.toBase) := by
      rw [hkey]
      change pt (yoneda.obj a₀.S) w₀ = (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U)
      change pt (yoneda.obj a₀.S) w₀ = R.toBase.app (op π.U) ξ
      change pt (yoneda.obj a₀.S) w₀ =
        pt (yoneda.obj a₀.S) ((R.equiv (op π.U)).obj ⟨⟨ξ⟩⟩).snd
      have hsnd : ((R.equiv (op π.U)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨ξ⟩⟩)).snd = w₀ := rfl
      rw [hsnd]
    let L : Scheme.{u} := Spec (π.U.residueField u)
    let hL : IsSpecOfField L := ⟨π.U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let rk : L ⟶ π.U := π.U.fromSpecResidueField u
    let j : L ⟶ a₀.S := rk ≫ (yoneda.preimage (π.a ≫ R.toBase))
    let aZ : StackFieldPoint V'.X.toSchPseudofunctor :=
      ⟨L, hL, (V'.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.obj z₀⟩
    have h1 : (Classical.choose (exists_continuous_points_map_mk φ.left)) (Quot.mk _ aZ) =
        Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (φ.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk φ.left)).2 aZ
    have h2 : (Classical.choose (exists_continuous_points_map_mk (Wst.W.inclusionOver V).left))
        (Quot.mk _ a₀) =
        Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((Wst.W.inclusionOver V).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk (Wst.W.inclusionOver V).left)).2 a₀
    refine ⟨Quot.mk _ aZ, η, ?_, hηcl⟩
    rw [← hηrep]
    have hClass :
        (Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (φ.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :
          dmFiniteTypeProperStacks.points V.X) =
        (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((Wst.W.inclusionOver V).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :
          dmFiniteTypeProperStacks.points V.X) := by
      let fπ : π.U ⟶ a₀.S := yoneda.preimage (π.a ≫ R.toBase)
      let j' := (rk ≫ fπ).op.toLoc
      have hj' : j' = fπ.op.toLoc ≫ rk.op.toLoc := by simp [j']
      let g' : π.U ⟶ a₀.S := pt (yoneda.obj a₀.S) w₀
      have hg' : g' = fπ := hg
      have w₀eq : ((schemeStack a₀.S).toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩) = w₀ := by
        apply ULift.ext
        apply Discrete.ext
        change fπ ≫ 𝟙 a₀.S = g'
        rw [Category.comp_id, hg']
      have E2 := (Cat.Hom.toNatIso (φ.left.naturality rk.op.toLoc)).app z₀
      have E3 := (V.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso e
      have E4 :=
        (V.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
          (Iso.refl ((t.app ⟨op π.U⟩).toFunctor.obj w₀))
      have natIso :=
        (Cat.Hom.toNatIso (ψ₀.naturality fπ.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩)
      have leaf :
          (Wst.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj
              ((ψ₀.app ⟨op a₀.S⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩)) ≅
            (ψ₀.app ⟨op π.U⟩).toFunctor.obj ⟨⟨g'⟩⟩ :=
        natIso.symm ≪≫ eqToIso (congrArg (ψ₀.app ⟨op π.U⟩).toFunctor.obj w₀eq)
      have natIso2 := leaf
      have E5 :=
        (V.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
          (((Wst.W.inclusionOver V).left.app ⟨op π.U⟩).toFunctor.mapIso natIso2.symm)
      have E6 :=
        (V.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
          (((Wst.W.inclusionOver V).left.app ⟨op π.U⟩).toFunctor.mapIso
            ((Wst.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.mapIso eψ₀))
      have E7 :=
        (Cat.Hom.toNatIso ((Wst.W.inclusionOver V).left.naturality rk.op.toLoc)).app
          ((Wst.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj a₀.x)
      have mc :=
        (Cat.Hom.toNatIso (Wst.W.toStack.toSchPseudofunctor.mapComp
          fπ.op.toLoc rk.op.toLoc)).app a₀.x
      have N := eqToIso
        (congrArg (fun (m : (⟨op a₀.S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨op L⟩) =>
          (Wst.W.toStack.toSchPseudofunctor.map m).toFunctor.obj a₀.x) hj') ≪≫ mc
      have E9 := ((Wst.W.inclusionOver V).left.app ⟨op L⟩).toFunctor.mapIso N
      have E9' : (((Wst.W.inclusionOver V).left.app ⟨op L⟩).toFunctor.obj
        ((Wst.W.toStack.toSchPseudofunctor.map (rk ≫ fπ).op.toLoc).toFunctor.obj a₀.x) ≅
        ((Wst.W.inclusionOver V).left.app ⟨op L⟩).toFunctor.obj
          ((Wst.W.toStack.toSchPseudofunctor.map rk.op.toLoc).toFunctor.obj
            ((Wst.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj a₀.x))) := E9
      have E8 :=
        (Cat.Hom.toNatIso ((Wst.W.inclusionOver V).left.naturality (rk ≫ fπ).op.toLoc)).app a₀.x
      have E1 := (Cat.Hom.toNatIso (V.X.toSchPseudofunctor.mapId ⟨op L⟩)).app
        ((φ.left.app ⟨op L⟩).toFunctor.obj aZ.x)
      have full := E1 ≪≫ E2 ≪≫ E3 ≪≫ E4 ≪≫ E5 ≪≫ E6 ≪≫ E7 ≪≫ (E8 ≪≫ E9).symm
      exact Quot.sound ⟨L, hL, 𝟙 L, rk ≫ fπ, ⟨full⟩⟩
    exact h1.trans (hClass.trans h2.symm)
  obtain ⟨z, η, hzmap, hηgeneric⟩ := hpoint
  obtain ⟨ιW, hιWclosed, hιWspec⟩ := Wst.W.exists_isClosedEmbedding_points
  have hWpchoose : Classical.choose
      (exists_continuous_points_map_mk (Wst.W.inclusionOver V).left) = ιW := by
    funext y
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    have ha := (Classical.choose_spec
      (exists_continuous_points_map_mk (Wst.W.inclusionOver V).left)).2 a
    have hb := hιWspec a
    have hsnd : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((Wst.W.inclusionOver V).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
        dmFiniteTypeProperStacks.points V.X) =
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
      Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    exact ha.trans (hsnd.trans hb.symm)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V'.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI := dmFiniteTypeProperStacks.pointsTopology
    (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
      StackOver (Spec (CommRingCat.of K))).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI := dmFiniteTypeProperStacks.pointsTopology
    (⟨bundle.total, bundle.proj.vcomp Y.toBase⟩ :
      StackOver (Spec (CommRingCat.of K))).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wst.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  set f := Classical.choose (exists_continuous_points_map_mk φ.left) with hfdef
  have hfcont : Continuous f :=
    (Classical.choose_spec (exists_continuous_points_map_mk φ.left)).1
  set C : Set (dmFiniteTypeProperStacks.points
      (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).toOver.left) := f ⁻¹' Set.range ιW with hCdef
  have hCclosed : IsClosed C := hιWclosed.isClosed_range.preimage hfcont
  have hzC : z ∈ C := ⟨η, (hzmap.trans (congr_fun hWpchoose η)).symm⟩
  obtain ⟨Kcomp, hKmem, hKsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({⟨z, hzC⟩} : Set C)) isIrreducible_singleton.closure
  have hzK : (⟨z, hzC⟩ : C) ∈ Kcomp := hKsub (subset_closure (Set.mem_singleton _))
  have hKclosed : IsClosed Kcomp := isClosed_of_mem_irreducibleComponents Kcomp hKmem
  have hKirr : IsIrreducible Kcomp := hKmem.1
  set Tset : Set (dmFiniteTypeProperStacks.points
      (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).toOver.left) := Subtype.val '' Kcomp with hTdef
  have hTclosed : IsClosed Tset := by
    obtain ⟨F, hFclosed, hTF⟩ := isClosed_induced_iff.mp hKclosed
    rw [hTdef, ← hTF, Subtype.image_preimage_val]
    exact hCclosed.inter hFclosed
  have hTirr : IsIrreducible Tset := hKirr.image _ (fun x _ => continuous_subtype_val.continuousWithinAt)
  have hzT : z ∈ Tset := ⟨⟨z, hzC⟩, hzK, rfl⟩
  have hTC : Tset ⊆ C := by
    rw [hTdef]
    rintro w ⟨c, _, rfl⟩
    exact c.2
  obtain ⟨D, hD⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    V' hV' Tset hTclosed hTirr
  obtain ⟨ιD, hιDclosed, hιDs⟩ := D.W.exists_isClosedEmbedding_points
  have hD_range : Set.range ιD = Tset := by
    apply Set.Subset.antisymm
    · intro w hw
      rcases Set.mem_range.mp hw with ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have hcls : (show dmFiniteTypeProperStacks.points V'.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Tset :=
        (hD ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      rw [hιDs a]
      exact hcls
    · intro w hw
      obtain ⟨aw, rfl⟩ := Quot.exists_rep w
      have hprops : D.W.objects.prop ⟨op aw.S⟩ aw.x := (hD aw).mpr hw
      exact ⟨show dmFiniteTypeProperStacks.points D.W.toStack from
          Quot.mk _ ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩,
        hιDs ⟨aw.S, aw.isSpecOfField, ⟨aw.x, hprops⟩⟩⟩
  have hmemF : ∀ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
      Wst.W.objects.prop ⟨op a.S⟩
        ((((D.W.inclusionOver V').left.vcomp φ.left).app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    let aZ : StackFieldPoint V'.X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField,
        ((D.W.inclusionOver V').left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have haZT : (Quot.mk _ aZ : dmFiniteTypeProperStacks.points V'.X) ∈ Tset :=
      (hD aZ).mp a.x.property
    have hbmem : f (Quot.mk _ aZ) ∈ Set.range ιW := hTC haZT
    obtain ⟨b, hb⟩ := hbmem
    obtain ⟨y, hy⟩ := Quot.exists_rep b
    have hAIm : ιW (Quot.mk _ y) = Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := hιWspec y
    have hfclass : f (Quot.mk _ aZ) =
        Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (φ.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk φ.left)).2 aZ
    have hab : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((((D.W.inclusionOver V').left.vcomp φ.left).app ⟨op a.S⟩).toFunctor.obj a.x)⟩ :
          dmFiniteTypeProperStacks.points V.X) =
        Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := by
      have e0 : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((((D.W.inclusionOver V').left.vcomp φ.left).app ⟨op a.S⟩).toFunctor.obj a.x)⟩ :
            dmFiniteTypeProperStacks.points V.X) =
          Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (φ.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ := rfl
      exact e0.trans (hfclass.symm.trans (hb.symm.trans ((congrArg ιW hy.symm).trans hAIm)))
    exact ClosedSubstack.mem_of_points_eq Wst.W
      ⟨a.S, a.isSpecOfField,
        ((((D.W.inclusionOver V').left.vcomp φ.left).app ⟨op a.S⟩).toFunctor.obj a.x)⟩
      ⟨y.S, y.isSpecOfField, y.x.obj⟩ hab y.x.property
  have hDcont : IsContainedInInverseImage φ.left Wst.W D.W := by
    refine (isContainedInInverseImage_iff φ.left Wst.W D.W).mpr ?_
    intro T x hx
    refine (inverseImage_prop_iff φ.left Wst.W.objects T x).mpr ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints D
      ((D.W.inclusionOver V').left.vcomp φ.left) Wst.W hmemF T ⟨x, hx⟩
  have hDcomp : IsInverseImageComponent φ Wst D := by
    refine ⟨hDcont, ?_⟩
    intro D' hD'cont hle
    obtain ⟨ιD', hιD'closed, hιD's⟩ := D'.W.exists_isClosedEmbedding_points
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hrangeC : Set.range ιD' ⊆ C := by
      intro w hw
      obtain ⟨pt, rfl⟩ := hw
      obtain ⟨a', rfl⟩ := Quot.exists_rep pt
      rw [hιD's a']
      have hprop : Wst.W.objects.prop ⟨op a'.S⟩
          ((φ.left.app ⟨op a'.S⟩).toFunctor.obj a'.x.obj) :=
        isContainedInInverseImage_apply hD'cont ⟨op a'.S⟩ a'.x.obj a'.x.property
      refine ⟨Quot.mk _ ⟨a'.S, a'.isSpecOfField,
        ⟨(φ.left.app ⟨op a'.S⟩).toFunctor.obj a'.x.obj, hprop⟩⟩, ?_⟩
      exact (hιWspec ⟨a'.S, a'.isSpecOfField,
        ⟨(φ.left.app ⟨op a'.S⟩).toFunctor.obj a'.x.obj, hprop⟩⟩).trans
        ((Classical.choose_spec (exists_continuous_points_map_mk φ.left)).2
          ⟨a'.S, a'.isSpecOfField, a'.x.obj⟩).symm
    have hle_range : Set.range ιD ⊆ Set.range ιD' := by
      intro w hw
      obtain ⟨pt, rfl⟩ := hw
      obtain ⟨a, rfl⟩ := Quot.exists_rep pt
      rw [hιDs a]
      have hprop' : D'.W.objects.prop ⟨op a.S⟩ a.x.obj :=
        ClosedSubstack.le_iff.mp hle ⟨op a.S⟩ a.x.obj a.x.property
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x.obj, hprop'⟩⟩,
        hιD's ⟨a.S, a.isSpecOfField, ⟨a.x.obj, hprop'⟩⟩⟩
    have hirr_range : IsIrreducible (Set.range ιD') := by
      haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points D'.W.toStack) := D'.irreducible
      have h1 : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points D'.W.toStack)) :=
        IrreducibleSpace.isIrreducible_univ _
      have h2 := h1.image ιD' hιD'closed.continuous.continuousOn
      rwa [Set.image_univ] at h2
    set S' : Set C := Subtype.val ⁻¹' Set.range ιD' with hS'def
    have hS'closed : IsClosed S' := hιD'closed.isClosed_range.preimage continuous_subtype_val
    have hS'irr : IsIrreducible S' := by
      refine ⟨?_, ?_⟩
      · exact ⟨⟨z, hzC⟩, hle_range (hD_range.symm ▸ hzT)⟩
      · intro u v hu hv hune hvne
        obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.mp hu
        obtain ⟨Vv, hVopen, rfl⟩ := isOpen_induced_iff.mp hv
        obtain ⟨a, haS', haU⟩ := hune
        obtain ⟨b, hbS', hbV⟩ := hvne
        obtain ⟨w, hwR, hwU, hwV⟩ := hirr_range.2 U Vv hUopen hVopen
          ⟨Subtype.val a, haS', haU⟩
          ⟨Subtype.val b, hbS', hbV⟩
        exact ⟨⟨w, hrangeC hwR⟩, hwR, hwU, hwV⟩
    have hKS' : Kcomp ⊆ S' := by
      intro x hx
      have hxT : (x : dmFiniteTypeProperStacks.points
          (⟨bundle'.total, bundle'.proj.vcomp T.toBase⟩ :
            StackOver (Spec (CommRingCat.of K))).toOver.left) ∈ Tset := ⟨x, hx, rfl⟩
      have hxrangeD : Subtype.val x ∈ Set.range ιD := by
        rw [hD_range]
        exact hxT
      exact hle_range hxrangeD
    have hS'eq : S' = Kcomp := (hKmem.eq_of_le hS'irr hKS').symm
    have hrangeT : Set.range ιD' ⊆ Tset := by
      intro w hw
      have hwC : w ∈ C := hrangeC hw
      have hmem : (⟨w, hwC⟩ : C) ∈ Kcomp := by
        have h1 : (⟨w, hwC⟩ : C) ∈ S' := hw
        rw [hS'eq] at h1
        exact h1
      exact ⟨⟨w, hwC⟩, hmem, rfl⟩
    refine ClosedSubstack.le_iff.mpr ?_
    intro T' x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints D'
      (D'.W.inclusionOver V').left D.W (fun a => ?_) T' ⟨x, hx⟩
    have hcl : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :
        dmFiniteTypeProperStacks.points V'.X) ∈ Tset := by
      have h1 : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :
          dmFiniteTypeProperStacks.points V'.X) ∈ Set.range ιD' :=
        ⟨Quot.mk _ a, hιD's a⟩
      exact hrangeT h1
    exact (hD ⟨a.S, a.isSpecOfField, a.x.obj⟩).mpr hcl
  let φD : StackInGroupoids.Hom D.W.toStack V.X :=
    (D.W.inclusionOver V').left.vcomp φ.left
  have hmem : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D.W.toStack.toSchPseudofunctor.obj T'),
      Wst.W.objects.prop T' ((φD.app T').toFunctor.obj w) :=
    fun T' w => isContainedInInverseImage_apply hDcont T' w.obj w.property
  let rW := D.W.liftOver Wst.W φ hmem
  have hfac := Wst.W.lift_comp_inclusion φD hmem
  have hrWcomm : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        Wst.W.toStack.toSchPseudofunctor from rW.left) ≫
        (show Wst.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
          (Wst.W.inclusionOver V).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ V'.X.toSchPseudofunctor from
        (D.W.inclusionOver V').left) ≫
        (show V'.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from φ.left)) :=
    ⟨eqToIso hfac⟩
  obtain ⟨δ, hδgen⟩ := integral_points_generic D
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let aδ : StackFieldPoint D.W.toStack.toSchPseudofunctor := Quot.out δ
  have hδrep : (Quot.mk _ aδ : dmFiniteTypeProperStacks.points D.W.toStack) = δ :=
    Quot.out_eq δ
  set η' : dmFiniteTypeProperStacks.points Wst.W.toStack :=
    Quot.mk _ ⟨aδ.S, aδ.isSpecOfField, ((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)⟩ with hη'def
  have hη'eq : ιW η' = f (ιD δ) := by
    have h1 : ιW η' =
        Quot.mk _ ⟨aδ.S, aδ.isSpecOfField,
          ((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x).obj⟩ :=
      hιWspec ⟨aδ.S, aδ.isSpecOfField, ((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)⟩
    have h2 : f (ιD δ) =
        Quot.mk _ ⟨aδ.S, aδ.isSpecOfField,
          (φ.left.app ⟨op aδ.S⟩).toFunctor.obj
            (((D.W.inclusionOver V').left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)⟩ := by
      rw [← hδrep, hιDs aδ]
      exact (Classical.choose_spec (exists_continuous_points_map_mk φ.left)).2
        ⟨aδ.S, aδ.isSpecOfField,
          (((D.W.inclusionOver V').left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)⟩
    have hfac_app : ((Wst.W.inclusionOver V).left.app ⟨op aδ.S⟩).toFunctor.obj
          ((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x) ≅
        (φ.left.app ⟨op aδ.S⟩).toFunctor.obj
          (((D.W.inclusionOver V').left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hfac) ⟨op aδ.S⟩)).app aδ.x
    have hfull :
        (V.X.toSchPseudofunctor.map (𝟙 aδ.S).op.toLoc).toFunctor.obj
          (((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x).obj) ≅
          (V.X.toSchPseudofunctor.map (𝟙 aδ.S).op.toLoc).toFunctor.obj
            ((φ.left.app ⟨op aδ.S⟩).toFunctor.obj
              (((D.W.inclusionOver V').left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)) :=
      (Cat.Hom.toNatIso (V.X.toSchPseudofunctor.mapId ⟨op aδ.S⟩)).app _
        ≪≫ hfac_app
        ≪≫ ((Cat.Hom.toNatIso (V.X.toSchPseudofunctor.mapId ⟨op aδ.S⟩)).app _).symm
    have hcls : (Quot.mk _ ⟨aδ.S, aδ.isSpecOfField,
          ((rW.left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x).obj⟩ :
          dmFiniteTypeProperStacks.points V.X) =
        Quot.mk _ ⟨aδ.S, aδ.isSpecOfField,
          (φ.left.app ⟨op aδ.S⟩).toFunctor.obj
            (((D.W.inclusionOver V').left.app ⟨op aδ.S⟩).toFunctor.obj aδ.x)⟩ :=
      Quot.sound ⟨aδ.S, aδ.isSpecOfField, 𝟙 _, 𝟙 _, ⟨hfull⟩⟩
    exact h1.trans (hcls.trans h2.symm)
  have hTclosure : closure ({ιD δ} : Set (dmFiniteTypeProperStacks.points V'.X)) = Tset := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr (by
        rw [← hδrep, hιDs aδ]
        exact (hD ⟨aδ.S, aδ.isSpecOfField, aδ.x.obj⟩).mp aδ.x.property)) hTclosed
    · rw [← hD_range, ← Set.image_univ]
      have hδcl : closure ({δ} : Set (dmFiniteTypeProperStacks.points D.W.toStack)) =
          Set.univ := hδgen
      rw [← hδcl]
      have himg := image_closure_subset_closure_image (s := ({δ} : Set _))
        hιDclosed.continuous
      rwa [Set.image_singleton] at himg
  have hη'gen : closure ({η'} : Set (dmFiniteTypeProperStacks.points Wst.W.toStack)) =
      Set.univ := by
    have hemb : closure ({η'} : Set (dmFiniteTypeProperStacks.points Wst.W.toStack)) =
        ιW ⁻¹' closure (ιW '' {η'}) :=
      hιWclosed.isEmbedding.closure_eq_preimage_closure_image _
    rw [Set.image_singleton] at hemb
    rw [hemb, Set.eq_univ_iff_forall]
    intro y
    have h1 : ιW η ∈ closure ({ιW η'} : Set (dmFiniteTypeProperStacks.points V.X)) := by
      have hzmem : z ∈ closure ({ιD δ} : Set (dmFiniteTypeProperStacks.points V'.X)) := by
        rw [hTclosure]
        exact hzT
      have h2 := image_closure_subset_closure_image (s := ({ιD δ} : Set _)) hfcont
      have h3 : f z ∈ closure ({f (ιD δ)} : Set (dmFiniteTypeProperStacks.points V.X)) :=
        (Set.image_singleton (f := f) (a := ιD δ)) ▸ h2 ⟨z, hzmem, rfl⟩
      rw [← hη'eq] at h3
      have hfz : f z = ιW η := hzmap.trans (congr_fun hWpchoose η)
      rwa [hfz] at h3
    have h2 : closure ({ιW η} : Set (dmFiniteTypeProperStacks.points V.X)) ⊆
        closure ({ιW η'} : Set (dmFiniteTypeProperStacks.points V.X)) :=
      closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : Set.range ιW ⊆ closure ({ιW η} : Set (dmFiniteTypeProperStacks.points V.X)) := by
      intro w hw
      obtain ⟨y, rfl⟩ := hw
      have h4 := image_closure_subset_closure_image (s := ({η} : Set _))
        hιWclosed.continuous
      rw [Set.image_singleton] at h4
      apply h4
      rw [hηgeneric]
      exact ⟨y, Set.mem_univ y, rfl⟩
    exact h2 (h3 ⟨y, rfl⟩)
  have hdenseW : @Dense (dmFiniteTypeProperStacks.points Wst.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Wst.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points Wst.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (rW.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    refine dense_iff_closure_eq.mpr ?_
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hη'gen]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ⟨aδ, rfl⟩
  have hDdim : D.dimension = WithBot.some (Int.toNat m : ℕ∞) := by
    have h := flat_pullback_dimension_over_field K hV' hV φ hφflat 0 hφpure m Wst hWdim hm0 D
      hDcomp
    simpa using h
  obtain ⟨V₀, r', d', hprop', hiso', hdense', hdeg, hval, _hzero⟩ :=
    cyclePushforward_single_spec hV' hV φ hpφ m ⟨D, hDdim, hm0⟩
  obtain ⟨hiso⟩ := hiso'
  obtain ⟨hrcom⟩ := hrWcomm
  have hVW : Wst = V₀ :=
    (reducedImage_unique D V₀ Wst r' rW ⟨hiso.trans hrcom.symm⟩ hdense' hdenseW).symm
  subst hVW
  have hdeg' : HasCoarseDegree D Wst r' d' := hdeg
  obtain ⟨A, Bq, g, hAi, hBi, hgd, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda,
    hob, hdb, hsq, hfin⟩ := compatibleDenseAffineOpens D Wst r' hprop' hdense'
  let : Algebra Bq.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hfin' : FiniteDimensional Bq.functionField A.functionField :=
    hfin (hDdim.trans hWdim.symm)
  have hCDdeg : HasCoarseDegree D Wst r' (Module.finrank Bq.functionField A.functionField) :=
    ⟨A, Bq, g, hAi, hBi, hgd, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda, hob,
      hdb, hsq, rfl⟩
  have hfr0 : Module.finrank Bq.functionField A.functionField ≠ 0 := by
    have hpos : 0 < Module.finrank Bq.functionField A.functionField :=
      Module.finrank_pos (R := Bq.functionField) (M := A.functionField)
    exact ne_of_gt hpos
  have hd_eq : d' = Module.finrank Bq.functionField A.functionField :=
    (HasCoarseDegree.unique ⟨Iso.refl _⟩ hCDdeg hdeg').symm
  have hgenlift : cyclePushforward hV' hV φ hpφ m (Finsupp.single ⟨D, hDdim, hm0⟩ (1 : ℚ)) =
      ((d' : ℚ) * (IntegralSubstack.genericStabilizerOrder V Wst : ℚ) /
        (IntegralSubstack.genericStabilizerOrder V' D : ℚ)) •
        Finsupp.single ⟨Wst, hWdim, hm0⟩ (1 : ℚ) := by
    rw [hval ⟨hWdim, hm0⟩, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hc0 : ((d' : ℚ) * (IntegralSubstack.genericStabilizerOrder V Wst : ℚ) /
      (IntegralSubstack.genericStabilizerOrder V' D : ℚ)) ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr hfr0)
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (IntegralSubstack.genericStabilizerOrder_pos V Wst))))
      (Nat.cast_ne_zero.mpr
        (Nat.pos_iff_ne_zero.mp (IntegralSubstack.genericStabilizerOrder_pos V' D)))
  have hD'mem : Finsupp.single ⟨D, hDdim, hm0⟩ (1 : ℚ) ∈
      rationalEquivalenceSubspace K V' hV' m := hvan hV' ⟨D, hDdim, hm0⟩
  have hmem : cyclePushforward hV' hV φ hpφ m (Finsupp.single ⟨D, hDdim, hm0⟩ (1 : ℚ)) ∈
      rationalEquivalenceSubspace K V hV m := by
    have hle := cyclePushforward_preservesRationalEquivalence K m hV' hV φ hpφ
    exact SetLike.le_def.mp hle
      (Submodule.mem_map.mpr ⟨Finsupp.single ⟨D, hDdim, hm0⟩ (1 : ℚ), hD'mem, rfl⟩)
  rw [hgenlift] at hmem
  have hgoal : Finsupp.single
        (⟨Wst, hWdim, hm0⟩ : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) (1 : ℚ) =
      (((d' : ℚ) * (IntegralSubstack.genericStabilizerOrder V Wst : ℚ) /
        (IntegralSubstack.genericStabilizerOrder V' D : ℚ)))⁻¹ •
        (((d' : ℚ) * (IntegralSubstack.genericStabilizerOrder V Wst : ℚ) /
          (IntegralSubstack.genericStabilizerOrder V' D : ℚ)) •
          Finsupp.single
            (⟨Wst, hWdim, hm0⟩ : {W : IntegralSubstack.IntegralClosedSubstack V //
              W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) (1 : ℚ)) := by
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hgoal]
  exact Submodule.smul_mem _ _ hmem

end HodgeAtoms.Stack
