module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_of_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.stack_over_alg_space_atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.smooth_flat_pullback_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Top-degree restriction to a nonempty affine open of an integral scheme is injective on
rational Chow groups and sends the whole class to the whole class: for an integral scheme
`Z` over `K` whose stack is separated of finite type, an integer `m ≥ 0`, and the whole
integral closed substack `WZ` of dimension `m`, there are a nonempty affine open subscheme
`U` of `Z` with `j : U → Z` the open immersion, inducing a representable open immersion
`g` of stacks, the map induced by `j`, that is flat of pure relative dimension `0`, and
the whole integral closed substack `WU` of the stack of `U`, also of dimension `m`, such
that the rational Chow flat
pullback along `g` in degree `m` is injective and takes the class of `WZ` to the class of
`WU` (up to the degree cast `m = m + 0`). -/
@[blueprint "segre_zero_gen_top_restriction"]
theorem segreZero_gen_top_restriction
    {K : Type u} [Field K]
    (Z : Over (Spec (CommRingCat.of K))) (hZint : IsIntegral Z.left)
    (hTZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (m : ℤ) (hm : 0 ≤ m)
    (WZ : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hWZtop : WZ.W.objects.prop = ⊤)
    (hWZdim : WZ.dimension = WithBot.some (Int.toNat m : ℕ∞)) :
    ∃ (U : Scheme.{u}) (j : U ⟶ Z.left) (hj : IsOpenImmersion j) (_ : Nonempty U)
      (hUaff : IsAffine U) (hUint : IsIntegral U)
      (hTU : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))))
      (g : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (hgOpen : representableOpenImmersion
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))).X.toSchPseudofunctor
        g.left)
      (hgFlat : IsFlatMorphismDMStacks g.left)
      (hgDim : IsPureRelativeDimensionDMStacks g.left 0)
      (hgind : g = StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map j)
        (by exact (AlgSpace.ofScheme.map_comp j Z.hom).symm)))
      (WU : IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))))
      (hWUtop : WU.W.objects.prop = ⊤)
      (hWUdim : WU.dimension = WithBot.some (Int.toNat m : ℕ∞)),
      Function.Injective (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim m) ∧
        rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim m
          ((rationalChowQuotientComparison
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hTZ m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)))) =
          cast (congrArg (rationalChowGroup
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))).X)
            (by simp : m = m + ((0 : ℕ) : ℤ)))
            ((rationalChowQuotientComparison
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))) hTU m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ)))) := by
  classical
  -- Step 1: pick a nonempty affine open subscheme U of the integral scheme Z.left
  have : IsIntegral Z.left := hZint
  have hZne : Nonempty Z.left := inferInstance
  let z₀ : Z.left := Classical.arbitrary Z.left
  let i₀ := Z.left.affineCover.idx z₀
  let U : Scheme.{u} := Z.left.affineCover.X i₀
  let j : U ⟶ Z.left := Z.left.affineCover.f i₀
  have hj : IsOpenImmersion j := inferInstance
  have hUne : Nonempty U := by
    obtain ⟨u, -⟩ := Z.left.affineCover.covers z₀
    exact ⟨u⟩
  have hUaff : IsAffine U := inferInstance
  have hUint : IsIntegral U := isIntegral_of_isOpenImmersion j
  -- Abbreviations for the stacks of Z and U
  let XZ : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
  let XU : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))
  -- Step 2: define g : XU → XZ induced by j, and prove hgOpen, hgFlat, hgDim
  let g : StackOver.Hom XU XZ :=
    StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map j)
      (by exact (AlgSpace.ofScheme.map_comp j Z.hom).symm))
  have hgind : g = StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map j)
      (by exact (AlgSpace.ofScheme.map_comp j Z.hom).symm)) := rfl
  have hgOpen : representableOpenImmersion XZ.X.toSchPseudofunctor XU.X.toSchPseudofunctor g.left := by
    have h1 := representableOpenImmersion_schemeMap j
    have hgleft : g.left = HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map j).hom :=
      StackOver.ofAlgSpaceMap_left _
    rw [hgleft]
    exact h1
  obtain ⟨hgFlat, hgDim⟩ := representableOpenImmersion_flat_pure_zero g.left hgOpen
  -- Helper: identity of a scheme stack is representable with any property containing identities
  have id_repWith : ∀ (S : Scheme.{u}) (P : MorphismProperty Scheme.{u}),
      (∀ T : Scheme.{u}, P (𝟙 T)) →
      IsRepresentableWith (HoldsViaSome P)
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) := by
    intro S P hP
    refine ⟨(schemeStack S).isGroupoid, (schemeStack S).isGroupoid, fun T t => ?_⟩
    let τ : T ⟶ S := yoneda.preimage (homOfStrongTrans t)
    let idM : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj S))
        (ofAlgSpace (AlgSpace.ofScheme.obj S)) :=
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let p₁ : yoneda.obj T ⟶ (AlgSpace.ofScheme.obj S).obj := yoneda.map τ
    let p₂ : yoneda.obj T ⟶ yoneda.obj T := 𝟙 (yoneda.obj T)
    have ht : homOfStrongTrans t = yoneda.map τ := by simp [τ]
    have hp : IsPullback p₁ p₂ (homOfStrongTrans idM) (homOfStrongTrans t) := by
      refine IsPullback.of_forall_isPullback_app fun b => ?_
      rw [Limits.Types.isPullback_iff]
      have ht_app : ∀ x : b.unop ⟶ T,
          (homOfStrongTrans t).app b x = x ≫ τ := by
        intro x
        exact congrArg (fun φ : yoneda.obj T ⟶ yoneda.obj S => φ.app b x) ht
      refine ⟨?_, ?_, ?_⟩
      · ext x
        change x ≫ τ = (homOfStrongTrans t).app b x
        exact (ht_app x).symm
      · rintro x y ⟨-, h2⟩
        exact h2
      · intro x y hxy
        exact ⟨y, by
          change y ≫ τ = x
          rw [← ht_app y]
          exact hxy.symm, rfl⟩
    have hPT : IsAlgebraicSpace (yoneda.obj T) := by
      simpa only [AlgSpace.ofScheme_obj_obj] using (AlgSpace.ofScheme.obj T).property
    obtain ⟨R, eEq, hbase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj S) (Y := AlgSpace.ofScheme.obj S) (m := idM)
      (T := T) (t := t) (P := yoneda.obj T) (hP := hPT) (p₁ := p₁) (p₂ := p₂) hp
    let e : R.space ≅ yoneda.obj T := eqToIso eEq
    refine ⟨R, ⟨T, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩
    have hproj : yoneda.preimage (e.inv ≫ R.toBase) = 𝟙 T := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, hbase]
      simp [e, p₂]
    show P (yoneda.preimage (e.inv ≫ R.toBase))
    rw [hproj]
    exact hP T
  -- Helper: the 2-fiber product of a scheme map q : h_A ⟶ h_S and id : h_S ⟶ h_S is represented by A over S
  have scheme_spaceRep_id : ∀ {A S : Scheme.{u}}
      (q : StackInGroupoids.Hom (schemeStack A) (schemeStack S)),
      ∃ (R : SpaceRep q (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))
        (e : R.space ≅ yoneda.obj A),
        e.inv ≫ R.toBase = yoneda.map (yoneda.preimage (homOfStrongTrans q)) := by
    intro A S q
    let f : A ⟶ S := yoneda.preimage (homOfStrongTrans q)
    let idS : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj S))
        (ofAlgSpace (AlgSpace.ofScheme.obj S)) :=
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let m : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj A))
        (ofAlgSpace (AlgSpace.ofScheme.obj S)) := q
    let p₁ : yoneda.obj A ⟶ (AlgSpace.ofScheme.obj A).obj := 𝟙 (yoneda.obj A)
    let p₂ : yoneda.obj A ⟶ yoneda.obj S := yoneda.map f
    have hf : homOfStrongTrans m = yoneda.map f := by
      change homOfStrongTrans q = yoneda.map (yoneda.preimage (homOfStrongTrans q))
      exact (yoneda.map_preimage _).symm
    have hp : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans idS) := by
      refine IsPullback.of_forall_isPullback_app fun b => ?_
      rw [Limits.Types.isPullback_iff]
      have hf_app : ∀ x : b.unop ⟶ A,
          (homOfStrongTrans m).app b x = x ≫ f := by
        intro x
        exact congrArg (fun φ : yoneda.obj A ⟶ yoneda.obj S => φ.app b x) hf
      refine ⟨?_, ?_, ?_⟩
      · ext x
        change (homOfStrongTrans m).app b x = x ≫ f
        exact hf_app x
      · rintro x y ⟨h1, -⟩
        exact h1
      · intro x y hxy
        exact ⟨x, rfl, by
          change x ≫ f = y
          rw [← hf_app x]
          exact hxy⟩
    have hPA : IsAlgebraicSpace (yoneda.obj A) := by
      simpa only [AlgSpace.ofScheme_obj_obj] using (AlgSpace.ofScheme.obj A).property
    obtain ⟨R, eEq, hbase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj A) (Y := AlgSpace.ofScheme.obj S) (m := m)
      (T := S) (t := idS) (P := yoneda.obj A) (hP := hPA) (p₁ := p₁) (p₂ := p₂) hp
    let e : R.space ≅ yoneda.obj A := eqToIso eEq
    exact ⟨R, e, by
      dsimp only [e]
      change eqToHom eEq.symm ≫ R.toBase = yoneda.map f
      rw [show R.toBase = eqToHom eEq ≫ yoneda.map f from hbase]
      simp⟩
  -- Helper: extract an étale surjective scheme map and check Etale/Surjective of its composite
  have scheme_etale_presentation_prop : ∀ {A S : Scheme.{u}}
      (q : StackInGroupoids.Hom (schemeStack A) (schemeStack S))
      (P : MorphismProperty Scheme.{u})
      (hqP : IsRepresentableWith (HoldsViaSome P) q),
      let f : A ⟶ S := yoneda.preimage (homOfStrongTrans q)
      ∃ (W : Scheme.{u}) (a : W ⟶ A), Etale a ∧ Surjective a ∧ P (a ≫ f) := by
    intro A S q P hqP f
    let idS : StackInGroupoids.Hom (schemeStack S) (schemeStack S) :=
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    obtain ⟨R, e, hbase⟩ := scheme_spaceRep_id q
    obtain ⟨R', hR'⟩ := ((isRepresentableWith_iff q).mp hqP).2.2 S idS
    obtain ⟨φ, hφ⟩ := space_representation_iso_over_base R' R
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R'.toBase).mp hR'
    let πA : EtalePresentation (yoneda.obj A) :=
      ⟨π.U, π.a ≫ φ.hom ≫ e.hom, (π.isEtaleAtlas.comp_iso φ).comp_iso e⟩
    let a : π.U ⟶ A := yoneda.preimage πA.a
    have hcomp : a ≫ f = yoneda.preimage (π.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, yoneda.map_preimage]
      have h1 : e.hom ≫ yoneda.map f = R.toBase := by
        rw [← hbase, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      have h2 : yoneda.map f = homOfStrongTrans q := yoneda.map_preimage _
      have h1' : e.hom ≫ homOfStrongTrans q = R.toBase := by rwa [h2] at h1
      change (π.a ≫ φ.hom ≫ e.hom) ≫ homOfStrongTrans q = π.a ≫ R'.toBase
      simp only [Category.assoc, h1', hφ]
    have hπA_eq : yoneda.map a = πA.a := yoneda.map_preimage _
    have hPbA : ∀ (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso]
        (hQ : MorphismProperty.presheaf Q πA.a), Q a := by
      intro Q _ hQ
      have hr := hQ.rep
      let c := hr.isPullback (𝟙 (yoneda.obj A))
      have c' : IsPullback (𝟙 (yoneda.obj π.U)) (yoneda.map a) πA.a (𝟙 (yoneda.obj A)) := by
        rw [hπA_eq]
        exact IsPullback.of_horiz_isIso ⟨by simp⟩
      let isoObj : yoneda.obj (hr.pullback (𝟙 (yoneda.obj A))) ≅ yoneda.obj π.U :=
        c.isoIsPullback _ _ c'
      let isoSch : hr.pullback (𝟙 (yoneda.obj A)) ≅ π.U := yoneda.preimageIso isoObj
      have hfac : isoSch.inv ≫ hr.snd (𝟙 (yoneda.obj A)) = a := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage]
        simp [isoObj, isoSch, hπA_eq]
      have hsnd : Q (hr.snd (𝟙 (yoneda.obj A))) := hQ.property_snd (𝟙 (yoneda.obj A))
      rw [← hfac]
      exact (MorphismProperty.cancel_left_of_respectsIso Q isoSch.inv _).mpr hsnd
    have ha_etale : Etale a := hPbA @Etale πA.isEtaleAtlas.etale
    have ha_surj : Surjective a := hPbA @Surjective πA.isEtaleAtlas.surjective
    exact ⟨π.U, a, ha_etale, ha_surj, hcomp.symm ▸ hπ⟩
  -- Step 3: prove hTU (DM, separated, finite type)
  have hTU_dm : IsDeligneMumford XU.X :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  have hTU_sep : dmFiniteTypeProperStacks.IsSeparatedStack XU := by
    refine isSeparatedStack_of_fibrewiseFullyFaithful g.left ?_ hTZ.2.1 hTU_dm.1 ?_
    · intro b
      have hsubU : ∀ {x y : XU.X.toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y), p = q := by
        intro x y p q; rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
      have hsubZ : ∀ {x y : XZ.X.toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y), p = q := by
        intro x y p q; rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
      refine CategoryTheory.Functor.FullyFaithful.mk (fun {x y} f => ?_) ?_ ?_
      · have hgleft : g.left = HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map j).hom :=
          StackOver.ofAlgSpaceMap_left _
        have hfx : pt (AlgSpace.ofScheme.obj Z.left).obj ((g.left.app ⟨b⟩).toFunctor.obj x) =
            pt (AlgSpace.ofScheme.obj Z.left).obj ((g.left.app ⟨b⟩).toFunctor.obj y) :=
          hom_eq _ f
        rw [hgleft] at hfx
        have h1 : (pt (AlgSpace.ofScheme.obj U).obj x : Opposite.unop b ⟶ U) ≫ j =
            (pt (AlgSpace.ofScheme.obj U).obj y : Opposite.unop b ⟶ U) ≫ j := hfx
        have hxy : pt (AlgSpace.ofScheme.obj U).obj x = pt (AlgSpace.ofScheme.obj U).obj y :=
          (cancel_mono j).mp h1
        exact homOfEq (AlgSpace.ofScheme.obj U).obj hxy
      · intro x y f
        exact hsubZ _ _
      · intro x y f
        exact hsubU _ _
    · intro T x
      let AZ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map Z.hom)
      let AU : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom))
      change (StackOver.ofAlgSpace AZ).str ((g.left.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        (StackOver.ofAlgSpace AU).str x
      have h1 := StackOver.ofAlgSpace_str AZ ((g.left.app ⟨Opposite.op T⟩).toFunctor.obj x)
      have h2 := StackOver.ofAlgSpace_str AU x
      have hgleft : g.left = HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map j).hom :=
        StackOver.ofAlgSpaceMap_left _
      have hmid : AZ.hom.hom.app (Opposite.op T)
            (pt AZ.left.obj ((g.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
          AU.hom.hom.app (Opposite.op T) (pt AU.left.obj x) := by
        rw [hgleft]
        exact congrArg (fun f => f.hom.app (Opposite.op T) (pt (AlgSpace.ofScheme.obj U).obj x))
          (AlgSpace.ofScheme.map_comp j Z.hom).symm
      exact h1.trans (hmid.trans h2.symm)
  have hZ_lft : LocallyOfFiniteType Z.hom := by
    obtain ⟨-, A, -, hAlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff XZ).mp hTZ.2.2
    let e : A.U ⟶ Z.left := yoneda.preimage (homOfStrongTrans A.map)
    obtain ⟨WS, aS, haS_et, haS_surj, hSm⟩ := scheme_etale_presentation_prop A.map @Smooth A.isSmooth
    obtain ⟨WJ, aJ, haJ_et, haJ_surj, hSurj⟩ :=
      scheme_etale_presentation_prop A.map @Surjective A.isSurjective
    have : Smooth (aS ≫ e) := hSm
    have : Etale aS := haS_et
    have hSurj_e : Surjective e := by
      have : Surjective (aJ ≫ e) := hSurj
      refine ⟨fun z => ?_⟩
      obtain ⟨w, hw⟩ := hSurj.surj z
      exact ⟨aJ w, hw⟩
    have : Surjective (aS ≫ e) := by
      refine ⟨fun z => ?_⟩
      obtain ⟨a, rfl⟩ := hSurj_e.surj z
      obtain ⟨w, rfl⟩ := haS_surj.surj a
      exact ⟨w, rfl⟩
    have hstrA : XZ.atlasStr A = e ≫ Z.hom := by
      rw [stackOverOfAlgSpace_atlasStr]
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_comp]
      have he : yoneda.map e = homOfStrongTrans A.map := yoneda.map_preimage _
      rw [he]
      ext b x
      exact (StackOver.ofAlgSpace_str (Over.mk (AlgSpace.ofScheme.map Z.hom)) _).symm
    have hlft_comp : LocallyOfFiniteType ((aS ≫ e) ≫ Z.hom) := by
      rw [Category.assoc, ← hstrA]
      have := hAlft
      exact inferInstance
    exact lft_descends_along_flat_lfp_surjective (aS ≫ e) Z.hom hlft_comp
  have hTU_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack XU := by
    refine (dmFiniteTypeProperStacks_isFiniteTypeStack_iff XU).mpr ⟨hTU_dm.1, ?_⟩
    let A : SmoothAtlas XU.X.toSchPseudofunctor :=
      { U := U
        map := Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor
        isSmooth := id_repWith U @Smooth (fun _ => inferInstance)
        isSurjective := id_repWith U @Surjective (fun _ => inferInstance) }
    have hstr : XU.atlasStr A = j ≫ Z.hom := by
      change (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom)))).str _ = _
      exact (StackOver.ofAlgSpace_str (Over.mk (AlgSpace.ofScheme.map (j ≫ Z.hom))) _).trans
        (by
          change (𝟙 U ≫ j) ≫ Z.hom = j ≫ Z.hom
          simp)
    refine ⟨A, ?_, ?_⟩
    · rw [hstr]
      exact Stacks.AlgebraicGeometry.quasiCompact_of_compactSpace_of_isAffine
        (j ≫ Z.hom) inferInstance inferInstance
    · rw [hstr]
      have := hZ_lft
      exact inferInstance
  have hTU : IsDeligneMumford XU.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack XU ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack XU :=
    ⟨hTU_dm, hTU_sep, hTU_ft⟩
  -- Step 4: prove topologicalKrullDim U = m and construct WU
  have hdimU : topologicalKrullDim U = WithBot.some (Int.toNat m : ℕ∞) := by
    have hdimZ : topologicalKrullDim Z.left = WZ.dimension := by
      have hI : (WZ.W.objects : XZ.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
        WZ.W.isClosedUnderMapObj
      let idZ : StackInGroupoids.Hom (schemeStack Z.left) XZ.X :=
        Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor
      have hmemZ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack Z.left).toSchPseudofunctor.obj T),
          WZ.W.objects.prop T ((idZ.app T).toFunctor.obj w) := by
        intro T w; rw [hWZtop]; trivial
      exact WZ.dimension_eq_atlas Z.left (WZ.W.lift idZ hmemZ)
        ((closedSubstackTop_repIff hI hWZtop (WZ.W.lift_comp_inclusion idZ hmemZ).symm _).mp
          (id_repWith Z.left @Etale (fun _ => inferInstance)))
        ((closedSubstackTop_repIff hI hWZtop (WZ.W.lift_comp_inclusion idZ hmemZ).symm _).mp
          (id_repWith Z.left @Surjective (fun _ => inferInstance)))
    have hdimZU : topologicalKrullDim Z.left = topologicalKrullDim U := by
      have := hZ_lft
      exact Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion K j Z.hom
    rw [← hdimZU, hdimZ, hWZdim]
  let WUtop : ClosedSubstack XU.X := ClosedSubstack.top XU.X
  have hWUtop_prop : WUtop.objects.prop = ⊤ := ClosedSubstack.top_objects_prop XU.X
  have hWU_irred :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points WUtop.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology WUtop.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points WUtop.toStack) := by
    have hXU_irred :
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points XU.X) :=
          dmFiniteTypeProperStacks.pointsTopology XU.X
        IrreducibleSpace (dmFiniteTypeProperStacks.points XU.X) := by
      have hXU_eq : XU.X = schemeStack U :=
        (StackOver.ofAlgSpace_toOver_left _).trans (ofAlgSpace_ofScheme_eq_schemeStack _)
      have hhomeo := isHomeomorph_stackPointsOfScheme_id U
      have hirrU : IrreducibleSpace U := inferInstance
      have hirr : IrreducibleSpace (StackPoints (schemeStack U)) := by
        have h1 : IsIrreducible (Set.univ : Set (StackPoints (schemeStack U))) := by
          simpa [Set.image_univ, hhomeo.surjective.range_eq] using
            hirrU.isIrreducible_univ.image _ hhomeo.continuous.continuousOn
        exact { toPreirreducibleSpace := ⟨h1.isPreirreducible⟩, toNonempty := ⟨h1.nonempty.some⟩ }
      exact hXU_eq.symm ▸ hirr
    exact closedSubstackTop_pointsIrreducible hWUtop_prop hXU_irred
  have hWU_atlas : ∃ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) WUtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
    have hI : (WUtop.objects : XU.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      WUtop.isClosedUnderMapObj
    let idU : StackInGroupoids.Hom (schemeStack U) XU.X :=
      Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor
    have hmemU : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack U).toSchPseudofunctor.obj T),
        WUtop.objects.prop T ((idU.app T).toFunctor.obj w) := by
      intro T w; rw [hWUtop_prop]; trivial
    exact ⟨U, WUtop.lift idU hmemU,
      (closedSubstackTop_repIff hI hWUtop_prop (WUtop.lift_comp_inclusion idU hmemU).symm _).mp
        (id_repWith U @Etale (fun _ => inferInstance)),
      (closedSubstackTop_repIff hI hWUtop_prop (WUtop.lift_comp_inclusion idU hmemU).symm _).mp
        (id_repWith U @Surjective (fun _ => inferInstance))⟩
  have hWU_red : ∀ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) WUtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
          IsReduced A := by
    intro A p hpE _
    have hI : (WUtop.objects : XU.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      WUtop.isClosedUnderMapObj
    let q : StackInGroupoids.Hom (schemeStack A) (schemeStack U) :=
      Pseudofunctor.StrongTrans.vcomp p
        (Pseudofunctor.ObjectProperty.ι (WUtop.objects : XU.X.toSchPseudofunctor.ObjectProperty))
    have hqE : IsRepresentableWith (HoldsViaSome @Etale) q :=
      (closedSubstackTop_repIff hI hWUtop_prop rfl _).mpr hpE
    let f : A ⟶ U := yoneda.preimage (homOfStrongTrans q)
    obtain ⟨W, a, haE, haS, hEt⟩ := scheme_etale_presentation_prop q @Etale hqE
    have : Etale (a ≫ f) := hEt
    have : Etale a := haE
    have : Surjective a := haS
    have : IsReduced U := inferInstance
    have : IsReduced W := Stacks.AlgebraicGeometry.isReduced_of_etale (a ≫ f)
    exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective a
  have hWU_dim_atlas : ∀ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) WUtop.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
          topologicalKrullDim A = WithBot.some (Int.toNat m : ℕ∞) := by
    intro A p hpE hpS
    have hI : (WUtop.objects : XU.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      WUtop.isClosedUnderMapObj
    let q : StackInGroupoids.Hom (schemeStack A) (schemeStack U) :=
      Pseudofunctor.StrongTrans.vcomp p
        (Pseudofunctor.ObjectProperty.ι (WUtop.objects : XU.X.toSchPseudofunctor.ObjectProperty))
    have hqE : IsRepresentableWith (HoldsViaSome @Etale) q :=
      (closedSubstackTop_repIff hI hWUtop_prop rfl _).mpr hpE
    have hqS : IsRepresentableWith (HoldsViaSome @Surjective) q :=
      (closedSubstackTop_repIff hI hWUtop_prop rfl _).mpr hpS
    let f : A ⟶ U := yoneda.preimage (homOfStrongTrans q)
    obtain ⟨WE, aE, haE_et, haE_surj, hEt⟩ := scheme_etale_presentation_prop q @Etale hqE
    obtain ⟨WS, aS, -, -, hSurj⟩ := scheme_etale_presentation_prop q @Surjective hqS
    have : Etale (aE ≫ f) := hEt
    have : Etale aE := haE_et
    have hdim_pt : ∀ x : A,
        Stacks.topologicalKrullDimAt A x =
          Stacks.topologicalKrullDimAt U (f x) := by
      intro x
      obtain ⟨w, rfl⟩ := haE_surj.surj x
      rw [← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale aE w,
        Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale (aE ≫ f) w]
      rfl
    have hf_surj : Function.Surjective f := by
      intro u
      obtain ⟨w, hw⟩ := hSurj.surj u
      exact ⟨aS w, hw⟩
    rw [← hdimU,
      Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt A,
      Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt U]
    apply le_antisymm
    · exact iSup_le fun x => (hdim_pt x).symm ▸ le_iSup _ (f x)
    · refine iSup_le fun u => ?_
      obtain ⟨x, rfl⟩ := hf_surj u
      exact (hdim_pt x) ▸ le_iSup _ x
  let WU : IntegralClosedSubstack XU :=
    { isSeparated := hTU_sep
      isFiniteType := hTU_ft
      isDeligneMumford := hTU_dm
      W := WUtop
      irreducible := hWU_irred
      etaleAtlas_exists := hWU_atlas
      etaleAtlases_reduced := hWU_red
      dimension := WithBot.some (Int.toNat m : ℕ∞)
      dimension_eq_atlas := hWU_dim_atlas }
  have hWUtop : WU.W.objects.prop = ⊤ := hWUtop_prop
  have hWUdim : WU.dimension = WithBot.some (Int.toNat m : ℕ∞) := rfl
  -- Step 5: uniqueness of top-dim integral closed substacks on XZ, and R_m(XU) = ⊥
  have hUniqueZ : ∀ V : {V : IntegralClosedSubstack XZ //
      V.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m},
      V = ⟨WZ, hWZdim, hm⟩ := by
    intro V
    apply Subtype.ext
    have hle : V.1.W ≤ WZ.W := by
      rw [ClosedSubstack.le_iff]
      intro T x _
      rw [hWZtop]
      trivial
    have hfin : WZ.dimension < ⊤ := by
      rw [hWZdim]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hdimle : WZ.dimension ≤ V.1.dimension := by rw [hWZdim, V.2.1]
    exact closedSubstack_eq_of_le_of_dimension_le V.1 WZ hle hfin hdimle
  have hRelU : rationalEquivalenceSubspace K XU hTU (m + ((0 : ℕ) : ℤ)) = ⊥ := by
    rw [rationalEquivalenceSubspace_eq]
    rw [Submodule.span_eq_bot]
    rintro z ⟨V, hV, -, -⟩
    have hm1 : 0 ≤ m + ((0 : ℕ) : ℤ) + 1 := by omega
    rw [ite_eq_left hm1] at hV
    have hle : V.W ≤ WU.W := by
      rw [ClosedSubstack.le_iff]
      intro T x _
      rw [hWUtop]
      trivial
    have hfin : WU.dimension < ⊤ := by
      rw [hWUdim]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have hdimle : WU.dimension ≤ V.dimension := by
      rw [hWUdim, hV]
      have hnat : Int.toNat m ≤ Int.toNat (m + ((0 : ℕ) : ℤ) + 1) := by omega
      exact_mod_cast hnat
    have hVWU : V = WU := closedSubstack_eq_of_le_of_dimension_le V WU hle hfin hdimle
    have hcontra := hVWU ▸ hV
    rw [hWUdim] at hcontra
    have hne : Int.toNat m ≠ Int.toNat (m + ((0 : ℕ) : ℤ) + 1) := by omega
    exact False.elim (hne (by exact_mod_cast hcontra))
  -- Step 6: flatPullbackCycleMap sends [WZ] to [WU]
  have hm0 : 0 ≤ m + ((0 : ℕ) : ℤ) := by omega
  have hWUdim0 : WU.dimension = WithBot.some (Int.toNat (m + ((0 : ℕ) : ℤ)) : ℕ∞) := by
    simpa using hWUdim
  have hCompIff : ∀ V : IntegralClosedSubstack XU, IsInverseImageComponent g WZ V ↔ V = WU := by
    intro V
    have hContAll : ∀ V' : IntegralClosedSubstack XU, IsContainedInInverseImage g.left WZ.W V'.W := by
      intro V'
      refine (isContainedInInverseImage_iff g.left WZ.W V'.W).mpr ?_
      intro T x _
      change WZ.W.objects.prop T _
      rw [hWZtop]
      trivial
    have hleAll : ∀ V' : IntegralClosedSubstack XU, V'.W ≤ WU.W := by
      intro V'
      rw [ClosedSubstack.le_iff]
      intro T x _
      rw [hWUtop]
      trivial
    constructor
    · rintro ⟨-, hmax⟩
      exact integralClosedSubstack_eq_of_W_eq (le_antisymm (hleAll V) (hmax WU (hContAll WU) (hleAll V)))
    · rintro rfl
      exact ⟨hContAll WU, fun V' _ h => hleAll V'⟩
  have hPullCycle :
      flatPullbackCycleMap hTU hTZ g hgFlat 0 hgDim
        (flat_pullback_dimension_over_field K hTU hTZ g hgFlat 0 hgDim) m
        (Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ)) =
      Finsupp.single ⟨WU, hWUdim0, hm0⟩ (1 : ℚ) := by
    rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single, one_smul]
    have := inverse_image_components_finite hTU hTZ g hgFlat WZ
    let : Fintype {V : IntegralClosedSubstack XU // IsInverseImageComponent g WZ V} :=
      Fintype.ofFinite _
    rw [flatPullbackBasisCycle_apply]
    let u0 : {V : IntegralClosedSubstack XU // IsInverseImageComponent g WZ V} :=
      ⟨WU, (hCompIff WU).mpr rfl⟩
    rw [Finset.sum_eq_single u0]
    · have hlen1 : HasFlatPullbackLength g WZ WU 1 := by
        have hgOpen' : IsRepresentableWith (fun Y T (r : Y ⟶ yoneda.obj T) =>
            ∃ (W : Scheme.{u}) (e : yoneda.obj W ≅ Y) (p : W ⟶ T),
              e.hom ≫ r = yoneda.map p ∧ IsOpenImmersion p) g.left := by
          have h := (representableOpenImmersion_iff g.left).mp hgOpen
          refine ⟨h.1, h.2.1, fun T t => ?_⟩
          obtain ⟨R, W, e, hp⟩ := h.2.2 T t
          exact ⟨R, W, e.symm, yoneda.preimage (e.inv ≫ R.toBase),
            (yoneda.map_preimage _).symm, hp⟩
        have hgSmooth : IsRepresentableWith (HoldsViaSome @Smooth) g.left :=
          isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hgOpen'
            (fun _ => inferInstance)
        exact hasFlatPullbackLength_one_of_smooth g hgSmooth WZ WU u0.2
      have hspec : HasFlatPullbackLength g WZ WU
          (Classical.choose (inverse_image_length_exists hTU hTZ g WZ WU u0.2)) :=
        Classical.choose_spec (inverse_image_length_exists hTU hTZ g WZ WU u0.2)
      have heq1 : Classical.choose (inverse_image_length_exists hTU hTZ g WZ WU u0.2) = 1 :=
        inverse_image_length_unique g WZ WU hspec hlen1
      rw [heq1]
    · intro V _ hne
      exact absurd (Subtype.ext ((hCompIff V.1).mp V.2)) hne
    · intro hnot
      exact absurd (Finset.mem_univ u0) hnot
  -- Step 7: conclude both conjuncts
  refine ⟨U, j, hj, hUne, hUaff, hUint, hTU, g, hgOpen, hgFlat, hgDim, hgind, WU, hWUtop, hWUdim,
    ?_, ?_⟩
  · -- Injectivity of rationalChowFlatPullback
    rw [rationalChowFlatPullback_def]
    dsimp only
    intro x y hxy
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at hxy
    have hxy' : FlatPullback K hTU hTZ g hgFlat 0 hgDim m
        ((rationalChowQuotientComparison XZ hTZ m).exists.choose.symm x) =
        FlatPullback K hTU hTZ g hgFlat 0 hgDim m
        ((rationalChowQuotientComparison XZ hTZ m).exists.choose.symm y) :=
      (rationalChowQuotientComparison XU hTU (m + ((0 : ℕ) : ℤ))).exists.choose.injective hxy
    have hFBinj : Function.Injective (FlatPullback K hTU hTZ g hgFlat 0 hgDim m) := by
      rw [FlatPullback_mkQ]
      have hFBzero : ∀ q,
          (rationalEquivalenceSubspace K XZ hTZ m).mapQ
              (rationalEquivalenceSubspace K XU hTU (m + ((0 : ℕ) : ℤ)))
              (flatPullbackCycleMap hTU hTZ g hgFlat 0 hgDim
                (flat_pullback_dimension_over_field K hTU hTZ g hgFlat 0 hgDim) m)
              (flat_pullback_preserves_rat_equiv K hTU hTZ g hgFlat 0 hgDim m) q = 0 →
            q = 0 := by
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | H p =>
          have hp : p = p ⟨WZ, hWZdim, hm⟩ • Finsupp.single ⟨WZ, hWZdim, hm⟩ (1 : ℚ) := by
            ext V
            rw [hUniqueZ V, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          rw [hp, Submodule.Quotient.mk_smul, map_smul, Submodule.mapQ_apply, hPullCycle,
            ← Submodule.Quotient.mk_smul] at hq
          have hzero : p ⟨WZ, hWZdim, hm⟩ • Finsupp.single ⟨WU, hWUdim0, hm0⟩ (1 : ℚ) =
              (0 : rationalCycleGroupDMStack XU hTU.1 hTU.2.1 hTU.2.2 (m + ((0 : ℕ) : ℤ))) := by
            have hmem := (Submodule.Quotient.mk_eq_zero _).mp hq
            rw [hRelU] at hmem
            exact hmem
          have hc : p ⟨WZ, hWZdim, hm⟩ = 0 := by
            have := congrArg
              (fun f : rationalCycleGroupDMStack XU hTU.1 hTU.2.1 hTU.2.2 (m + ((0 : ℕ) : ℤ)) =>
                f ⟨WU, hWUdim0, hm0⟩) hzero
            simpa using this
          rw [hp, hc, zero_smul, Submodule.Quotient.mk_zero]
      intro a b hab
      rw [← sub_eq_zero]
      apply hFBzero
      rw [map_sub, hab, sub_self]
    exact (rationalChowQuotientComparison XZ hTZ m).exists.choose.symm.injective (hFBinj hxy')
  · -- Image of [WZ] is [WU] (up to cast m = m + 0)
    rw [rationalChowFlatPullback_def]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply, FlatPullback_mkQ, Submodule.mapQ_apply, hPullCycle]
    have hcast : ∀ {a b : ℤ} (h : a = b) (ha : 0 ≤ a) (hb : 0 ≤ b)
        (hWUa : WU.dimension = WithBot.some (Int.toNat a : ℕ∞))
        (hWUb : WU.dimension = WithBot.some (Int.toNat b : ℕ∞)),
        (rationalChowQuotientComparison XU hTU b).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUb, hb⟩ (1 : ℚ))) =
          cast (congrArg (rationalChowGroup XU.X) h)
            ((rationalChowQuotientComparison XU hTU a).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUa, ha⟩ (1 : ℚ)))) := by
      intro a b h ha hb hWUa hWUb
      cases h
      rfl
    exact hcast (by simp : m = m + ((0 : ℕ) : ℤ)) hm hm0 hWUdim hWUdim0

end HodgeAtoms.Stack
