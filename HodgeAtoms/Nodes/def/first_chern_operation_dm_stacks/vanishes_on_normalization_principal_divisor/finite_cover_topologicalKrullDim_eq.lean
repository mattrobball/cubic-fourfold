module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.etale_atlas_invariants
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite surjective scheme cover `p : X_Z ⟶ S` of the normalization source `S` by a normal
integral scheme `Z` over `Spec K` preserves the dimension `m + 1`: the topological Krull
dimension of `Z` is `m + 1` (read in `WithBot ℕ∞` as `m + 1` when `0 ≤ m + 1` and bottom
otherwise). -/
@[blueprint "finite_cover_topologicalKrullDim_eq"]
theorem finiteCover_topologicalKrullDim_eq
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (m : ℤ) (hm : 0 ≤ m)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p) :
    topologicalKrullDim Z.left =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ := by
  have hsrc : ν.sourceWhole.dimension =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [IntegralSubstack.source_dimension_eq Y W ν]
    exact hW
  have hZsource : topologicalKrullDim Z.left = ν.sourceWhole.dimension := by
    -- An etale surjective atlas `U` of the source stack.
    obtain ⟨U, t, htE, htS⟩ := ν.sourceWhole.etaleAtlas_exists
    have hdimU : topologicalKrullDim U = ν.sourceWhole.dimension :=
      ν.sourceWhole.dimension_eq_atlas U t htE htS
    let ap : (schemeStack U).toSchPseudofunctor.StrongTrans
        ν.source.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp t (ν.sourceWhole.W.inclusionOver ν.source).left
    have hapE : IsRepresentableWith (HoldsViaSome @Etale) ap := by
      exact (IntegralSubstack.closedSubstackTop_repIff ν.sourceWhole.W.isClosedUnderMapObj
        ν.source_is_whole rfl (HoldsViaSome @Etale)).2 htE
    have hapS : IsRepresentableWith (HoldsViaSome @Surjective) ap := by
      exact (IntegralSubstack.closedSubstackTop_repIff ν.sourceWhole.W.isClosedUnderMapObj
        ν.source_is_whole rfl (HoldsViaSome @Surjective)).2 htS
    -- Base change of the finite cover along `ap`: a scheme `S`, finite over `U`.
    obtain ⟨R, hR⟩ := hpCover.2.2.2.2.2.2.1.2.2 U ap
    obtain ⟨hRrep, S, e, hfSfin⟩ := hR
    let fS : S ⟶ U := yoneda.preimage (e.hom ≫ R.toBase)
    have : IsFinite fS := hfSfin
    have hfSsurj : Function.Surjective fS.base := by
      obtain ⟨R2, hR2⟩ := hpCover.2.2.2.2.2.2.2.2.2 U ap
      obtain ⟨eSR, heSR⟩ := space_representation_iso_over_base R R2
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R2.toBase).mp hR2
      let θ : yoneda.obj S ≅ R2.space := e ≪≫ eSR
      let π' : EtalePresentation (yoneda.obj S) :=
        ⟨π.U, π.a ≫ θ.inv, π.isEtaleAtlas.comp_iso θ.symm⟩
      have hmap : π'.a ≫ (e.hom ≫ R.toBase) = π.a ≫ R2.toBase := by
        have hinv : π.a ≫ θ.inv ≫ e.hom ≫ R.toBase = π.a ≫ R2.toBase := by
          calc π.a ≫ θ.inv ≫ e.hom ≫ R.toBase
              = π.a ≫ (eSR.inv ≫ R.toBase) := by simp [θ, Category.assoc]
            _ = π.a ≫ R2.toBase := by rw [← heSR]; simp
        exact hinv
      have hsurjcomp : Surjective (yoneda.preimage (π'.a ≫ (e.hom ≫ R.toBase))) := by
        rw [hmap]
        exact hπ
      have hpre : yoneda.preimage (π'.a ≫ (e.hom ≫ R.toBase)) =
          yoneda.preimage π'.a ≫ fS := by
        have hv : yoneda.map (yoneda.preimage π'.a) = π'.a := yoneda.map_preimage _
        have hf : yoneda.map fS = e.hom ≫ R.toBase := yoneda.map_preimage _
        have key : π'.a ≫ (e.hom ≫ R.toBase) =
            yoneda.map (yoneda.preimage π'.a ≫ fS) := by
          rw [Functor.map_comp, hv, hf]
        rw [key, yoneda.preimage_map]
      rw [hpre] at hsurjcomp
      have : Surjective (yoneda.preimage π'.a ≫ fS) := hsurjcomp
      exact (Surjective.of_comp (yoneda.preimage π'.a) fS).surj
    have hdimSU : topologicalKrullDim S = topologicalKrullDim U := by
      have hsurj : Surjective fS := ⟨hfSsurj⟩
      have hf_closed : IsClosedMap fS :=
        UniversallyClosed.universally_isClosedMap _ _ _ IsPullback.of_id_snd
      exact fS.topologicalKrullDim_eq_of_isClosedMap_of_surjective hf_closed
    -- The other projection `S -> Z`, an etale surjective atlas of the `Z`-stack.
    have hdimSZ : topologicalKrullDim S = topologicalKrullDim Z.left := by
      have hfstE : IsRepresentableWith (HoldsViaSome @Etale)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap) :=
        twoFiberProductFst_isRepresentableWith_gen p.left ap
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.isGroupoid
          (schemeStack U).isGroupoid hapE
      have hfstS : IsRepresentableWith (HoldsViaSome @Surjective)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap) :=
        twoFiberProductFst_isRepresentableWith_gen p.left ap
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.isGroupoid
          (schemeStack U).isGroupoid hapS
      have hcompE : IsRepresentableWith (HoldsViaSome @Etale)
          (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap)) :=
        IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstE
      have hcompS : IsRepresentableWith (HoldsViaSome @Surjective)
          (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap)) :=
        IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstS
      let eEquiv : Bicategory.Equivalence (schemeStack S).toSchPseudofunctor
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
        { hom := ofPresheafHom e.hom
          inv := ofPresheafHom e.inv
          unit := (Pseudofunctor.ofPresheafMapId _).symm ≪≫
            (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap e.hom_inv_id.symm)) ≪≫
            Pseudofunctor.ofPresheafMapComp e.hom e.inv
          counit := (Pseudofunctor.ofPresheafMapComp e.inv e.hom).symm ≪≫
            (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap e.inv_hom_id)) ≪≫
            Pseudofunctor.ofPresheafMapId _ }
      have hcompE2 : IsRepresentableWith (HoldsViaSome @Etale)
          (eEquiv.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap))) :=
        IsRepresentableWith.comp_equivalence eEquiv hcompE
      have hcompS2 : IsRepresentableWith (HoldsViaSome @Surjective)
          (eEquiv.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap))) :=
        IsRepresentableWith.comp_equivalence eEquiv hcompS
      let pS : StackInGroupoids.Hom (schemeStack S) (schemeStack Z.left) :=
        eEquiv.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left ap))
      exact (schemeWholeSubstack_etaleAtlasInvariants S pS hcompE2 hcompS2).2
    rw [← hdimSZ, hdimSU, hdimU]
  rw [hZsource, hsrc]

end HodgeAtoms.Stack
