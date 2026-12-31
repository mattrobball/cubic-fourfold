module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_dimension_over_field
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness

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
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "XZ" Z =>
  HodgeAtoms.Stack.StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

namespace HodgeAtoms.Stack

universe u

/-- For a finite surjective scheme cover `p : X_Z ⟶ S`, a whole integral closed substack
`ZW` of `X_Z`, a morphism `gZ : ZW ⟶ S` making the square with `p` an isomorphism, and a
function-field pullback `ψ` along `gZ`, the function field of `ZW` is a finite free module
over the function field of the whole substack of `S` under `ψ`: on dense affine
charts the pullback is a finite morphism, since `p` is a finite cover. -/
@[blueprint "finite_cover_function_field_finite_dimensional"]
theorem finiteCover_functionField_finiteDimensional
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZWtop : ZW.W.objects.prop = ⊤)
    (gZ : StackOver.Hom (ZW.W.toStackOver
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
        (ν.sourceWhole.W.toStackOver ν.source))
    (hcomm : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left)))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
    (hψ : IntegralSubstack.SubstackFunctionFieldPullback ν.source
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      ν.sourceWhole ZW gZ ψ) :
    letI : Algebra (substackFunctionField ν.source ν.sourceWhole)
        (substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) :=
      ψ.toAlgebra
    Module.Finite (substackFunctionField ν.source ν.sourceWhole)
        (substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) ∧
      Module.Free (substackFunctionField ν.source ν.sourceWhole)
        (substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW) := by
  classical
  letI : IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  letI : Field (substackFunctionField ν.source ν.sourceWhole) := by
    rw [substackFunctionField_def ν.source ν.sourceWhole]
    infer_instance
  letI : Algebra (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField (XZ Z) ZW) := ψ.toAlgebra
  refine ⟨?_, Module.Free.of_divisionRing _ _⟩
  have hdim : ZW.dimension = ν.sourceWhole.dimension := by
    have hZWdim : topologicalKrullDim Z.left = ZW.dimension := by
      obtain ⟨U, t, ht, hts⟩ := ZW.etaleAtlas_exists
      have hdimU : topologicalKrullDim U = ZW.dimension := ZW.dimension_eq_atlas U t ht hts
      let a : StackInGroupoids.Hom (schemeStack U) (XZ Z).X :=
        t.vcomp (ClosedSubstack.inclusionOver _ ZW.W).left
      have hrepE : IsRepresentableWith (HoldsViaSome @Etale) a :=
        (IntegralSubstack.closedSubstackTop_repIff ZW.W.isClosedUnderMapObj hZWtop rfl
          (HoldsViaSome @Etale)).2 ht
      have hrepS : IsRepresentableWith (HoldsViaSome @Surjective) a :=
        (IntegralSubstack.closedSubstackTop_repIff ZW.W.isClosedUnderMapObj hZWtop rfl
          (HoldsViaSome @Surjective)).2 hts
      have hdim := (schemeWholeSubstack_etaleAtlasInvariants U a hrepE hrepS).2
      exact hdim.symm.trans hdimU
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
    exact hZWdim.symm.trans hZsource
  obtain ⟨c, U, i, j, hmod, hcommU, hiOpen, hiDense, hUint, hiDom, hjDom, hψeq⟩ :=
    (IntegralSubstack.substackFunctionFieldPullback_def ν.source (XZ Z)
      ν.sourceWhole ZW gZ ψ).mp hψ
  letI : IsIntegral U := hUint
  letI : IsOpenImmersion i := hiOpen
  letI : IsDominant i := hiDom
  letI : IsDominant j := hjDom
  letI : IsIntegral (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties (XZ Z) ZW).2.2
  have hjS : (@IsOpenImmersion).presheaf
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 :=
    (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.2.1
  have hjA : (@IsOpenImmersion).presheaf
      (yoneda.map i ≫ (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.1) := by
    apply MorphismProperty.comp_mem
    · exact MorphismProperty.relative_map_iff.mpr hiOpen
    · exact (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.2.2.2.2.2.2.1
  have hgcomm : yoneda.map j ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
      (yoneda.map i ≫ (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.1) ≫ c.left.hom := by
    rw [Category.assoc]
    exact hcommU.symm
  obtain ⟨sU, sV, hsU, hsV, hjover, hUVdim⟩ :=
    coarseOpenDimensionOverField ZW ν.sourceWhole hdim U
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 j hUint
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2 hjDom c
      (yoneda.map i ≫ (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.1)
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 hjA hjS hgcomm
  letI : U.Over (Spec (CommRingCat.of K)) := ⟨sU⟩
  letI : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.Over
      (Spec (CommRingCat.of K)) := ⟨sV⟩
  letI : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of K)) := hsU
  letI : LocallyOfFiniteType ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 ↘
      Spec (CommRingCat.of K)) := hsV
  letI : j.IsOver (Spec (CommRingCat.of K)) := ⟨hjover⟩
  have hfinU := j.finite_functionFieldMap_of_topologicalKrullDim_eq K hUVdim
  have hfin : Module.Finite (substackFunctionField ν.source ν.sourceWhole)
      (substackFunctionField (XZ Z) ZW) := by
    change ψ.Finite
    let e := RingEquiv.ofBijective i.functionFieldMap.hom
      (ConcreteCategory.bijective_of_isIso i.functionFieldMap)
    have heq : ψ = e.symm.toRingHom.comp j.functionFieldMap.hom := by
      ext x
      apply e.injective
      change e (ψ x) = e (e.symm (j.functionFieldMap x))
      rw [e.apply_symm_apply]
      exact hψeq x
    rw [heq]
    exact (RingEquiv.finite e.symm).comp hfinU
  exact hfin

end HodgeAtoms.Stack
