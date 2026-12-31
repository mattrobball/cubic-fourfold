module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Local finite type part of
`atlasCompositeChartPullbackToBaseProperties`: clause 2 of
`IsProperMorphismDMStacks` for `q`, at a smooth atlas of
`W x_V U_V0` pulled back along the representable étale `aH` and an
étale presentation of `R`, gives local finite type of the composite
scheme map to `U_V0`. -/
@[blueprint "atlas_composite_chart_pullback_to_base_lft"]
theorem atlasCompositeChartPullbackToBaseLft {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (H : Scheme.{u}) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_V0 : Scheme.{u})
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV0) :
    HoldsViaSome @LocallyOfFiniteType R.toBase := by
  -- Clause 2 of properness, for the étale atlas of `W ×_V U_V0`.
  have hclause2 := hq.2.1
  obtain ⟨AU, pA, hpAE, hpAS⟩ := exists_etale_surjective_atlas_of_dm_base_change
    (closedSubstack_inherits_stack_properties S W)
    (closedSubstack_inherits_stack_properties X V) q U_V0 aV0
  let QA : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV0) :=
    { U := AU
      map := pA
      isSmooth := repEtale_to_repSmooth pA hpAE
      isSurjective := hpAS }
  let α : AU ⟶ U_V0 := yoneda.preimage (homOfStrongTrans (X := yoneda.obj AU)
    (Y := yoneda.obj U_V0) (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)))
  have hα : LocallyOfFiniteType α := hclause2 U_V0 aV0 QA
  -- It suffices to show every étale presentation is locally of finite type.
  refine (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    R.isAlgebraicSpace R.toBase).mpr ?_
  intro π
  -- The map from the presenting scheme to `W ×_V U_V0`.
  haveI : ∀ X : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q.left aV0 aH).app X).toFunctor).IsEquivalence :=
    fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
      q.left aV0 aH X
  let eP : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} aH
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (aH.vcomp q.left) aV0) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q.left aV0 aH)
      (fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
        q.left aV0 aH X)
  haveI : ∀ X : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH).app X).toFunctor).IsEquivalence :=
    fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH X
  let eSwap : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} aH
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0)) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
      (fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH X)
  let pr : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (aH.vcomp q.left) aV0).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV0) :=
    eP.inv.vcomp (eSwap.inv.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH))
  let m : (schemeStack π.U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV0) :=
    (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp
      (R.bicategoricalEquivalence.hom.vcomp pr)
  have hmSmooth : IsRepresentableWith (HoldsViaSome @Smooth) m := by
    have hf1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom π.a) :=
      isRepresentableEtale_of_presheaf (W := ⟨R.space, R.isAlgebraicSpace⟩) π.a
        π.isEtaleAtlas.etale
    have hQgroup : IsGroupoidValued
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV0) := fun T =>
      twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} q.left aV0 haH.2.1
        (schemeStack U_V0).isGroupoid T
    have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH) :=
      isRepresentableEtale_twoFiberProduct_fst haH hQgroup
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0)
    have hprEt : IsRepresentableWith (HoldsViaSome @Etale) pr :=
      IsRepresentableWith.comp_equivalence eP.symm
        (IsRepresentableWith.comp_equivalence eSwap.symm hfstEt)
    exact compositionRepresentableSmooth _ _
      (repEtale_to_repSmooth _ hf1)
      (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence
        (repEtale_to_repSmooth _ hprEt))
  obtain ⟨RA, hRA⟩ := ((isRepresentableWith_iff pA).mp QA.isSmooth).2.2 π.U m
  obtain ⟨σU, σa, hσatlas⟩ := RA.isAlgebraicSpace.exists_etaleAtlas
  let σ : EtalePresentation RA.space := ⟨σU, σa, hσatlas⟩
  have hσBaseSmooth : Smooth (yoneda.preimage (σ.a ≫ RA.toBase)) :=
    (holdsViaEvery_iff_forall RA.toBase).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inl rfl) RA.isAlgebraicSpace RA.toBase).mp hRA) σ
  have hσBaseSurj : Surjective (yoneda.preimage (σ.a ≫ RA.toBase)) := by
    obtain ⟨RAs, hRAs⟩ := ((isRepresentableWith_iff pA).mp QA.isSurjective).2.2 π.U m
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso RA RAs
    have hRA : HoldsViaSome @Surjective RA.toBase := by
      rw [← hφ]
      obtain ⟨π', hπ'⟩ := hRAs
      exact ⟨⟨π'.U, π'.a ≫ φ.inv, π'.isEtaleAtlas.comp_iso φ.symm⟩, by
        have hπ'2 : (π'.a ≫ φ.inv) ≫ (φ.hom ≫ RAs.toBase) = π'.a ≫ RAs.toBase := by
          rw [Category.assoc π'.a φ.inv (φ.hom ≫ RAs.toBase),
            ← Category.assoc φ.inv φ.hom RAs.toBase, Iso.inv_hom_id, Category.id_comp]
        rw [hπ'2]; exact hπ'⟩
    exact (holdsViaEvery_iff_forall RA.toBase).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) RA.isAlgebraicSpace
        RA.toBase).mp hRA) σ
  have hσSrcSmooth : Smooth (yoneda.preimage (σ.a ≫ RA.toSource)) := by
    obtain ⟨RS, hRS⟩ := ((isRepresentableWith_iff m).mp hmSmooth).2.2 AU pA
    let Rswap : SpaceRep m pA :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙
          ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pA m).app ⟨b⟩).toFunctor
        isEquivalence := fun b => by
          have h1 := RA.isEquivalence b
          have h2 := TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u}
            (α := pA) (β := m) ⟨b⟩
          exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
        naturality := fun {b b'} u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) _ ≪≫
            (CategoryTheory.Functor.associator _ _ _) ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (RA.equiv b)
              (CategoryTheory.Cat.Hom.toNatIso
                ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} pA m).naturality u.toLoc)) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hswap : Rswap.toBase = RA.toSource := by
      ext b x
      change Rswap.toBase.app b x = RA.toSource.app b x
      rw [SpaceRep.toBase_app, SpaceRep.toSource_app]
      rfl
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso RS Rswap
    have hRS2 : HoldsViaSome @Smooth RA.toSource := by
      obtain ⟨π', hπ'⟩ := hRS
      refine ⟨⟨π'.U, π'.a ≫ φ.hom, π'.isEtaleAtlas.comp_iso φ⟩, ?_⟩
      have h1 : (π'.a ≫ φ.hom) ≫ RA.toSource = π'.a ≫ RS.toBase := by
        rw [← hswap, Category.assoc, hφ]
      rw [h1]; exact hπ'
    exact (holdsViaEvery_iff_forall RA.toSource).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inl rfl) RA.isAlgebraicSpace
        RA.toSource).mp hRS2) σ
  have hcompat : yoneda.preimage (σ.a ≫ RA.toBase) ≫
        yoneda.preimage (π.a ≫ R.toBase) =
      yoneda.preimage (σ.a ≫ RA.toSource) ≫ α := by
    have hprSnd :=
      (α_ eP.inv (eSwap.inv.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)) ≪≫
      Bicategory.whiskerLeftIso eP.inv
        ((α_ eSwap.inv
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)) ≪≫
        Bicategory.whiskerLeftIso eSwap.inv
          (((α_ (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aH
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0))
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)).symm ≪≫
          Bicategory.whiskerRightIso
            (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u}
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)).symm) ≪≫
        (α_ eSwap.inv (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH)
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aH
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0)).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0))).symm ≪≫
        Bicategory.whiskerRightIso eSwap.counit
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aH
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0)).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)) ≪≫
        (λ_ _) ≪≫
        (TauCeti.Stack.twoFiberProduct.liftCompSnd (aH.vcomp q.left) aV0
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} aH
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0))
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aH
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0)).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0))
          (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso.{u + 1, u}
            q.left aV0 aH)).symm) ≪≫
      (α_ eP.inv (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u}
          q.left aV0 aH)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (aH.vcomp q.left) aV0)).symm ≪≫
      Bicategory.whiskerRightIso eP.counit
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (aH.vcomp q.left) aV0) ≪≫
      (λ_ _)
    change yoneda.preimage (σ.a ≫ RA.toBase) ≫ yoneda.preimage (π.a ≫ R.toBase) =
      yoneda.preimage (σ.a ≫ RA.toSource) ≫
        yoneda.preimage (homOfStrongTrans (X := yoneda.obj AU) (Y := yoneda.obj U_V0)
          (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)))
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_comp, yoneda.map_preimage, Category.assoc]
    ext b x
    let c := (RA.equiv b).obj ⟨⟨σ.a.app b x⟩⟩
    have iso1 := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0).app ⟨b⟩).toFunctor.mapIso c.iso
    have subDisc2 : ∀ {x y : (schemeStack U_V0).toSchPseudofunctor.obj ⟨b⟩} (m n : x ⟶ y),
        m = n := by
      intro x y m n
      rcases m with ⟨hm⟩
      rcases n with ⟨hn⟩
      rfl
    have iso2 :
        (((eP.inv.vcomp (eSwap.inv.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV0) aH))).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV0)).app ⟨b⟩).toFunctor.obj
          (((R.bicategoricalEquivalence.hom).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom π.a).app ⟨b⟩).toFunctor.obj c.snd)) ≅
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (aH.vcomp q.left) aV0).app ⟨b⟩).toFunctor.obj
          (((R.bicategoricalEquivalence.hom).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom π.a).app ⟨b⟩).toFunctor.obj c.snd)) :=
      { hom := (hprSnd.hom.as.app ⟨b⟩).toNatTrans.app
          (((R.bicategoricalEquivalence.hom).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom π.a).app ⟨b⟩).toFunctor.obj c.snd))
        inv := (hprSnd.inv.as.app ⟨b⟩).toNatTrans.app
          (((R.bicategoricalEquivalence.hom).app ⟨b⟩).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom π.a).app ⟨b⟩).toFunctor.obj c.snd))
        hom_inv_id := subDisc2 _ _
        inv_hom_id := subDisc2 _ _ }
    exact (hom_eq (yoneda.obj U_V0) (iso1 ≪≫ iso2).hom).symm
  have hLFTσ : LocallyOfFiniteType
      (yoneda.preimage (σ.a ≫ RA.toSource) ≫ α) :=
    MorphismProperty.comp_mem _ _ _ (by
      haveI : Smooth (yoneda.preimage (σ.a ≫ RA.toSource)) := hσSrcSmooth
      infer_instance) hα
  haveI : Smooth (yoneda.preimage (σ.a ≫ RA.toBase)) := hσBaseSmooth
  haveI : Surjective (yoneda.preimage (σ.a ≫ RA.toBase)) := hσBaseSurj
  exact lft_descends_along_flat_lfp_surjective (yoneda.preimage (σ.a ≫ RA.toBase))
    (yoneda.preimage (π.a ≫ R.toBase)) (by rw [hcompat]; exact hLFTσ)

end HodgeAtoms.Stack
