module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.stackDeformationSpecialization_existsUnique

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.push_to_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.specialize_image
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single

public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.fibre_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.fibre_projection

public import HodgeAtoms.Nodes.«def».chow.stack_points.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.local_zero

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The vertex formula follows by identifying the image of the special fibre of the
integral closure on test schemes. -/
theorem specialization_vertex_of_image {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} (hZ : IsSeparatedDMFiniteType Z)
    (hwProp : IsProperMorphismDMStacks hW hZ w)
    {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E) (a : ℤ)
    (hs₀ : IsProperMorphismDMStacks hW G.bundleFinite
      (vectorBundleZeroSectionOver W hW.1 E G.bundle))
    (T : {T : IntegralClosedSubstack W //
      T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a})
    (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
        W.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (G.embed.left.vcomp G.bundle.proj) G.deformation.zeroProjection.left)
    (himage : ∀ (I : IntegralClosedSubstack Z) (L : IntegralClosedSubstack G.deformation.total),
      (∀ (S : Scheme.{u}) (y : Z.X.toSchPseudofunctor.obj ⟨op S⟩),
        I.W.objects.prop ⟨op S⟩ y ↔
          ∃ x : W.X.toSchPseudofunctor.obj ⟨op S⟩, T.1.W.objects.prop ⟨op S⟩ x ∧
            Nonempty ((w.left.app ⟨op S⟩).toFunctor.obj x ≅ y)) →
      L.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) →
      (¬ L.W ≤ G.deformation.zero) →
      L.W.inverseImage (G.deformation.zero.openComplement G.deformation.total).2.left =
        I.W.inverseImage G.deformation.openProjection.left →
      let C := G.deformation.zero.toStackOver G.deformation.total
      let F := L.W.inverseImage (G.deformation.zero.inclusionOver G.deformation.total).left
      (∀ (S : Scheme.{u}) (x : C.X.toSchPseudofunctor.obj ⟨op S⟩),
        F.objects.prop ⟨op S⟩ x →
        ∃ R : Presieve S, Sieve.generate R ∈ Scheme.fppfTopology S ∧
          ∀ ⦃U : Scheme.{u}⦄ (f : U ⟶ S), R f →
            ∃ y : W.X.toSchPseudofunctor.obj ⟨op U⟩, Nonempty
              ((G.bundle.total.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                ((G.embed.left.app ⟨op S⟩).toFunctor.obj x) ≅
                (G.bundle.zero.app ⟨op U⟩).toFunctor.obj y)) ∧
      (∀ b : StackFieldPoint T.1.W.toStack.toSchPseudofunctor,
        ∃ (S : Scheme.{u}) (hS : IsSpecOfField S)
          (x : C.X.toSchPseudofunctor.obj ⟨op S⟩), F.objects.prop ⟨op S⟩ x ∧
          StackPoints.mk (X := W.X) ⟨b.S, b.isSpecOfField, b.x.obj⟩ =
            StackPoints.mk ⟨S, hS, (G.deformation.zeroProjection.left.app ⟨op S⟩).toFunctor.obj x⟩)) :
    chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
        ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
          G.parameterFlat G.openFlat G.openDim a).exists.choose
          (chowProperPushforward K a hW hZ w hwProp
            ((rationalChowQuotientComparison W hW a).exists.choose
              (Submodule.Quotient.mk (Finsupp.single T 1))))) =
      chowProperPushforward K a hW G.bundleFinite
        (vectorBundleZeroSectionOver W hW.1 E G.bundle) hs₀
        ((rationalChowQuotientComparison W hW a).exists.choose
          (Submodule.Quotient.mk (Finsupp.single T 1))) := by
  obtain ⟨I, L, hi, hd, hn, ho, hsp⟩ :=
    stackDeformationSpecialization_push_integral_image G.deformation hW hZ
      G.deformation.centreClosed hwProp G.deformationFinite G.coneFinite G.parameterFlat
      G.openFlat G.openDim a T
  have hz : IsClosedImmersion (vectorBundleZeroSectionOver W hW.1 E G.bundle).left := by
    rw [vectorBundleZeroSectionOver_left]
    refine ⟨W.X.isGroupoid, G.bundle.total.isGroupoid, fun T t => ?_⟩
    obtain ⟨Z, j, hjCI, R, hSpace, hBase⟩ :=
      bundle_zero_spaceRep G.bundle.toBundleTotalGeography T t
    refine ⟨R, ?_⟩
    have hYon : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map j) :=
      MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hjCI
    have hBase' : R.toBase = eqToHom hSpace ≫ yoneda.map j := by
      erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hTransport : ∀ {F G : Schemeᵒᵖ ⥤ Type _} (h : F = G) (f : G ⟶ yoneda.obj T),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f →
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom h ≫ f) := by
      rintro F _ rfl f hf
      simpa using hf
    erw [hBase']
    exact hTransport hSpace (yoneda.map j) hYon
  obtain ⟨V, hv, hm, hpush⟩ := closedPushforward_integral_image hW G.bundleFinite
    (vectorBundleZeroSectionOver W hW.1 E G.bundle) hz hs₀ T.1 a T.2
  rw [hsp, ← closedSubstackFundamentalChowClass_eq_quotient_single hW T.1 a T.2, hpush]
  refine closedPushforward_eq_of_integral_image G.coneFinite G.bundleFinite G.embed
    G.embedClosed G.embedProper _ V a ⟨hv, T.2.2⟩ ?_
  intro S y
  specialize hm S y
  rw [vectorBundleZeroSectionOver_left] at hm
  obtain ⟨hzf, hl⟩ := himage I L hi hd hn ho
  have hf := G.deformation.fibre_le_inverseImage_centre T.1.W I.W L hi hn ho
  rw [vectorBundleZeroSectionOver_left] at hz
  refine hm.trans (closedImage_eq_section_of_field_lifts G.deformation.zeroProjection
    G.embed G.embedClosed G.bundle.zero T.1 _ hf ?_ hl S y)
  intro U x hx
  obtain ⟨R, hR, hr⟩ := hzf U x hx
  let A := LocallyDiscrete.mk (op U)
  let e : (G.bundle.proj.app A).toFunctor.obj ((G.embed.left.app A).toFunctor.obj x) ≅
      (G.deformation.zeroProjection.left.app A).toFunctor.obj x :=
    ⟨(χ.hom.as.app A).toNatTrans.app x, (χ.inv.as.app A).toNatTrans.app x,
      congrArg (fun m => (m.as.app A).toNatTrans.app x) χ.hom_inv_id,
      congrArg (fun m => (m.as.app A).toNatTrans.app x) χ.inv_hom_id⟩
  exact ⟨(iso_section_of_local_image G.bundle.zero G.bundle.proj hz G.bundle.proj_zero
    ((G.embed.left.app A).toFunctor.obj x) R hR hr).some ≪≫
      (G.bundle.zero.app A).toFunctor.mapIso e⟩

end HodgeAtoms.Stack
