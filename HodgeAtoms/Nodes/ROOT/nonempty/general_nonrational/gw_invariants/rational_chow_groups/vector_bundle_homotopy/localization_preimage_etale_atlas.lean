module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.fibre_product_inverse_image_rep
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A reduced étale surjective scheme atlas of the scheme-theoretic inverse image of an
integral closed substack `W̄` along a complementary open inclusion: pull back an étale
surjective atlas of `W̄` along the representable open immersion; the pullback scheme is an
open subscheme of a reduced scheme, hence reduced. -/
@[blueprint "localization_preimage_etale_atlas"]
theorem localizationPreimageEtaleAtlas {B : Scheme.{u}} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X) (Wbar : IntegralClosedSubstack X) :
    ∃ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A)
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧ IsReduced A := by
  obtain ⟨Abar, pbar, hpE, hpS⟩ := Wbar.etaleAtlas_exists
  have hAbarRed : IsReduced Abar := Wbar.etaleAtlases_reduced Abar pbar hpE hpS
  have hjrep := chowLocalizationOpenComplementRepresentable X Z₀
  obtain ⟨-, -, hrep⟩ := hjrep
  haveI : Wbar.W.objects.IsClosedUnderMapObj := Wbar.W.isClosedUnderMapObj
  let inclZ : StackInGroupoids.Hom Wbar.W.toStack X.X := Wbar.W.objects.ι
  let pbarX : StackInGroupoids.Hom (schemeStack Abar) X.X := pbar.vcomp inclZ
  obtain ⟨R, V, e, hVopen⟩ := hrep Abar pbarX
  have hVred : IsReduced V := by
    haveI : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hVopen
    haveI : IsReduced Abar := hAbarRed
    have hsm : Smooth (yoneda.preimage (e.inv ≫ R.toBase)) := inferInstance
    haveI := hsm
    exact (yoneda.preimage (e.inv ≫ R.toBase)).isReduced_of_smooth
  obtain ⟨h₁, hπE, hπS⟩ :=
    (twoFibreProduct_inverseImage_isRepresentableWith
      (Z₀.openComplement X).2.left Wbar.W).1 Abar pbar hpE hpS
  let Zinv : ClosedSubstack (Z₀.openComplement X).1.X :=
    Wbar.W.inverseImage (Z₀.openComplement X).2.left
  let π_inv : StackInGroupoids.Hom
      (twoFibreProductStack (Z₀.openComplement X).2.left pbarX) Zinv.toStack :=
    Zinv.lift (TauCeti.Stack.twoFiberProduct.fst (Z₀.openComplement X).2.left pbarX) h₁
  haveI hcompEquiv : ∀ a, ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app a).toFunctor.IsEquivalence := by
    intro a
    have hleft : ∀ x, e.hom.app a.as (e.inv.app a.as x) = x := fun x => by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id a.as) x
      simpa using h
    have hright : ∀ y, e.inv.app a.as (e.hom.app a.as y) = y := fun y => by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id a.as) y
      simpa using h
    have hbij : Function.Bijective (e.inv.app a.as) :=
      ⟨fun x y hxy => by
        have h := congrArg (e.hom.app a.as) hxy
        rwa [hleft x, hleft y] at h, fun y => ⟨e.hom.app a.as y, hright y⟩⟩
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.Full :=
      (Pseudofunctor.full_ofPresheafMap_app_iff e.inv a).mpr hbij.injective
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.Faithful := inferInstance
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.EssSurj :=
      ⟨fun N => by
        obtain ⟨⟨n⟩⟩ := N
        refine ⟨⟨⟨e.hom.app a.as n⟩⟩, ⟨eqToIso ?_⟩⟩
        apply ULift.ext
        apply Discrete.ext
        show e.inv.app a.as (e.hom.app a.as n) = n
        exact hright n⟩
    exact {}
  let eSpace : Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
      (Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
      (Pseudofunctor.ofPresheafMap e.inv) hcompEquiv
  let p_Y : StackInGroupoids.Hom (schemeStack V) Zinv.toStack :=
    eSpace.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp π_inv)
  have hpYE : IsRepresentableWith (HoldsViaSome @Etale) p_Y :=
    IsRepresentableWith.comp_equivalence eSpace
      (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπE)
  have hpYS : IsRepresentableWith (HoldsViaSome @Surjective) p_Y :=
    IsRepresentableWith.comp_equivalence eSpace
      (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπS)
  exact ⟨V, p_Y, hpYE, hpYS, hVred⟩

end HodgeAtoms.Stack
