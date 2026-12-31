module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

/-- The saturated image of a closed immersion of stacks in groupoids is the object property
of a closed substack of the target. -/
@[blueprint "closed_substack_etale_descent_effectivity_saturated_image_closed_substack"]
theorem closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
    {A W : StackInGroupoids.{u}}
    (a : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (ha : HodgeAtoms.Stack.IsClosedImmersion (X := A) (Y := W) a) :
    ∃ D : ClosedSubstack W, D.objects = saturatedImage a := by
  have hIso : (saturatedImage a).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  have hMap : (saturatedImage a).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} {M} hM f => ?_⟩
    rw [saturatedImage_prop] at hM ⊢
    obtain ⟨x, ⟨e⟩⟩ := hM
    exact ⟨(A.toSchPseudofunctor.map f).toFunctor.obj x,
      ⟨a.naturalityObjIso f x ≪≫
        (W.toSchPseudofunctor.map f).toFunctor.mapIso e⟩⟩
  letI := hIso
  letI := hMap
  -- The corestriction of `a` to its saturated image, as a strong transformation.
  let e : A.toSchPseudofunctor ⟶ (saturatedImage a).fullsubcategory :=
    { app := fun T => Cat.Hom.ofFunctor (((saturatedImage a).prop T).lift
        (a.app T).toFunctor (fun x => saturatedImage_obj_mem a T x))
      naturality := fun {X Y} f => Cat.Hom.isoMk
        ((((saturatedImage a).prop Y).fullyFaithfulι.whiskeringRight _).preimageIso
          (Cat.Hom.toNatIso (a.naturality f)))
      naturality_naturality := by
        intro X Y f g η
        ext x
        apply ((saturatedImage a).prop _).fullyFaithfulι.map_injective
        exact congr_arg (fun α => α.toNatTrans.app x) (a.naturality_naturality η)
      naturality_id := by
        intro X
        ext x
        apply ((saturatedImage a).prop _).fullyFaithfulι.map_injective
        exact congr_arg (fun α => α.toNatTrans.app x) (a.naturality_id X)
      naturality_comp := by
        intro X Y Z f g
        ext x
        apply ((saturatedImage a).prop _).fullyFaithfulι.map_injective
        exact congr_arg (fun α => α.toNatTrans.app x) (a.naturality_comp f g) }
  have heEquiv : ∀ T : Scheme.{u}, ((e.app (.mk (op T))).toFunctor).IsEquivalence := by
    intro T
    obtain ⟨hFaith, hFull⟩ := isClosedImmersion_fibrewise_fullyFaithful a ha T
    haveI : (a.app (.mk (op T))).toFunctor.Full := hFull
    haveI : (a.app (.mk (op T))).toFunctor.Faithful := hFaith
    show (((saturatedImage a).prop (.mk (op T))).lift (a.app (.mk (op T))).toFunctor
      (fun x => saturatedImage_obj_mem a _ x)).IsEquivalence
    rw [Functor.isEquivalence_iff_essImage_of_full_of_faithful]
    apply le_antisymm le_top
    intro z _
    obtain ⟨w, hw⟩ := z
    obtain ⟨x, ⟨iso⟩⟩ := (saturatedImage_prop_iff a _ w).mp hw
    exact ⟨x, ⟨((saturatedImage a).prop _).isoMk iso⟩⟩
  refine ⟨{ objects := saturatedImage a
            isClosedUnderIsomorphisms := hIso
            isClosedUnderMapObj := hMap
            isStack := ?_
            isClosedImmersion := ?_ }, rfl⟩
  · exact (Pseudofunctor.isStack_iff_of_isEquivalence e (fun T => heEquiv T)).mp A.isStack
  · haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app b).toFunctor.IsEquivalence :=
      fun b => heEquiv b.as.unop
    let E := e.equivalenceOfIsEquivalence
    have key : ∀ {A' W' : StackInGroupoids.{u}}
        (a' : A'.toSchPseudofunctor ⟶ W'.toSchPseudofunctor)
        [hMap' : (saturatedImage a').IsClosedUnderMapObj]
        (hStack' : (saturatedImage a').fullsubcategory.IsStack Scheme.fppfTopology)
        (hmem' : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A'.toSchPseudofunctor.obj T),
          (saturatedImage a').prop T ((a'.app T).toFunctor.obj x)),
        Pseudofunctor.StrongTrans.vcomp
          (IntegralSubstack.fullSubstackLift (saturatedImage a') hStack' a' hmem')
          (saturatedImage a').ι = a' := by
      intro A' W' a' hMap' hStack' hmem'
      cases a' with | mk app nat nn ni nc =>
      simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
        Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
        Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      congr 1
      funext X Y f
      apply Iso.ext
      ext x
      simp
      exact Category.comp_id _
    have heιiso : (e ≫ (saturatedImage a).ι) ≅ a :=
      eqToIso (key a
        ((Pseudofunctor.isStack_iff_of_isEquivalence e (fun T => heEquiv T)).mp A.isStack)
        (fun T x => saturatedImage_obj_mem a T x))
    have hiso : (E.inv ≫ a) ≅ (saturatedImage a).ι :=
      (Bicategory.whiskerLeftIso E.inv heιiso.symm) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        (Bicategory.whiskerRightIso E.counit _) ≪≫ (λ_ _)
    exact isRepresentableWith_of_iso hiso
      (IsRepresentableWith.comp_equivalence E.symm ha)

end HodgeAtoms.IntrinsicConeDescent
