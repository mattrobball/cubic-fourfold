module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack.ideal_eq_comap
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


namespace Stack

universe u

end Stack

/-- A closed substack of the target of an equivariant morphism whose objects are the
saturated image of that morphism is invariant under the target action. -/
@[blueprint "saturated_image_action_invariant"]
theorem saturatedImage_action_invariant
    {Base : Scheme.{0}} {X : StackOver Base} {C E : StackInGroupoids.{0}}
    {πC : C.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    {πE : E.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    {coneAction : Cones.PointedContractingA1Action X.X C πC X.toBase}
    {action : Cones.PointedContractingA1Action X.X E πE X.toBase}
    (embedding : Cones.EquivariantMorphism coneAction action)
    (D : ClosedSubstack E) (hD : D.objects = saturatedImage embedding.φ)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (c : T.as.unop.presheaf.obj (op ⊤))
    (x : E.toSchPseudofunctor.obj T) (hx : D.objects.prop T x) :
    D.objects.prop T ((action.m T.as.unop c).obj x) := by
  rw [hD, saturatedImage_prop_iff] at hx ⊢
  obtain ⟨y, ⟨i⟩⟩ := hx
  exact ⟨(coneAction.m T.as.unop c).obj y,
    ⟨((embedding.actMod T.as.unop c).app y) ≪≫ (action.m T.as.unop c).mapIso i⟩⟩

/-- An equivariant closed immersion of the descended cone into the target stack admits the
presentation-compatible image subcone and equivalence, with the induced projection comparisons. -/
@[blueprint "obstruction_theory_cone_embedding_closed_image"]
theorem obstructionTheoryConeEmbeddingClosedImage
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (ambPic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (tgtPic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (Ecal : StackInGroupoids.{0})
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck)
    (coneData : RelativeClosedImmersionPackage
      (StackOver.ofSlice F hF hStk).X ambPic.CoGrothendieck)
    (coneAction : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
      coneData.cone coneData.coneProjection (StackOver.ofSlice F hF hStk).toBase)
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (dualMap : StackInGroupoids.Hom coneData.ambient Ecal)
    (embedding : Cones.EquivariantMorphism coneAction action)
    (hEmbedding : embedding.φ = Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap)
    (hClosed : Stack.IsClosedImmersion (X := coneData.cone) (Y := Ecal)
      (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap))
    (hProjection : Nonempty (dualMap ≫ π ≅ coneData.ambientProjection))
    (hPresentation : ∀ D : ClosedSubstack Ecal,
      D.objects = saturatedImage (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) →
      HasHomogeneousConePresentation (X := StackOver.ofSlice F hF hStk) π action D) :
    ∃ (image : PresentationCompatibleClosedSubconeStack
        (StackOver.ofSlice F hF hStk) Ecal)
      (e : Bicategory.Equivalence coneData.cone.toSchPseudofunctor
        image.subcone.toStack.toSchPseudofunctor),
      image.p = π ∧ HEq image.contractionAction action ∧
        (∃ embedding' : Cones.EquivariantMorphism coneAction image.contractionAction,
        embedding'.φ = Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) ∧
      Nonempty (dualMap ≫ image.p ≅ coneData.ambientProjection) ∧
      let ambient : StackOver Base :=
        ⟨Ecal, image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩
      let incl := (ClosedSubstack.inclusionOver ambient image.subcone).left
      Nonempty (e.hom ≫ incl ≅ coneData.inclusion ≫ dualMap) ∧
      Nonempty ((e.hom ≫ incl) ≫ image.p ≅ coneData.coneProjection) := by
  -- The restriction of the ambient map to the cone, as a strong transformation.
  set f := Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap with hfdef
  have hfφ : f = embedding.φ := hEmbedding.symm
  -- The saturated image of `f` is a closed substack of the target.
  obtain ⟨D, hD⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      f hClosed
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  have hmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : coneData.cone.toSchPseudofunctor.obj T),
      D.objects.prop T ((f.app T).toFunctor.obj x) := fun T x => by
    rw [hD]
    exact saturatedImage_obj_mem f T x
  -- The corestriction of `f` to its saturated image, fibrewise an equivalence.
  let e : coneData.cone.toSchPseudofunctor ⟶ D.objects.fullsubcategory :=
    IntegralSubstack.fullSubstackLift D.objects D.isStack f hmem
  have heEquiv : ∀ T : Scheme.{0}, ((e.app (.mk (op T))).toFunctor).IsEquivalence := by
    intro T
    obtain ⟨hFaith, hFull⟩ := isClosedImmersion_fibrewise_fullyFaithful f hClosed T
    haveI : (f.app (.mk (op T))).toFunctor.Full := hFull
    haveI : (f.app (.mk (op T))).toFunctor.Faithful := hFaith
    show (((D.objects.prop (.mk (op T))).lift (f.app (.mk (op T))).toFunctor
      (hmem (.mk (op T)))).IsEquivalence)
    rw [Functor.isEquivalence_iff_essImage_of_full_of_faithful]
    apply le_antisymm le_top
    intro z _
    obtain ⟨w, hw⟩ := z
    rw [hD] at hw
    obtain ⟨x, ⟨iso⟩⟩ := (saturatedImage_prop_iff f _ w).mp hw
    exact ⟨x, ⟨((D.objects.prop _).isoMk iso)⟩⟩
  haveI : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ, (e.app b).toFunctor.IsEquivalence :=
    fun b => heEquiv b.as.unop
  have key : ∀ {A' W' : StackInGroupoids.{0}}
      (a' : A'.toSchPseudofunctor ⟶ W'.toSchPseudofunctor)
      (P : W'.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
      (hStack' : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (hmem' : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : A'.toSchPseudofunctor.obj T),
        P.prop T ((a'.app T).toFunctor.obj x)),
      Pseudofunctor.StrongTrans.vcomp
        (IntegralSubstack.fullSubstackLift P hStack' a' hmem') P.ι = a' := by
    intro A' W' a' P hMap' hStack' hmem'
    obtain ⟨app, nat, nn, ni, nc⟩ := a'
    simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
      Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext X Y g
    apply Iso.ext
    ext x
    simp
    exact Category.comp_id _
  have heιiso : (e ≫ D.objects.ι) ≅ f :=
    eqToIso (key f D.objects D.isStack hmem)
  -- The image subcone package (presentation fields below).
  let E := e.equivalenceOfIsEquivalence
  have hproj : (f ≫ π) ≅ coneData.coneProjection := by
    rw [hfφ]
    exact embedding.overX
  have hzero : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.obj T),
      D.objects.prop T ((action.zeroSection.app T).toFunctor.obj x) := by
    intro T x
    rw [hD, saturatedImage_prop_iff]
    refine ⟨(coneAction.zeroSection.app T).toFunctor.obj x, ⟨?_⟩⟩
    have hfun : (f.app T).toFunctor = (embedding.φ.app T).toFunctor := by
      rw [hfφ]
    rw [hfun]
    exact (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp embedding.zeroMod T)).app x
  have hinv : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (c : T.as.unop.presheaf.obj (op ⊤)) (e' : Ecal.toSchPseudofunctor.obj T),
      D.objects.prop T e' → D.objects.prop T ((action.m T.as.unop c).obj e') :=
    saturatedImage_action_invariant embedding D (by rw [hD, hfφ])
  refine ⟨{ isDeligneMumford := hX
            p := π
            contractionAction := action
            subcone := D
            contains_zero := hzero
            contraction_invariant := hinv
            homogeneous_ideal_pullback := (hPresentation D hD).homogeneous_ideal_pullback
            presentation_compatible := by
              intro U u pres₁ pres₂ fm _ hπ _ J₁ J₂ h₁ h₂
              obtain ⟨eBot⟩ := hπ
              exact D.ideal_eq_comap pres₁.π pres₂.π fm eBot J₁ J₂ h₁ h₂ }, E, rfl, HEq.rfl,
    ⟨embedding, hEmbedding⟩, hProjection, ⟨?_⟩, ⟨?_⟩⟩
  · exact heιiso
  · exact (Bicategory.whiskerRightIso heιiso π) ≪≫ hproj

end HodgeAtoms
