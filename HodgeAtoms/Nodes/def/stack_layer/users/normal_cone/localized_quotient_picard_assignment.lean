module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_morphism_class_category
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.localized_picard_assignment_of_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

@[expose] public section

universe u v w

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Quotient diagrams of arrows give localized additive maps whenever the
chosen pushforwards along the designated maps are additive equivalences. -/
@[blueprint "localized_quotient_picard_assignment"]
theorem exists_localizedQuotientPicardAssignment {X D : Type*} [Category* X] [Category* D]
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})) (Q : X ⥤ D)
    (W : MorphismProperty X) [Q.IsLocalization W]
    (hT : ∀ {K L} (f : K ⟶ L), W f →
      ∀ (g : (PicardStackDiagram.ofArrow J (T.obj K)).Hom
          (PicardStackDiagram.ofArrow J (T.obj L))
          (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L))),
        IsAdditiveQuotientPushforward J (T.map f) g →
          PicardStackDiagram.IsEquivalence g)
    (H : X → PicardStackDiagram Cᵒᵖ) (h : ∀ K, (H K).Transition)
    (hDiagram : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩) :
    ∃ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L : X}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
      IsDerivedPicardAssignment J T Q H h (@F) (@chain) := by
  let E := Σ P : PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ, P.Transition
  let assignment (objects : X → E) : Prop :=
    let H' (K : X) := (objects K).1
    let h' (K : X) : (H' K).Transition := (objects K).2
    ∃ (F : PicardStackDiagram.LocalizedMaps H' h' Q.obj)
      (chain : ∀ {K L : X}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)),
      IsDerivedPicardAssignment J T Q H' h' (@F) (@chain)
  let diagram (K : X) := PicardStackDiagram.ofArrow J (T.obj K)
  let transition (K : X) : (diagram K).Transition := quotientPicardRestriction J (T.obj K)
  have hcanonical : assignment (fun K => ⟨diagram K, transition K⟩) := by
    classical
    let A := Sheaf J AddCommGrpCat.{w}
    let push : ∀ {d e : Arrow A}, (d ⟶ e) →
        (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
          (quotientPicardRestriction J d) (quotientPicardRestriction J e) :=
      fun {_ _} f => Classical.choose (existsAdditiveQuotientPushforward J f)
    have hpush {d e : Arrow A} (f : d ⟶ e) :
        IsAdditiveQuotientPushforward J f (push f) :=
      Classical.choose_spec (existsAdditiveQuotientPushforward J f)
    let chain : ∀ {K L : X}, (K ⟶ L) → (diagram K).Hom (diagram L)
        (transition K) (transition L) := fun {_ _} f => push (T.map f)
    obtain ⟨push_id, push_comp⟩ := quotientPicardPushforward_functorLaws J (@push) (@hpush)
    have chain_id (K : X) : (chain (𝟙 K)).IsIsomorphic PicardStackMorphism.id := by
      change (push (T.map (𝟙 K))).IsIsomorphic _
      rw [T.map_id]
      exact push_id _
    have chain_comp {K L M : X} (f : K ⟶ L) (g : L ⟶ M) :
        (chain (f ≫ g)).IsIsomorphic ((chain f).comp (chain g)) := by
      change (push (T.map (f ≫ g))).IsIsomorphic ((push (T.map f)).comp (push (T.map g)))
      rw [T.map_comp]
      exact push_comp _ _
    obtain ⟨cat, classOf, class_surj, class_eq, class_id, class_comp⟩ :=
      PicardStackDiagram.exists_morphismClassCategory.{u, v, max u v (w + 1), max u v w}
        (B := Cᵒᵖ)
    letI := cat
    let obj (K : X) : E := ⟨diagram K, transition K⟩
    let G : X ⥤ E := {
      obj := obj
      map {K L} f := @classOf (obj K) (obj L) (chain f)
      map_id K := ((@class_eq (obj K) (obj K) _ _).mpr (chain_id K)).trans (class_id (obj K))
      map_comp {K L M} f g := ((@class_eq (obj K) (obj M) _ _).mpr (chain_comp f g)).trans
        (@class_comp (obj K) (obj L) (obj M) _ _) }
    have inverts : W.IsInvertedBy G := by
      intro K L f hf
      obtain ⟨inv, left, right⟩ :=
        hT f hf (push (T.map f)) (hpush (T.map f))
      refine ⟨@classOf (obj L) (obj K) inv, ?_, ?_⟩
      · change @classOf (obj K) (obj L) (chain f) ≫ @classOf (obj L) (obj K) inv = 𝟙 (obj K)
        rw [← class_comp, ← class_id]
        exact (class_eq _ _).mpr left
      · change @classOf (obj L) (obj K) inv ≫ @classOf (obj K) (obj L) (chain f) = 𝟙 (obj L)
        rw [← class_comp, ← class_id]
        exact (class_eq _ _).mpr right
    obtain ⟨F, hF⟩ := PicardStackDiagram.exists_localizedAssignment_of_classes
      diagram transition Q W G inverts (@chain)
      (fun {K L} g => @classOf (obj K) (obj L) g)
      (fun K L => class_surj (obj K) (obj L))
      (fun {K L} g k => @class_eq (obj K) (obj L) g k)
      (fun K => class_id (obj K))
      (fun {K L M} g k => @class_comp (obj K) (obj L) (obj M) g k) (fun _ => rfl)
    refine ⟨@F, @chain, fun _ => rfl, ?_, hF⟩
    intro K L f
    exact ⟨push (T.map f), hpush (T.map f), HEq.rfl⟩
  have hObjects : (fun K => (⟨H K, h K⟩ : E)) = fun K => ⟨diagram K, transition K⟩ :=
    funext hDiagram
  exact (congrArg assignment hObjects).mpr hcanonical

end HodgeAtoms.Stack
