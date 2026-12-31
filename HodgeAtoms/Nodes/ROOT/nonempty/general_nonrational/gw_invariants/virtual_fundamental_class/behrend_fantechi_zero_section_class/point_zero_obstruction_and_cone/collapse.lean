module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v₁ v₂ u₁ u₂ u₃ w

section General

variable {B : Type u₁} [Bicategory.{w, v₁} B] {F G : Pseudofunctor B Cat.{v₂, u₂}}

/-- Isomorphic strong transformations have fibrewise isomorphic functors, so one is a fibrewise
equivalence when the other is. -/
@[blueprint "strong_trans_app_is_equivalence_of_iso"]
theorem strongTrans_app_isEquivalence_of_iso {f g : F ⟶ G} (e : f ≅ g) (T : B)
    (h : (f.app T).toFunctor.IsEquivalence) : (g.app T).toFunctor.IsEquivalence := by
  let i : (f.app T).toFunctor ≅ (g.app T).toFunctor :=
    { hom := (e.hom.as.app T).toNatTrans
      inv := (e.inv.as.app T).toNatTrans
      hom_inv_id := congrArg (fun m => (m.as.app T).toNatTrans) e.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app T).toNatTrans) e.inv_hom_id }
  exact Functor.isEquivalence_of_iso i

/-- A right inverse, up to isomorphism, of a fibrewise equivalence is a fibrewise equivalence. -/
@[blueprint "strong_trans_app_is_equivalence_of_section"]
theorem strongTrans_app_isEquivalence_of_section {p : G ⟶ F} {s : F ⟶ G} (e : s ≫ p ≅ 𝟙 F) (T : B)
    (h : (p.app T).toFunctor.IsEquivalence) : (s.app T).toFunctor.IsEquivalence := by
  have hid : ((𝟙 F : F ⟶ F).app T).toFunctor.IsEquivalence :=
    inferInstanceAs (Functor.IsEquivalence (𝟭 (F.obj T)))
  have hsp : ((s.app T).toFunctor ⋙ (p.app T).toFunctor).IsEquivalence :=
    strongTrans_app_isEquivalence_of_iso e.symm T hid
  exact Functor.isEquivalence_of_comp_right _ (p.app T).toFunctor

end General

/-- If a cone stack projects to its base by a fibrewise equivalence, every object of it lies on
the zero section, so its closed subcone is everything. -/
@[blueprint "subcone_prop_of_projection_equivalence"]
theorem PresentationCompatibleClosedSubconeStack.prop_of_isEquivalence {S : Scheme.{u}}
    {X : StackOver S} {E : StackInGroupoids.{u}} (image : PresentationCompatibleClosedSubconeStack X E)
    (hp : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (image.p.app T).toFunctor.IsEquivalence)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : E.toSchPseudofunctor.obj T) :
    Nonempty (x ≅ (image.contractionAction.zeroSection.app T).toFunctor.obj
      ((image.p.app T).toFunctor.obj x)) ∧ image.subcone.objects.prop T x := by
  have := hp T
  let e := image.contractionAction.zeroSection_over
  let j : (image.p.app T).toFunctor.obj ((image.contractionAction.zeroSection.app T).toFunctor.obj
      ((image.p.app T).toFunctor.obj x)) ≅ (image.p.app T).toFunctor.obj x :=
    { hom := (e.hom.as.app T).toNatTrans.app ((image.p.app T).toFunctor.obj x)
      inv := (e.inv.as.app T).toNatTrans.app ((image.p.app T).toFunctor.obj x)
      hom_inv_id := congrArg (fun m : (image.contractionAction.zeroSection ≫ image.p) ⟶
        (image.contractionAction.zeroSection ≫ image.p) =>
          (m.as.app T).toNatTrans.app ((image.p.app T).toFunctor.obj x)) e.hom_inv_id
      inv_hom_id := congrArg (fun m : 𝟙 X.X.toSchPseudofunctor ⟶ 𝟙 X.X.toSchPseudofunctor =>
          (m.as.app T).toNatTrans.app ((image.p.app T).toFunctor.obj x)) e.inv_hom_id }
  let i : x ≅ (image.contractionAction.zeroSection.app T).toFunctor.obj
      ((image.p.app T).toFunctor.obj x) := (image.p.app T).toFunctor.preimageIso j.symm
  refine ⟨⟨i⟩, ?_⟩
  have := image.subcone.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
  exact (image.subcone.objects.prop T).prop_of_iso i.symm (image.contains_zero T _)

/-- A closed substack containing every object has a fibrewise equivalence as inclusion. -/
@[blueprint "closed_substack_inclusion_equivalence_of_all"]
theorem ClosedSubstack.inclusion_isEquivalence_of_forall {Z : StackInGroupoids.{u}}
    (W : ClosedSubstack Z)
    (hW : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj T), W.objects.prop T x)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    letI := W.isClosedUnderMapObj
    ((W.objects.ι).app T).toFunctor.IsEquivalence := by
  let _ := W.isClosedUnderMapObj
  change (ObjectProperty.ι (W.objects.prop T)).IsEquivalence
  have : (ObjectProperty.ι (W.objects.prop T)).EssSurj :=
    ⟨fun x => ⟨⟨x, hW T x⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}

end HodgeAtoms.Stack
