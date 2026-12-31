module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_preimage_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A closed evaluation with the specified image functor identifies the
source with the representing subscheme, compatibly with evaluation. -/
theorem bigJFixed_image_equiv {S : Scheme.{0}} {G : StackOver S} {F Y : Over S}
    (i : F ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i.left] :
    let R : StackOver S := ⟨schemeStack F.left, schemeStackMap F.hom⟩
    let D : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
    ∀ (f : StackOver.Hom G D), HodgeAtoms.Stack.IsClosedImmersion f.left →
      (∀ (Z : Scheme.{0}) (j : Z ⟶ Y.left),
        (∃ v, ((f.left.app ⟨op Z⟩).toFunctor.obj v).down.as = j) ↔
          ∃ k : Z ⟶ F.left, k ≫ i.left = j) →
      ∃ p : StackOver.Hom R G, p.left.IsFiberwiseEquiv ∧
        ∀ (Z : Scheme.{0}) (k : Z ⟶ F.left),
          (((p.left.vcomp f.left).app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left := by
  intro R D f hf him
  obtain ⟨W,e,he,heq,hw⟩ := closedSubstack_of_stackClosedImmersion f hf
  have hW (Z : Scheme.{0}) (j : Z ⟶ Y.left) :
      W.objects.prop ⟨op Z⟩ ⟨⟨j⟩⟩ ↔ ∃ k : Z ⟶ F.left, k ≫ i.left = j := by
    rw [hw, ← him]
    constructor
    · rintro ⟨v,⟨a⟩⟩
      exact ⟨v,hom_eq (yoneda.obj Y.left) a.hom⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v,⟨Iso.refl _⟩⟩
  obtain ⟨m,hm,hmi⟩ := closedImmersion_closedSubstack_equiv F.hom Y.hom i.left (Over.w i) W hW
  obtain ⟨u,hu,⟨a⟩,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  refine ⟨@CategoryStruct.comp (Over (schemeStack S)) _ R.toOver (W.toStackOver D).toOver
    G.toOver m u, hm.comp hu, ?_⟩
  intro Z k
  rw [← heq]
  let x := (m.left.app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩
  have h := hom_eq (yoneda.obj Y.left) (((W.inclusionOver D).left.app ⟨op Z⟩).toFunctor.map
    ((a.hom.as.app ⟨op Z⟩).toNatTrans.app x))
  refine h.trans ?_
  change (((m.left.vcomp (W.inclusionOver D).left).app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = _
  rw [hmi]
  rfl

end HodgeAtoms
