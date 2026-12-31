module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v' u' v u

/-- A strong transformation whose objects all lie in the essential images of a componentwise
fully faithful strong transformation factors through it up to isomorphism. -/
@[blueprint "strong_trans_lift_of_fully_faithful"]
theorem exists_strongTrans_lift_of_fullyFaithful {C : Type u} [Category.{v} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (θ : F ⟶ H) (η : G ⟶ H)
    (hη : ∀ X : LocallyDiscrete Cᵒᵖ, (η.app X).toFunctor.FullyFaithful)
    (h : ∀ (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X),
      (η.app X).toFunctor.essImage ((θ.app X).toFunctor.obj x)) :
    ∃ a : F ⟶ G, Nonempty (a ≫ η ≅ θ) := by
  have hfst : ∀ X : LocallyDiscrete Cᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.fst θ η).app X).toFunctor.IsEquivalence := by
    intro X
    change (Limits.CategoricalPullback.π₁ (θ.app X).toFunctor
      (η.app X).toFunctor).IsEquivalence
    refine { faithful := ⟨fun {a b m m'} hm => ?_⟩, full := ⟨fun {a b} g => ?_⟩,
             essSurj := ⟨fun x => ?_⟩ }
    · apply Limits.CategoricalPullback.hom_ext
      · exact hm
      · apply (hη X).map_injective
        apply (cancel_epi a.iso.hom).mp
        have hm' : m.fst = m'.fst := hm
        rw [← m.w, ← m'.w, hm']
    · refine ⟨⟨g, (hη X).preimage (a.iso.inv ≫ (θ.app X).toFunctor.map g ≫ b.iso.hom), ?_⟩, rfl⟩
      simp only [Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]
      rfl
    · obtain ⟨y, ⟨e⟩⟩ := h X x
      exact ⟨⟨x, y, e.symm⟩, ⟨Iso.refl _⟩⟩
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.fst θ η)
  refine ⟨e.inv ≫ TauCeti.Stack.twoFiberProduct.snd θ η, ⟨?_⟩⟩
  exact Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso e.inv (TauCeti.Stack.twoFiberProduct.iso θ η).symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e.counit θ ≪≫
    Bicategory.leftUnitor θ

end HodgeAtoms
