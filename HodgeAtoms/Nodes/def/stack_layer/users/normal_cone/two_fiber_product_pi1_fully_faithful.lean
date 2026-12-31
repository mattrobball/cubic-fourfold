module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-! # The first projection of a categorical pullback is fully faithful

A morphism between objects `(a, c, e)` and `(a', c', e')` of the categorical pullback of
`F : A ⥤ B` and `G : C ⥤ B` is a pair of morphisms `a ⟶ a'` and `c ⟶ c'` compatible with the
structure isomorphisms. If `G` is fully faithful, every morphism `a ⟶ a'` is the first component
of a unique morphism in the pullback. -/

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u₁ u₂ u₃ v₁ v₂ v₃

/-- The first projection of a categorical pullback of categories is fully faithful when the
second leg is fully faithful: a morphism of the pullback is a pair of morphisms of the two legs
compatible with the structure isomorphisms, and the second leg's fullness and faithfulness
determine the second component from the first. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful"]
theorem twoFiberProduct_pi1_fullyFaithful
    {A : Type u₁} {B : Type u₂} {C : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
    [Category.{v₃} C] (F : A ⥤ B) (G : C ⥤ B) (hG : CategoryTheory.Functor.FullyFaithful G) :
    CategoryTheory.Functor.Full (CategoricalPullback.π₁ F G) ∧
      CategoryTheory.Functor.Faithful (CategoricalPullback.π₁ F G) := by
  constructor
  · constructor
    intro x y u
    obtain ⟨v, hv⟩ := hG.map_surjective
      (x.iso.inv ≫ F.map (u : x.fst ⟶ y.fst) ≫ y.iso.hom)
    refine ⟨⟨u, v, ?_⟩, rfl⟩
    exact Eq.trans (Iso.hom_inv_id_assoc x.iso (F.map u ≫ y.iso.hom)).symm
      (congrArg (fun t : (G.obj x.snd ⟶ G.obj y.snd) => x.iso.hom ≫ t) hv).symm
  · constructor
    intro x y f g h
    have h' : f.fst = g.fst := h
    have h2 : G.map f.snd ≫ y.iso.inv ≫ y.iso.hom
        = G.map g.snd ≫ y.iso.inv ≫ y.iso.hom := by
      rw [f.w'_assoc, g.w'_assoc, h']
    simp only [Iso.inv_hom_id, Category.comp_id] at h2
    exact CategoricalPullback.hom_ext h' (hG.map_injective h2)
end HodgeAtoms.Stack
