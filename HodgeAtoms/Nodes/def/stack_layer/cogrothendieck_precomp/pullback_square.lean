module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

/-!
# The total category of a precomposition is a pullback

For a functor `K : A ⥤ B` and a pseudofunctor `P` on `B`, the total category of the precomposition
of `P` with `K` is the 2-pullback of the total category of `P` along `K`.
-/

public section

open CategoryTheory Opposite Pseudofunctor
open scoped Bicategory

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- For a functor `K : A ⥤ B` and a pseudofunctor `P` on `B`, the square with sides
`coGrothendieckPrecomp K P`, `K` and the two functors to `A` and `B` is a 2-pullback of
categories. -/
theorem exists_coGrothendieckPrecomp_square {A B : Type*} [Category* A] [Category* B] (K : A ⥤ B)
    (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat) :
    ∃ ε : coGrothendieckPrecomp K P ⋙ CoGrothendieck.forget P ≅
        CoGrothendieck.forget (K.op.toPseudofunctor.comp P) ⋙ K,
      (∀ {x y : (K.op.toPseudofunctor.comp P).CoGrothendieck}
        (n : (coGrothendieckPrecomp K P).obj x ⟶ (coGrothendieckPrecomp K P).obj y)
        (g : (CoGrothendieck.forget (K.op.toPseudofunctor.comp P)).obj x ⟶
          (CoGrothendieck.forget (K.op.toPseudofunctor.comp P)).obj y),
        (CoGrothendieck.forget P).map n ≫ ε.hom.app y = ε.hom.app x ≫ K.map g →
          ∃! h : x ⟶ y, (coGrothendieckPrecomp K P).map h = n ∧
            (CoGrothendieck.forget (K.op.toPseudofunctor.comp P)).map h = g) ∧
      ∀ (y : P.CoGrothendieck) (c : A) (ζ : (CoGrothendieck.forget P).obj y ≅ K.obj c),
        ∃ (z : (K.op.toPseudofunctor.comp P).CoGrothendieck)
          (k : y ≅ (coGrothendieckPrecomp K P).obj z)
          (l : c ≅ (CoGrothendieck.forget (K.op.toPseudofunctor.comp P)).obj z),
          (CoGrothendieck.forget P).map k.hom ≫ ε.hom.app z = ζ.hom ≫ K.map l.hom := by
  refine ⟨NatIso.ofComponents (fun x => Iso.refl (K.obj x.base)) (fun {x y} f => ?_), ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rintro x y ⟨nb, nf⟩ g h
    have h' : nb = K.map g := (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
    subst h'
    refine ⟨⟨g, nf⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨mb, mf⟩ ⟨h₁, h₂⟩
    have h₂' : mb = g := h₂
    subst h₂'
    have h₁' : (⟨K.map mb, mf⟩ : (coGrothendieckPrecomp K P).obj x ⟶
        (coGrothendieckPrecomp K P).obj y) = ⟨K.map mb, nf⟩ := h₁
    injection h₁' with _ hf
    exact congrArg (CoGrothendieck.Hom.mk mb) hf
  · intro y c ζ
    let z : (K.op.toPseudofunctor.comp P).CoGrothendieck :=
      ⟨c, (P.map ζ.inv.op.toLoc).toFunctor.obj y.fiber⟩
    let a : (coGrothendieckPrecomp K P).obj z ⟶ y := ⟨ζ.inv, 𝟙 _⟩
    have : IsIso a.base := inferInstanceAs (IsIso ζ.inv)
    have : IsIso a.fiber :=
      inferInstanceAs (IsIso (𝟙 ((P.map ζ.inv.op.toLoc).toFunctor.obj y.fiber)))
    have : IsIso a := coGrothendieck_hom_isIso_of_components a
    refine ⟨z, (asIso a).symm, Iso.refl c, ?_⟩
    have h1 : (CoGrothendieck.forget P).map (inv a) = ζ.hom := by
      have h : (CoGrothendieck.forget P).map (inv a) ≫ ζ.inv = 𝟙 _ := by
        have h2 := congrArg (CoGrothendieck.forget P).map (IsIso.inv_hom_id a)
        rw [Functor.map_comp, Functor.map_id] at h2
        exact h2
      exact (Iso.comp_inv_eq_id ζ).mp h
    refine (Category.comp_id _).trans (h1.trans ?_)
    exact ((congrArg (ζ.hom ≫ ·) (K.map_id c)).trans (Category.comp_id _)).symm

end HodgeAtoms.Stack
