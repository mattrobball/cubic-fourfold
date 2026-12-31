module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits
open Stacks.CategoryTheory.Limits.CategoricalPullback

set_option backward.isDefEq.respectTransparency false

/-- A comparison to a categorical pullback is an equivalence when it agrees
with a given equivalence on both projections and on the comparison cell. -/
theorem productAtlasEquivalence {W B A D : Type*} [Category W] [Category B]
    [Category A] [Category D] (π : B ⥤ D) (a : A ⥤ D) (b : W ⥤ B) (k : W ⥤ A)
    (e : k ⋙ a ≅ b ⋙ π) (r : W ⥤ CategoricalPullback π a) [r.IsEquivalence]
    (u : r ⋙ CategoricalPullback.π₁ π a ≅ b) (v : r ⋙ CategoricalPullback.π₂ π a ≅ k)
    (he : ∀ w, e.inv.app w = π.map (u.inv.app w) ≫ (r.obj w).iso.hom ≫ a.map (v.hom.app w)) :
    (squareComparison b k π a e.symm).IsEquivalence := by
  have h : r ≅ squareComparison b k π a e.symm := by
    refine NatIso.ofComponents (fun w => CategoricalPullback.mkIso (u.app w) (v.app w) ?_) ?_
    · change π.map (u.hom.app w) ≫ e.inv.app w = (r.obj w).iso.hom ≫ a.map (v.hom.app w)
      rw [he]
      simp
    · intro x y j
      apply CategoricalPullback.hom_ext
      · exact u.hom.naturality j
      · exact v.hom.naturality j
  exact Functor.isEquivalence_of_iso h

/-- Exchanging the two projections exchanges the comparison functors. -/
theorem productAtlasSwap {W B A D : Type*} [Category W] [Category B]
    [Category A] [Category D] (π : B ⥤ D) (a : A ⥤ D) (b : W ⥤ B) (k : W ⥤ A)
    (e : b ⋙ π ≅ k ⋙ a) :
    squareComparison b k π a e ⋙ CategoricalPullback.swap π a =
      squareComparison k b a π e.symm := by
  refine Functor.hext (fun x => CategoricalPullback.swap_obj π a ((squareComparison b k π a e).obj x)) ?_
  intro x y m
  exact CategoricalPullback.swap_map_heq π a ((squareComparison b k π a e).map m)

/-- Base change of a cartesian square of categories, in the order of the
projections used for relative cotangent presentations. -/
theorem productAtlasPaste {W B A D X : Type*} [Category W] [Category B]
    [Category A] [Category D] [Category X] (π : B ⥤ D) (a : A ⥤ D) (b : W ⥤ B)
    (k : W ⥤ A) (e : k ⋙ a ≅ b ⋙ π) (p : X ⥤ B)
    [(squareComparison b k π a e.symm).IsEquivalence]
    (θ : CategoricalPullback.π₁ p b ⋙ p ⋙ π ≅ (CategoricalPullback.π₂ p b ⋙ k) ⋙ a)
    (hθ : ∀ x, θ.hom.app x = π.map x.iso.hom ≫ e.inv.app x.snd) :
    (squareComparison (CategoricalPullback.π₁ p b) (CategoricalPullback.π₂ p b ⋙ k)
      (p ⋙ π) a θ).IsEquivalence := by
  have : (squareComparison k b a π e).IsEquivalence := by
    rw [← show squareComparison b k π a e.symm ⋙ CategoricalPullback.swap π a =
      squareComparison k b a π e from productAtlasSwap π a b k e.symm]
    infer_instance
  let R := CategoricalPullback.π₁ p b
  let S := CategoricalPullback.π₂ p b
  let α : S ⋙ b ≅ R ⋙ p := (CategoricalPullback.catCommSq p b).iso.symm
  have h : (squareComparison (S ⋙ k) R a (p ⋙ π)
      (pasteFiller S R b p α k a π e)).IsEquivalence := by
    apply (isEquivalence_squareComparison_paste_iff S R b p α k a π e).2
    have eq : CategoricalPullback.swap p b = squareComparison S R b p α := by
      refine Functor.hext (fun x => CategoricalPullback.swap_obj p b x) ?_
      intro x y m
      exact CategoricalPullback.swap_map_heq p b m
    rw [← eq]
    infer_instance
  have ht : θ = (pasteFiller S R b p α k a π e).symm := by
    ext x
    rw [hθ]
    rfl
  rw [ht]
  rw [← productAtlasSwap a (p ⋙ π) (S ⋙ k) R (pasteFiller S R b p α k a π e)]
  infer_instance

end HodgeAtoms.Stack
