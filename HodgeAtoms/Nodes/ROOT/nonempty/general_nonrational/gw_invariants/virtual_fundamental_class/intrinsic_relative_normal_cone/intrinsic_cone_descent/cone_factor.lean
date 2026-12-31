module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

/-- Detect factorization through a cone after a smooth, surjective comparison
with the pulled-back cone. The fibre condition only involves pairs of points
over the same point of the finer base. -/
@[blueprint "HodgeAtoms.Stack.coneFactor_iff_of_smooth"]
theorem coneFactor_iff_of_smooth
    {U V : Scheme.{0}} {A C : Over U} {B D : Over V} (h : V ⟶ U)
    (i : C ⟶ A) (j : D ⟶ B) [Mono j.left]
    (m : B.left ⟶ A.left) (hm : m ≫ A.hom = B.hom ≫ h)
    (α : D ⟶ (Over.pullback h).obj C) [Smooth α.left] [Surjective α.left]
    (sq : j.left ≫ m = α.left ≫ pullback.fst C.hom h ≫ i.left)
    (fib : ∀ (T : Scheme.{0}) (t : T ⟶ B.left) (z : T ⟶ D.left),
      t ≫ B.hom = z ≫ D.hom → t ≫ m = z ≫ j.left ≫ m →
        ∃ z' : T ⟶ D.left, z' ≫ j.left = t)
    (T : Scheme.{0}) (t : T ⟶ B.left) :
    (∃ z : T ⟶ D.left, z ≫ j.left = t) ↔
      ∃ y : T ⟶ C.left, y ≫ i.left = t ≫ m := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z ≫ α.left ≫ pullback.fst C.hom h, by simp only [Category.assoc, sq]⟩
  rintro ⟨y, hy⟩
  have hb : y ≫ C.hom = (t ≫ B.hom) ≫ h := by
    rw [← Over.w i, ← Category.assoc, hy, Category.assoc, hm, Category.assoc]
  let b : T ⟶ ((Over.pullback h).obj C).left := pullback.lift y (t ≫ B.hom) hb
  let p := pullback.fst b α.left
  let z := pullback.snd b α.left
  have comm : p ≫ b = z ≫ α.left := pullback.condition
  have hz : p ≫ t ≫ B.hom = z ≫ D.hom := by
    rw [← Over.w α, ← Category.assoc z, ← comm, Category.assoc]
    exact congrArg (p ≫ ·) (pullback.lift_snd y (t ≫ B.hom) hb).symm
  have hz' : (p ≫ t) ≫ m = z ≫ j.left ≫ m := by
    rw [sq, ← Category.assoc z, ← comm, Category.assoc, Category.assoc]
    simp only [b, pullback.lift_fst_assoc, hy]
  obtain ⟨l, hl⟩ := fib _ (p ≫ t) z ((Category.assoc _ _ _).trans hz) hz'
  have : EffectiveEpi p := by unfold p; infer_instance
  have compat : ∀ {Z : Scheme.{0}} (a b₁ : Z ⟶ pullback b α.left),
      a ≫ p = b₁ ≫ p → a ≫ l = b₁ ≫ l := by
    intro Z a b hab
    apply (cancel_mono j.left).mp
    rw [Category.assoc, Category.assoc, hl, ← Category.assoc, hab, Category.assoc]
  refine ⟨EffectiveEpi.desc p l compat, (cancel_epi p).mp ?_⟩
  rw [← Category.assoc, EffectiveEpi.fac, hl]

end HodgeAtoms.Stack
