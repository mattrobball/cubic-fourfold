module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Fin.Tuple.Basic

public section
open CategoryTheory
namespace HodgeAtoms

/-- Split the simultaneous gluing of an ordered star at the last branch.
The comparison respects every inclusion, so the same step applies to the
universal property after any base change of the curves. -/
theorem bigJFixed_star_step {C : Type*} [Category C] {n : ℕ} {S P Q : C}
    (X : Fin (n+2) → C) (s : Fin (n+1) → (S ⟶ X 0))
    (t : ∀ i : Fin (n+1), S ⟶ X i.succ)
    (p : ∀ i : Fin (n+1), X i.castSucc ⟶ P) (q : ∀ i, X i ⟶ Q)
    (hp : ∀ i : Fin n, s i.castSucc ≫ p 0 = t i.castSucc ≫ p i.succ)
    (hq : ∀ i, s i ≫ q 0 = t i ≫ q i.succ)
    (up : ∀ (Z : C) (f : ∀ i : Fin (n+1), X i.castSucc ⟶ Z),
      (∀ i : Fin n, s i.castSucc ≫ f 0 = t i.castSucc ≫ f i.succ) →
        ∃! b : P ⟶ Z, ∀ i, p i ≫ b = f i)
    (uq : ∀ (Z : C) (f : ∀ i, X i ⟶ Z), (∀ i, s i ≫ f 0 = t i ≫ f i.succ) →
        ∃! b : Q ⟶ Z, ∀ i, q i ≫ b = f i) :
    ∃ a : P ⟶ Q, (∀ i, p i ≫ a = q i.castSucc) ∧
      IsPushout (s (Fin.last n) ≫ p 0) (t (Fin.last n)) a (q (Fin.last (n+1))) := by
  obtain ⟨a,ha,_⟩ := up Q (fun i => q i.castSucc) (fun i => hq i.castSucc)
  refine ⟨a,ha,IsPushout.mk' ?_ ?_ ?_⟩
  · erw [Category.assoc, ha]
    exact hq (Fin.last n)
  · intro Z u v hu hv
    have eq := uq Z (fun i => q i ≫ u) (fun i => by erw [← Category.assoc, hq, Category.assoc])
    refine eq.unique (fun _ => rfl) ?_
    intro i
    refine Fin.lastCases hv.symm (fun j => ?_) i
    erw [← ha, Category.assoc, Category.assoc, hu]
  · intro Z u v h
    let f := Fin.snoc (α := fun i => X i ⟶ Z) (fun i => p i ≫ u) v
    have pref (i : Fin (n+1)) : f i.castSucc = p i ≫ u := by
      simp only [f, Fin.snoc_castSucc]
    have last : f (Fin.last (n+1)) = v := by simp only [f, Fin.snoc_last]
    have h0 : f 0 = p 0 ≫ u := pref 0
    have matchNode : ∀ i, s i ≫ f 0 = t i ≫ f i.succ := by
      intro i
      erw [h0]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change s (Fin.last n) ≫ p 0 ≫ u = t (Fin.last n) ≫ f (Fin.last (n+1))
        erw [← Category.assoc, h, last]
      · erw [pref j.succ,
          ← Category.assoc, hp, Category.assoc]
    obtain ⟨b,hb,_⟩ := uq Z f matchNode
    refine ⟨b,?_,(hb _).trans last⟩
    have eq := up Z (fun i => p i ≫ u) (fun i => by erw [← Category.assoc, hp, Category.assoc])
    refine eq.unique (fun i => ?_) (fun _ => rfl)
    erw [← Category.assoc, ha, hb]
    exact pref i

end HodgeAtoms
