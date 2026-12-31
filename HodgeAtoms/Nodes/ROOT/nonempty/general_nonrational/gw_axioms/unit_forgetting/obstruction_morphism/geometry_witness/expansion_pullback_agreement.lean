module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- An overlap arrow commuting with the two projections and local maps
forces agreement after restriction to compatible test points. -/
@[blueprint "HodgeAtoms.Stack.expansion_pullback_agreement"]
theorem expansion_pullback_agreement {C : Type*} [Category* C] [HasPullbacks C]
    {A B S T U V W : C} (p : A ⟶ S) (f : U ⟶ S) (g : V ⟶ S)
    (u : T ⟶ U) (v : T ⟶ V)
    (r : pullback p f ⟶ W) (s : pullback p g ⟶ W)
    (m : pullback (pullback.snd p f) u ⟶ pullback (pullback.snd p g) v)
    (h₁ : m ≫ pullback.fst _ v ≫ pullback.fst p g =
      pullback.fst _ u ≫ pullback.fst p f)
    (h₂ : m ≫ pullback.snd _ v = pullback.snd _ u)
    (h₃ : m ≫ pullback.fst _ v ≫ s = pullback.fst _ u ≫ r)
    (x : B ⟶ pullback p f) (y : B ⟶ pullback p g) (t : B ⟶ T)
    (hx : x ≫ pullback.snd p f = t ≫ u) (hy : y ≫ pullback.snd p g = t ≫ v)
    (he : x ≫ pullback.fst p f = y ≫ pullback.fst p g) :
    x ≫ r = y ≫ s := by
  let a := pullback.lift x t hx
  have h : a ≫ m ≫ pullback.fst _ v = y := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc,
        show a ≫ pullback.fst _ u = x from pullback.lift_fst _ _ _, he]
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc m,
        h₂, ← Category.assoc, show a ≫ pullback.snd _ u = t from pullback.lift_snd _ _ _, hy]
  rw [← h, Category.assoc, Category.assoc, h₃, ← Category.assoc,
    show a ≫ pullback.fst _ u = x from pullback.lift_fst _ _ _]

end HodgeAtoms.Stack
