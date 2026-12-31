module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The zeroth projection and the remaining tuple exhibit the next scheme power
as the product with Y over the base, including for an empty remaining tuple. -/
@[blueprint "HodgeAtoms.trrPower_head_pullback"]
theorem trrPower_head_pullback {S : Scheme.{u}} (Y : Over S) (n : ℕ) :
    IsPullback (WidePullback.π (fun _ : Fin (n + 1) => Y.hom) 0)
      (schemePowerDropFirst Y n).left Y.hom (schemePower Y n).hom := by
  let π (k : ℕ) := WidePullback.π (fun _ : Fin k => Y.hom)
  let p := (schemePowerDropFirst Y n).left
  have hs (i : Fin n) : p ≫ π n i = π (n + 1) i.succ :=
    WidePullback.lift_π _ _ _ _ _
  have hp : p ≫ (schemePower Y n).hom = (schemePower Y (n + 1)).hom :=
    Over.w (schemePowerDropFirst Y n)
  have hz : π (n + 1) 0 ≫ Y.hom = (schemePower Y (n + 1)).hom :=
    WidePullback.π_arrow _ _
  refine IsPullback.mk' (hz.trans hp.symm) ?_ ?_
  · intro T g g' h h'
    apply WidePullback.hom_ext
    · intro i
      cases i using Fin.cases with
      | zero => exact h
      | succ i =>
        change g ≫ π _ _ = g' ≫ π _ _
        rw [← hs i, ← Category.assoc, ← Category.assoc, h']
    · change g ≫ (schemePower Y (n + 1)).hom = g' ≫ (schemePower Y (n + 1)).hom
      rw [← hp, ← Category.assoc, ← Category.assoc, h']
  · intro T a b hab
    let f : Fin (n + 1) → (T ⟶ Y.left) := Fin.cons a (fun i => b ≫ π n i)
    have hf (i : Fin (n + 1)) : f i ≫ Y.hom = a ≫ Y.hom := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [f, Fin.cons_succ, Category.assoc]
        rw [hab]
        exact congrArg (b ≫ ·) (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i)
    let l : T ⟶ (schemePower Y (n + 1)).left := WidePullback.lift (a ≫ Y.hom) f hf
    have hl (i : Fin (n + 1)) : l ≫ π _ i = f i := WidePullback.lift_π _ _ _ _ i
    refine ⟨l, hl 0, ?_⟩
    apply WidePullback.hom_ext
    · intro i
      change (l ≫ p) ≫ π n i = b ≫ π n i
      rw [Category.assoc, hs, hl]
      simp only [f, Fin.cons_succ]
    · change (l ≫ p) ≫ (schemePower Y n).hom = b ≫ (schemePower Y n).hom
      rw [Category.assoc, hp, ← hab]
      exact WidePullback.lift_base _ _ _ _

end HodgeAtoms
