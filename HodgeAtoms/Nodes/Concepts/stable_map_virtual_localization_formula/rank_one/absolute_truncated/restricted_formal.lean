module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic

/-!
# The formal pasting step for the restricted torsor arrow
-/

public section

open CategoryTheory

namespace HodgeAtoms

/-- The formal step: pasting of the pulled-back arrow, the marking on the cover, the hypothesis
on the cover and the two truncated pullbacks. -/
theorem restricted_formal {C : Type*} [Category C]
    {A W D M M' E1 B2 B T E3 B2' G T1 : C}
    {x : A ⟶ M} {y : M ⟶ B} {π' : B ⟶ T}
    {m : A ⟶ D} {u : D ⟶ M'} {v : M' ⟶ B}
    {ci : D ⟶ E1} {w : E1 ⟶ B2} {d : B2 ⟶ B}
    {p0 : A ⟶ W} {sq0 : W ⟶ D}
    {tκ : E1 ⟶ B2'} {td : B2' ⟶ T}
    {jh : E1 ⟶ E3} {tκφ : E3 ⟶ B2'}
    {sqp : E3 ⟶ G} {t' : G ⟶ T1} {tdp' : T1 ⟶ T}
    (e1 : x ≫ y = m ≫ u ≫ v)
    (e2 : u ≫ v ≫ π' = ci ≫ w ≫ d ≫ π')
    (e3 : m ≫ ci = p0 ≫ sq0 ≫ ci)
    (e5 : w ≫ d ≫ π' = tκ ≫ td)
    (e6 : tκ = jh ≫ tκφ)
    (e7 : tκφ ≫ td = sqp ≫ t' ≫ tdp') :
    x ≫ y ≫ π' = p0 ≫ sq0 ≫ ci ≫ jh ≫ sqp ≫ t' ≫ tdp' := by
  rw [← Category.assoc x y π', e1, ← Category.assoc m u v, Category.assoc (m ≫ u) v π',
    Category.assoc m u (v ≫ π'), e2, ← Category.assoc m ci (w ≫ d ≫ π'), e3, e5,
    ← Category.assoc (p0 ≫ sq0 ≫ ci) tκ td, e6, ← Category.assoc (p0 ≫ sq0 ≫ ci) jh tκφ,
    Category.assoc ((p0 ≫ sq0 ≫ ci) ≫ jh) tκφ td, e7]
  simp only [Category.assoc]

end HodgeAtoms
