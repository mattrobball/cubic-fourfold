module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# A square at the unit

Two functors `p` and `a` from `P'` to `B`, both retractions of `u : B ⥤ P'`, and two squares over `i`
which agree along the unit, with `B` a groupoid. A morphism that makes the square of `p` commute at an object near the unit
makes the square of `a` commute.
-/

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {P : Type u₃}
  [Category.{v₃} P] {P' : Type u₄} [Category.{v₄} P'] {i : A ⥤ B} {pA : P ⥤ A} {j : P ⥤ P'}
  {p a : P' ⥤ B} {u : B ⥤ P'}

/-- Let `before` and `fix` be the comparisons of `pA ⋙ i` with `j ⋙ p` and `j ⋙ a`, and let them agree
along `c : j (q') ≅ u b`. If `s` and `t` are inverse to the retractions of `u` along `ν : r ≅ u y`,
and `l` is `s` followed by `p τ`, up to `before`, then `l` is `t` followed by `a τ`, up to `fix`. -/
theorem fix_eq_of_before_eq [IsGroupoid B] [p.Faithful] (before : pA ⋙ i ⟶ j ⋙ p) (fix : pA ⋙ i ⟶ j ⋙ a)
    (ηp : u ⋙ p ⟶ 𝟭 B) (ηa : u ⋙ a ⟶ 𝟭 B) {q q' : P} {b : B} (μ : q ≅ q')
    (c : j.obj q' ⟶ u.obj b)
    (hunit : before.app q' ≫ p.map c ≫ ηp.app b = fix.app q' ≫ a.map c ≫ ηa.app b)
    {y : B} {r : P'} (ν : r ≅ u.obj y) {s : y ⟶ p.obj r} {t : y ⟶ a.obj r}
    (hs : s ≫ p.map ν.hom ≫ ηp.app y = 𝟙 y) (ht : t ≫ a.map ν.hom ≫ ηa.app y = 𝟙 y)
    (τ : r ⟶ j.obj q) (l : y ⟶ i.obj (pA.obj q))
    (hl : l ≫ before.app q = s ≫ p.map τ) : l ≫ fix.app q = t ≫ a.map τ := by
  let m : r ⟶ u.obj b := τ ≫ j.map μ.hom ≫ c
  let ζ : y ⟶ b := inv (ηp.app y) ≫ p.map (ν.inv ≫ m) ≫ ηp.app b
  have hζ : u.map ζ = ν.inv ≫ m := by
    apply p.map_injective
    have h := ηp.naturality ζ
    rw [← cancel_mono (ηp.app b)]
    simpa [ζ] using h
  have hm : m = ν.hom ≫ u.map ζ := by rw [hζ, Iso.hom_inv_id_assoc]
  have hb := before.naturality μ.hom
  have hf := fix.naturality μ.hom
  have h1 : s ≫ p.map m ≫ ηp.app b = ζ := by
    have h := ηp.naturality ζ
    dsimp at h
    rw [hm, Functor.map_comp, Category.assoc, h, reassoc_of% hs]
  have h2 : t ≫ a.map m ≫ ηa.app b = ζ := by
    have h := ηa.naturality ζ
    dsimp at h
    rw [hm, Functor.map_comp, Category.assoc, h, reassoc_of% ht]
  have h3 : l ≫ before.app q ≫ p.map (j.map μ.hom ≫ c) ≫ ηp.app b = ζ := by
    rw [reassoc_of% hl, ← h1]
    simp only [m, Functor.map_comp, Category.assoc]
  have h4 : l ≫ fix.app q ≫ a.map (j.map μ.hom ≫ c) ≫ ηa.app b = ζ := by
    rw [← h3]
    congr 1
    dsimp at hb hf
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% hb,
      ← reassoc_of% hf, hunit]
  have h5 : (l ≫ fix.app q) ≫ a.map (j.map μ.hom ≫ c) ≫ ηa.app b =
      (t ≫ a.map τ) ≫ a.map (j.map μ.hom ≫ c) ≫ ηa.app b := by
    rw [Category.assoc, h4, ← h2]
    simp only [m, Functor.map_comp, Category.assoc]
  exact (cancel_mono _).mp h5

end HodgeAtoms
