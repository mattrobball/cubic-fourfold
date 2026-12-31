module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Translate etale coordinates over an affine base so that the chosen
lift of a closed centre lies over the zero section. -/
theorem regularSpecialization_zeroCoordinates {T X Y : Scheme.{0}} [IsAffine Y]
    (i : T ⟶ Y) [IsClosedImmersion i] (j : T ⟶ X)
    (p : X ⟶ Y) (h : j ≫ p = i) {n : Type}
    (f : X ⟶ 𝔸(n; Y)) [Etale f] (hf : f ≫ 𝔸(n; Y) ↘ Y = p) :
    ∃ g : X ⟶ 𝔸(n; Y), Etale g ∧ g ≫ 𝔸(n; Y) ↘ Y = p ∧
      j ≫ g = AffineSpace.homOfVector i (fun _ : n => 0) := by
  let π := 𝔸(n; Y) ↘ Y
  let x := AffineSpace.coord (n := n) Y
  choose a ha using fun k => i.app_surjective ⊤ (isAffineOpen_top Y)
    ((j ≫ f).appTop (x k))
  let r := AffineSpace.homOfVector π (fun k => x k - π.appTop (a k))
  let s := AffineSpace.homOfVector π (fun k => x k + π.appTop (a k))
  have hr : r ≫ π = π := AffineSpace.homOfVector_over _ _
  have hs : s ≫ π = π := AffineSpace.homOfVector_over _ _
  have er (k) : r.appTop (x k) = x k - π.appTop (a k) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have es (k) : s.appTop (x k) = x k + π.appTop (a k) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hp {Z : Scheme.{0}} (b : Z ⟶ 𝔸(n; Y)) (k : n) :
      b.appTop (π.appTop (a k)) = (b ≫ π).appTop (a k) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have : IsIso r := by
    refine ⟨s, AffineSpace.hom_ext ?_ ?_, AffineSpace.hom_ext ?_ ?_⟩
    · change (r ≫ s) ≫ π = 𝟙 _ ≫ π
      rw [Category.assoc, hs, hr, Category.id_comp]
    · intro k
      change (r ≫ s).appTop (x k) = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, es, map_add, er, hp, hr, sub_add_cancel]
      simp [x]
    · change (s ≫ r) ≫ π = 𝟙 _ ≫ π
      rw [Category.assoc, hr, hs, Category.id_comp]
    · intro k
      change (s ≫ r).appTop (x k) = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, er, map_sub, es, hp, hs, add_sub_cancel_right]
      simp [x]
  have hg : (f ≫ r) ≫ π = p := by rw [Category.assoc, hr, hf]
  refine ⟨f ≫ r, inferInstance, hg, AffineSpace.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hg, h, AffineSpace.homOfVector_over]
  intro k
  have hk : i.appTop (a k) = (j ≫ f).appTop (x k) := ha k
  have he : (j ≫ f) ≫ π = i := by rw [Category.assoc, hf, h]
  rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.homOfVector_appTop_coord]
  rw [AffineSpace.homOfVector_appTop_coord, map_sub, hp, he, hk, sub_self]

end HodgeAtoms.Stack
