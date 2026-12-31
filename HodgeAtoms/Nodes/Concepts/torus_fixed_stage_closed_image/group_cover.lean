module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.product_cover

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

/-- Replacing the second projection by the product preserves the pullback square. -/
theorem groupScheme_shear_pullback {B : Scheme.{u}} {T : Grp (Over B)}
    {M : Over B} (a b : M ⟶ T.X) (h : IsPullback a.left b.left T.X.hom T.X.hom) :
    IsPullback a.left (a * b).left T.X.hom T.X.hom := by
  refine IsPullback.mk' ((Over.w a).trans (Over.w (a * b)).symm) ?_ ?_
  · intro W x y hx hxy
    have hw : y ≫ M.hom = x ≫ M.hom := by
      rw [← Over.w a, ← Category.assoc, ← Category.assoc, hx]
    let X : Over.mk (x ≫ M.hom) ⟶ M := Over.homMk x
    let Y : Over.mk (x ≫ M.hom) ⟶ M := Over.homMk y hw
    have he : X ≫ a = Y ≫ a := Over.OverMorphism.ext hx
    have hm : X ≫ (a * b) = Y ≫ (a * b) := Over.OverMorphism.ext hxy
    rw [MonObj.comp_mul, MonObj.comp_mul, he] at hm
    exact h.hom_ext hx (congrArg Over.Hom.left (mul_left_cancel hm))
  · intro W x z hx
    let X : Over.mk (x ≫ T.X.hom) ⟶ T.X := Over.homMk x
    let Z : Over.mk (x ≫ T.X.hom) ⟶ T.X := Over.homMk z hx.symm
    let Y := X⁻¹ * Z
    let l := h.lift x Y.left (Over.w Y).symm
    have hl : l ≫ a.left = x := h.lift_fst _ _ _
    have hl' : l ≫ b.left = Y.left := h.lift_snd _ _ _
    let L : Over.mk (x ≫ T.X.hom) ⟶ M :=
      Over.homMk l (by rw [← Over.w a, ← Category.assoc, hl]; rfl)
    have h₁ : L ≫ a = X := Over.OverMorphism.ext hl
    have h₂ : L ≫ b = Y := Over.OverMorphism.ext hl'
    have h₃ : L ≫ (a * b) = Z := by
      rw [MonObj.comp_mul, h₁, h₂]
      exact mul_inv_cancel_left X Z
    exact ⟨l, hl, congrArg Over.Hom.left h₃⟩

/-- Over a smooth commutative group scheme with geometrically irreducible fibres,
the product of two points of a fibrewise nonempty étale chart covers the group
smoothly. The two factors are given over the same base. -/
theorem groupScheme_product_cover {B : Scheme.{u}} (T : Grp (Over B))
    [IsCommMonObj T.X] [Smooth T.X.hom] [GeometricallyIrreducible T.X.hom]
    {Q : Over B} (c : Q ⟶ T.X) [Etale c.left] (hc : Surjective Q.hom) :
    ∃ (D : Over B) (x y : D ⟶ Q),
      Smooth ((x ≫ c) * (y ≫ c)).left ∧ Surjective ((x ≫ c) * (y ≫ c)).left := by
  let p := T.X.hom
  let M := Over.mk (pullback.fst p p ≫ p)
  let a : M ⟶ T.X := Over.homMk (pullback.fst p p)
  let b : M ⟶ T.X := Over.homMk (pullback.snd p p) pullback.condition.symm
  have hab : IsPullback a.left b.left p p := IsPullback.of_hasPullback p p
  have ha := groupScheme_shear_pullback (T := T) a b hab
  have hb := groupScheme_shear_pullback (T := T) b a hab.flip
  rw [mul_comm b a] at hb
  have hcp : Surjective (c.left ≫ T.X.hom) := by rw [Over.w]; exact hc
  obtain ⟨D, d, x, y, hs, hj, hx, hy⟩ :=
    exists_smooth_cover_of_two_pullbacks T.X.hom a.left b.left (a * b).left ha hb c.left hcp
  let D' := Over.mk (d ≫ M.hom)
  let L : D' ⟶ M := Over.homMk d
  let X : D' ⟶ Q := Over.homMk x (by
    rw [← Over.w c, ← Category.assoc, hx, Category.assoc, Over.w]; rfl)
  let Y : D' ⟶ Q := Over.homMk y (by
    rw [← Over.w c, ← Category.assoc, hy, Category.assoc, Over.w]; rfl)
  have hX : X ≫ c = L ≫ a := Over.OverMorphism.ext hx
  have hY : Y ≫ c = L ≫ b := Over.OverMorphism.ext hy
  refine ⟨D', X, Y, ?_⟩
  rw [hX, hY, ← MonObj.comp_mul]
  exact ⟨hs, hj⟩

end HodgeAtoms
