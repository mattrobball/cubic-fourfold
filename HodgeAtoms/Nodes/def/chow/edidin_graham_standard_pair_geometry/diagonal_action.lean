module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.MonObj

namespace HodgeAtoms.Stack

universe u

/-- A tuple of characters of a group object over `S`, natural in the test scheme, acts on
affine space over `S` by scaling the coordinates. -/
theorem exists_diagonalAction {S : Scheme.{u}} {G : Over S} [GrpObj G] {n : Type u}
    (χ : ∀ X : Over S, (X ⟶ G) →* (n → Γ(X.left, ⊤)))
    (hχ : ∀ (X Y : Over S) (p : X ⟶ Y) (g : Y ⟶ G) (k : n),
      χ X (p ≫ g) k = p.left.appTop (χ Y g k)) :
    ∃ act : ModObj (M := G) (Over.mk ((AffineSpace n S) ↘ S)),
      letI := act
      ∀ (X : Over S) (g : X ⟶ G) (v : X ⟶ Over.mk ((AffineSpace n S) ↘ S)) (k : n),
        (lift g v ≫ γ[G, Over.mk ((AffineSpace n S) ↘ S)]).left.appTop (AffineSpace.coord S k) =
          χ X g k * v.left.appTop (AffineSpace.coord S k) := by
  let V : Over S := Over.mk ((AffineSpace n S) ↘ S)
  let c : n → Γ((G ⊗ V).left, ⊤) := fun k =>
    χ (G ⊗ V) (fst G V) k * (snd G V).left.appTop (AffineSpace.coord S k)
  let sc : G ⊗ V ⟶ V := Over.homMk (AffineSpace.homOfVector (G ⊗ V).hom c)
    (AffineSpace.homOfVector_over _ _)
  have hcoord : ∀ (X : Over S) (f : X ⟶ G ⊗ V) (k : n),
      (f ≫ sc).left.appTop (AffineSpace.coord S k) =
        χ X (f ≫ fst G V) k * (f ≫ snd G V).left.appTop (AffineSpace.coord S k) := by
    intro X f k
    have h1 : sc.left.appTop (AffineSpace.coord S k) = c k :=
      AffineSpace.homOfVector_appTop_coord _ _ k
    rw [hχ X (G ⊗ V) f (fst G V) k]
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [h1]
    exact map_mul _ _ _
  have hext : ∀ (X : Over S) (a b : X ⟶ V), (∀ k, a.left.appTop (AffineSpace.coord S k) =
      b.left.appTop (AffineSpace.coord S k)) → a = b := by
    intro X a b h
    refine Over.OverMorphism.ext (AffineSpace.hom_ext ?_ h)
    exact (Over.w a).trans (Over.w b).symm
  refine ⟨{ smul := sc, one_smul := ?_, mul_smul := ?_ }, fun X g v k => ?_⟩
  · change η[G] ▷ V ≫ sc = (λ_ V).hom
    refine hext _ _ _ fun k => ?_
    rw [hcoord]
    have h1 : (η[G] ▷ V) ≫ fst G V = 1 := by
      rw [whiskerRight_fst, Hom.one_def]
      congr 1
    have h2 : (η[G] ▷ V) ≫ snd G V = (λ_ V).hom := by
      rw [whiskerRight_snd, leftUnitor_hom]
    rw [h1, h2, map_one, Pi.one_apply, one_mul]
  · change μ[G] ▷ V ≫ sc = (α_ G G V).hom ≫ G ◁ sc ≫ sc
    refine hext _ _ _ fun k => ?_
    rw [← Category.assoc (α_ G G V).hom, hcoord, hcoord]
    have h1 : (μ[G] ▷ V) ≫ fst G V =
        (fst (G ⊗ G) V ≫ fst G G) * (fst (G ⊗ G) V ≫ snd G G) := by
      rw [whiskerRight_fst, Hom.mul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    have h2 : ((α_ G G V).hom ≫ G ◁ sc) ≫ fst G V = fst (G ⊗ G) V ≫ fst G G := by
      rw [Category.assoc, whiskerLeft_fst, associator_hom_fst]
    have h3 : ((α_ G G V).hom ≫ G ◁ sc) ≫ snd G V =
        lift (fst (G ⊗ G) V ≫ snd G G) (snd (G ⊗ G) V) ≫ sc := by
      rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, associator_hom_snd_fst, lift_fst]
      · rw [Category.assoc, associator_hom_snd_snd, lift_snd]
    rw [h1, h2, h3, hcoord, lift_fst, lift_snd, whiskerRight_snd, map_mul, Pi.mul_apply,
      mul_assoc]
  · change (lift g v ≫ sc).left.appTop (AffineSpace.coord S k) = _
    rw [hcoord, lift_fst, lift_snd]

end HodgeAtoms.Stack
