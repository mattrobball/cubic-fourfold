module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Let a group act on the affine line over `Y` by multiplying the coordinate by an invertible
function `χ⁻¹` of the group. If `j : G ⟶ A` and a function `τ` on `A` satisfy `j^* τ = χ⁻¹`, the
action extends to `A`: multiplication of the coordinate by `τ`. At a point where `τ` vanishes it is
the projection followed by the zero section. -/
@[blueprint "affine_line_contraction"]
theorem exists_affineLine_contraction {S Y : Scheme.{u}} (y : Y ⟶ S) {G A : Over S} [GrpObj G]
    [ModObj G (Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))]
    (hover : (γ[G, Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)]).left ≫
        (AffineSpace PUnit.{u + 1} Y ↘ Y) =
      (snd G (Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))).left ≫
        (AffineSpace PUnit.{u + 1} Y ↘ Y))
    (χ : Γ(G.left, ⊤))
    (hweight : (γ[G, Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)]).left.appTop
          (AffineSpace.coord Y PUnit.unit) *
        (fst G (Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))).left.appTop χ =
      (snd G (Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))).left.appTop
        (AffineSpace.coord Y PUnit.unit))
    (j : G ⟶ A) (z : 𝟙_ (Over S) ⟶ A) (τ : Γ(A.left, ⊤)) (hz : z.left.appTop τ = 0)
    (hj : j.left.appTop τ * χ = 1) :
    ∃ (c : A ⊗ Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y) ⟶
          Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))
      (p : Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y) ⟶ Over.mk y)
      (s : Over.mk y ⟶ Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)),
      p.left = (AffineSpace PUnit.{u + 1} Y ↘ Y) ∧
      s.left = AffineSpace.homOfVector (𝟙 Y) (fun _ => 0) ∧ s ≫ p = 𝟙 _ ∧
      j ▷ Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y) ≫ c =
        γ[G, Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)] ∧
      ((λ_ (Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y))).inv ≫
        z ▷ Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)) ≫ c = p ≫ s := by
  let AA : Over S := Over.mk ((AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y)
  have hcomp : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro A B C f g t
    rw [Scheme.Hom.comp_appTop]
    rfl
  let c0 : (A ⊗ AA).left ⟶ AffineSpace PUnit.{u + 1} Y :=
    AffineSpace.homOfVector ((snd A AA).left ≫ (AffineSpace PUnit.{u + 1} Y ↘ Y))
      (fun _ => (fst A AA).left.appTop τ *
        (snd A AA).left.appTop (AffineSpace.coord Y PUnit.unit))
  have hc0 : c0 ≫ (AffineSpace PUnit.{u + 1} Y ↘ Y) =
      (snd A AA).left ≫ (AffineSpace PUnit.{u + 1} Y ↘ Y) := AffineSpace.homOfVector_over _ _
  have hc1 : c0.appTop (AffineSpace.coord Y PUnit.unit) = (fst A AA).left.appTop τ *
      (snd A AA).left.appTop (AffineSpace.coord Y PUnit.unit) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  let c : A ⊗ AA ⟶ AA := Over.homMk c0 (by
    change c0 ≫ (AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y = _
    rw [reassoc_of% hc0]
    exact Over.w (snd A AA))
  let p : AA ⟶ Over.mk y := Over.homMk (AffineSpace PUnit.{u + 1} Y ↘ Y) rfl
  let s : Over.mk y ⟶ AA := Over.homMk (AffineSpace.homOfVector (𝟙 Y) (fun _ => 0)) (by
    change AffineSpace.homOfVector (𝟙 Y) (fun _ => 0) ≫ (AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ y = y
    rw [AffineSpace.homOfVector_over_assoc, Category.id_comp])
  refine ⟨c, p, s, rfl, rfl, Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _), ?_, ?_⟩
  · have e1 : (j ▷ AA).left ≫ (fst A AA).left = (fst G AA).left ≫ j.left :=
      congrArg CommaMorphism.left (whiskerRight_fst j AA)
    have e2 : (j ▷ AA).left ≫ (snd A AA).left = (snd G AA).left :=
      congrArg CommaMorphism.left (whiskerRight_snd j AA)
    apply Over.OverMorphism.ext
    change (j ▷ AA).left ≫ c0 = (γ[G, AA]).left
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hc0, reassoc_of% e2]
      exact hover.symm
    · rintro ⟨⟩
      rw [hcomp, hc1, map_mul, ← hcomp, ← hcomp, e1, e2, hcomp]
      have h1 : (fst G AA).left.appTop (j.left.appTop τ) * (fst G AA).left.appTop χ = 1 := by
        rw [← map_mul, hj, map_one]
      rw [← hweight]
      linear_combination (γ[G, AA]).left.appTop (AffineSpace.coord Y PUnit.unit) * h1
  · have e1 : ((λ_ AA).inv ≫ z ▷ AA) ≫ fst A AA = toUnit AA ≫ z := by
      rw [Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc]
    have e2 : ((λ_ AA).inv ≫ z ▷ AA) ≫ snd A AA = 𝟙 AA := by
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    have e1' : ((λ_ AA).inv ≫ z ▷ AA).left ≫ (fst A AA).left = (toUnit AA).left ≫ z.left :=
      congrArg CommaMorphism.left e1
    have e2' : ((λ_ AA).inv ≫ z ▷ AA).left ≫ (snd A AA).left = 𝟙 _ :=
      congrArg CommaMorphism.left e2
    apply Over.OverMorphism.ext
    change ((λ_ AA).inv ≫ z ▷ AA).left ≫ c0 =
      (AffineSpace PUnit.{u + 1} Y ↘ Y) ≫ AffineSpace.homOfVector (𝟙 Y) (fun _ => 0)
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hc0, reassoc_of% e2', Category.assoc, AffineSpace.homOfVector_over]
      exact (Category.comp_id _).symm
    · rintro ⟨⟩
      rw [hcomp, hc1, map_mul, ← hcomp, ← hcomp, e1', hcomp, hz, map_zero, zero_mul, hcomp,
        AffineSpace.homOfVector_appTop_coord, map_zero]

end HodgeAtoms
