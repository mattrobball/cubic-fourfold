module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_diff
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine

/-! # The character cocycle of a torsor under a split torus -/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
variable {W E : Over S} [ModObj Tgrp.X E] (p : E ⟶ W) [IsFppfGTorsor (G := Tgrp.X) p]
  {X : Scheme.{u}} (b : W.left ≅ X)

include p in
/-- Two points of the total space over the same point of the base have the same structure map. -/
private theorem comp_hom_eq {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ E.left)
    (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) : f₂ ≫ E.hom = f₁ ≫ E.hom := by
  have h' : f₁ ≫ p.left = f₂ ≫ p.left := by
    rw [← cancel_mono b.hom, Category.assoc, Category.assoc, h]
  rw [← Over.w p, reassoc_of% h']

/-- Points of the total space over the same point of the base, as points over `S` over the same
point of the base. -/
private theorem homMk_comp_eq {Y : Scheme.{u}} {w : Y ⟶ S} {f₁ f₂ : Y ⟶ E.left}
    (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) (h₁ : f₁ ≫ E.hom = w)
    (h₂ : f₂ ≫ E.hom = w) :
    (Over.homMk f₂ h₂ : Over.mk w ⟶ E) ≫ p = (Over.homMk f₁ h₁ : Over.mk w ⟶ E) ≫ p := by
  apply Over.OverMorphism.ext
  change f₂ ≫ p.left = f₁ ≫ p.left
  rw [← cancel_mono b.hom, Category.assoc, Category.assoc, h]

/-- The cocycle of the character `χ` on a torsor: the character evaluated at the group element
carrying one point to the other. -/
def torsorCocycle (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {Y : Scheme.{u}}
    (f₁ f₂ : Y ⟶ E.left) (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) : Γ(Y, ⊤)ˣ :=
  charUnit split χ (U := Over.mk (f₁ ≫ E.hom))
    (torsorDiff (G := Tgrp.X) p (Over.homMk f₁ rfl)
      (Over.homMk f₂ (comp_hom_eq p b f₁ f₂ h)) (homMk_comp_eq p b h rfl _))

/-- The cocycle may be computed over any structure map of the test scheme. -/
theorem torsorCocycle_val (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {Y : Scheme.{u}}
    {w : Y ⟶ S} (f₁ f₂ : Y ⟶ E.left) (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom)
    (h₁ : f₁ ≫ E.hom = w) (h₂ : f₂ ≫ E.hom = w)
    (hF : (Over.homMk f₂ h₂ : Over.mk w ⟶ E) ≫ p = (Over.homMk f₁ h₁ : Over.mk w ⟶ E) ≫ p) :
    (torsorCocycle p b split χ f₁ f₂ h).val =
      (charUnit split χ (U := Over.mk w)
        (torsorDiff (G := Tgrp.X) p (Over.homMk f₁ h₁)
          (Over.homMk f₂ h₂) hF)).val := by
  subst h₁
  rfl

/-- The cocycle identity. -/
theorem torsorCocycle_mul (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) {Y : Scheme.{u}}
    (f₁ f₂ f₃ : Y ⟶ E.left) (h₁₂ : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom)
    (h₂₃ : f₂ ≫ p.left ≫ b.hom = f₃ ≫ p.left ≫ b.hom) :
    torsorCocycle p b split χ f₁ f₂ h₁₂ * torsorCocycle p b split χ f₂ f₃ h₂₃ =
      torsorCocycle p b split χ f₁ f₃ (h₁₂.trans h₂₃) := by
  have e₂ := comp_hom_eq p b f₁ f₂ h₁₂
  have e₃ := comp_hom_eq p b f₁ f₃ (h₁₂.trans h₂₃)
  apply Units.ext
  rw [Units.val_mul, torsorCocycle_val p b split χ f₁ f₂ h₁₂ rfl e₂ (homMk_comp_eq p b h₁₂ rfl e₂),
    torsorCocycle_val p b split χ f₂ f₃ h₂₃ e₂ e₃ (homMk_comp_eq p b h₂₃ e₂ e₃),
    torsorCocycle_val p b split χ f₁ f₃ (h₁₂.trans h₂₃) rfl e₃
      (homMk_comp_eq p b (h₁₂.trans h₂₃) rfl e₃), mul_comm,
    ← Units.val_mul, ← charUnit_mul]
  exact congrArg (fun g => (charUnit split χ g).val)
    (torsorDiff_mul (G := Tgrp.X) p _ _ _ _ _)

/-- The cocycle is compatible with change of the test scheme. -/
theorem torsorCocycle_comp (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {Y' Y : Scheme.{u}} (v : Y' ⟶ Y) (f₁ f₂ : Y ⟶ E.left)
    (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) :
    (torsorCocycle p b split χ (v ≫ f₁) (v ≫ f₂)
        (by rw [Category.assoc, Category.assoc, h])).val =
      v.appTop.hom (torsorCocycle p b split χ f₁ f₂ h).val := by
  have e₂ := comp_hom_eq p b f₁ f₂ h
  let v' : Over.mk (v ≫ f₁ ≫ E.hom) ⟶ Over.mk (f₁ ≫ E.hom) := Over.homMk v rfl
  rw [torsorCocycle_val p b split χ (v ≫ f₁) (v ≫ f₂) _ (w := v ≫ f₁ ≫ E.hom)
      (Category.assoc _ _ _) (by rw [Category.assoc, e₂])
      (by
        apply Over.OverMorphism.ext
        change (v ≫ f₂) ≫ p.left = (v ≫ f₁) ≫ p.left
        rw [Category.assoc, Category.assoc]
        exact congrArg (v ≫ ·) (congrArg CommaMorphism.left (homMk_comp_eq p b h rfl e₂))),
    torsorCocycle_val p b split χ f₁ f₂ h rfl e₂ (homMk_comp_eq p b h rfl e₂)]
  have hd := comp_torsorDiff (G := Tgrp.X) p v'
    (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E.hom) ⟶ E) (Over.homMk f₂ e₂)
    (homMk_comp_eq p b h rfl e₂)
  exact (congrArg (fun g => (charUnit split χ g).val) hd.symm).trans
    (charUnit_comp_val split χ v' _)

/-- An equivariant map of torsors preserves the cocycle. -/
theorem torsorCocycle_map (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {W' E' : Over S} [ModObj Tgrp.X E'] (p' : E' ⟶ W') [IsFppfGTorsor (G := Tgrp.X) p']
    {X' : Scheme.{u}} (b' : W'.left ≅ X') (m : E' ⟶ E) [IsModHom Tgrp.X m]
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ E'.left)
    (h : f₁ ≫ p'.left ≫ b'.hom = f₂ ≫ p'.left ≫ b'.hom)
    (h' : (f₁ ≫ m.left) ≫ p.left ≫ b.hom = (f₂ ≫ m.left) ≫ p.left ≫ b.hom) :
    (torsorCocycle p' b' split χ f₁ f₂ h).val =
      (torsorCocycle p b split χ (f₁ ≫ m.left) (f₂ ≫ m.left) h').val := by
  have e₂ := comp_hom_eq p' b' f₁ f₂ h
  have w₁ : (f₁ ≫ m.left) ≫ E.hom = f₁ ≫ E'.hom := by rw [Category.assoc, Over.w m]
  have w₂ : (f₂ ≫ m.left) ≫ E.hom = f₁ ≫ E'.hom := by rw [Category.assoc, Over.w m, e₂]
  rw [torsorCocycle_val p' b' split χ f₁ f₂ h rfl e₂ (homMk_comp_eq p' b' h rfl e₂),
    torsorCocycle_val p b split χ _ _ h' w₁ w₂ (homMk_comp_eq p b h' w₁ w₂)]
  refine congrArg (fun g => (charUnit split χ g).val)
    (eq_torsorDiff (G := Tgrp.X) p _ _ _ _ ?_)
  have hs := torsorDiff_smul (G := Tgrp.X) p'
    (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E'.hom) ⟶ E') (Over.homMk f₂ e₂)
    (homMk_comp_eq p' b' h rfl e₂)
  have hm : γ[Tgrp.X, E'] ≫ m = (Tgrp.X ◁ m) ≫ γ[Tgrp.X, E] := IsModHom.smul_hom
  refine Eq.trans ?_ (congrArg (· ≫ m) hs)
  change lift (torsorDiff (G := Tgrp.X) p'
        (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E'.hom) ⟶ E') (Over.homMk f₂ e₂)
        (homMk_comp_eq p' b' h rfl e₂))
      ((Over.homMk f₁ rfl : Over.mk (f₁ ≫ E'.hom) ⟶ E') ≫ m) ≫ γ[Tgrp.X, E] =
    (lift (torsorDiff (G := Tgrp.X) p'
        (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E'.hom) ⟶ E') (Over.homMk f₂ e₂)
        (homMk_comp_eq p' b' h rfl e₂))
      (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E'.hom) ⟶ E') ≫ γ[Tgrp.X, E']) ≫ m
  rw [Category.assoc, hm, lift_whiskerLeft_assoc]

/-- A line bundle on the base of a torsor attached to the character `χ` exists. -/
theorem nonempty_torsorCocycleLine [IsAffineHom Tgrp.X.hom]
    (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    Nonempty (CocycleLine (p.left ≫ b.hom) (torsorCocycle p b split χ)) := by
  have : IsAffineHom p.left := fppfTorsor_isAffineHom (G := Tgrp.X) p
  have : Flat p.left := IsFppfGTorsor.isFlat (G := Tgrp.X) (π := p)
  have : Surjective p.left := IsFppfGTorsor.isSurjective (G := Tgrp.X) (π := p)
  exact nonempty_cocycleLine (p.left ≫ b.hom) (torsorCocycle p b split χ)
    (torsorCocycle_mul p b split χ) (torsorCocycle_comp p b split χ)

end HodgeAtoms.Stack
