module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory

universe u v w

/-- Pasting a comparison into a pullback with a change of the test object.
The projection to the new test object has a unique comparison cell. -/
theorem liftWitnessPasting {B : Type u} [Bicategory.{w,v} B]
    {X Y P Q R C T V N : B}
    (j : X ⟶ Y) (r : X ⟶ P) (l : P ⟶ Q) (k : Y ⟶ R)
    (a : P ⟶ C) (s : P ⟶ T) (b : Q ⟶ C) (t : Q ⟶ T)
    (c : R ⟶ C) (u' : R ⟶ V) (q : C ⟶ N) (i : T ⟶ V) (h : V ⟶ N)
    (θ : a ≫ q ≅ s ≫ i ≫ h) (κ : b ≫ q ≅ t ≫ i ≫ h) (μ : c ≫ q ≅ u' ≫ h)
    (f : l ≫ b ≅ a) (g : l ≫ t ≅ s)
    (e : j ≫ k ≫ c ≅ (r ≫ l) ≫ b)
    (d : j ≫ k ≫ u' ≅ ((r ≫ l) ≫ t) ≫ i)
    (π : X ⟶ T) (π' : Y ⟶ V) (ε : r ≫ s ≅ π) (ε' : k ≫ u' ≅ π')
    (σ : π ≫ i ≅ j ≫ π')
    (thin : Subsingleton (((j ≫ k) ≫ u') ⟶ ((r ≫ s) ≫ i)))
    (hl : f.hom ▷ q ≫ θ.hom = (α_ l b q).hom ≫ l ◁ κ.hom ≫
      (α_ l t (i ≫ h)).inv ≫ g.hom ▷ (i ≫ h))
    (he : e.hom ▷ q ≫ (α_ (r ≫ l) b q).hom ≫ (r ≫ l) ◁ κ.hom ≫
        (α_ (r ≫ l) t (i ≫ h)).inv =
      (α_ j (k ≫ c) q).hom ≫ j ◁ (α_ k c q).hom ≫ j ◁ (k ◁ μ.hom) ≫
        j ◁ (α_ k u' h).inv ≫ (α_ j (k ≫ u') h).inv ≫ d.hom ▷ h ≫
        (α_ ((r ≫ l) ≫ t) i h).hom) :
    (α_ (j ≫ k) c q).hom ≫ (j ≫ k) ◁ μ.hom ≫ (α_ (j ≫ k) u' h).inv =
    ((α_ j k c) ≪≫ e ≪≫ (α_ r l b) ≪≫ whiskerLeftIso r f).hom ▷ q ≫
      (α_ r a q).hom ≫ r ◁ θ.hom ≫ (α_ r s (i ≫ h)).inv ≫ ε.hom ▷ (i ≫ h) ≫
      (α_ π i h).inv ≫ σ.hom ▷ h ≫ (j ◁ ε'.inv) ▷ h ≫ (α_ j k u').inv ▷ h := by
  let D := (α_ j k u') ≪≫ whiskerLeftIso j ε' ≪≫ σ.symm ≪≫ whiskerRightIso ε.symm i
  have core :
    (α_ (j ≫ k) c q).hom ≫ (j ≫ k) ◁ μ.hom ≫ (α_ (j ≫ k) u' h).inv ≫
      D.hom ▷ h ≫ (α_ (r ≫ s) i h).hom =
    ((α_ j k c) ≪≫ e ≪≫ (α_ r l b) ≪≫ whiskerLeftIso r f).hom ▷ q ≫
      (α_ r a q).hom ≫ r ◁ θ.hom ≫ (α_ r s (i ≫ h)).inv := by
    have hd := thin.elim D.hom
      ((α_ j k u').hom ≫ d.hom ≫ ((α_ r l t).hom ≫ r ◁ g.hom) ▷ i)
    rw [hd]
    calc
      _ = (α_ j k c).hom ▷ q ≫
          ((α_ j (k ≫ c) q).hom ≫ j ◁ (α_ k c q).hom ≫ j ◁ (k ◁ μ.hom) ≫
            j ◁ (α_ k u' h).inv ≫ (α_ j (k ≫ u') h).inv ≫ d.hom ▷ h ≫
            (α_ ((r ≫ l) ≫ t) i h).hom) ≫
          ((α_ r l t).hom ≫ r ◁ g.hom) ▷ (i ≫ h) := by bicategory
      _ = (α_ j k c).hom ▷ q ≫ e.hom ▷ q ≫ (α_ r l b).hom ▷ q ≫
          (α_ r (l ≫ b) q).hom ≫
          r ◁ ((α_ l b q).hom ≫ l ◁ κ.hom ≫ (α_ l t (i ≫ h)).inv ≫ g.hom ▷ (i ≫ h)) ≫
          (α_ r s (i ≫ h)).inv := by
            rw [← he]
            bicategory
      _ = _ := by
        rw [← hl]
        simp only [Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
  rw [← Category.assoc, ← Category.assoc] at core
  have hmain := (Iso.eq_comp_inv (whiskerRightIso D h ≪≫ α_ (r ≫ s) i h)).mpr core
  rw [Category.assoc] at hmain
  rw [hmain]
  simp only [D, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc,
    associator_inv_naturality_left_assoc]

end HodgeAtoms.Stack
