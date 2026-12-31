module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Pasting a 1-morphism `a` in front of a compatible square of cells gives a compatible square,
when the composites with `a` are replaced by isomorphic 1-morphisms. -/
theorem presentationCells_precomp
    {U₀ U₁ U₂ V₀ V₁ X₀ S₀ X₁ S₁ : B}
    {f : X₀ ⟶ S₀} {f' : X₁ ⟶ S₁} {g : X₁ ⟶ X₀} {h : S₁ ⟶ S₀}
    {a : U₂ ⟶ U₁} {k : U₁ ⟶ U₀} {l : V₁ ⟶ V₀} {p : U₀ ⟶ V₀} {q : U₁ ⟶ V₁}
    {ak : U₂ ⟶ U₀} {aq : U₂ ⟶ V₁}
    {src₀ : U₀ ⟶ X₀} {src₁ : U₁ ⟶ X₁} {tgt₀ : V₀ ⟶ S₀} {tgt₁ : V₁ ⟶ S₁}
    (e : g ≫ f ≅ f' ≫ h) (sk : ak ≅ a ≫ k) (sq : aq ≅ a ≫ q)
    (sourceComm : k ≫ src₀ ≅ src₁ ≫ g) (baseComm : l ≫ tgt₀ ≅ tgt₁ ≫ h)
    (chartComm₀ : p ≫ tgt₀ ≅ src₀ ≫ f) (chartComm₁ : q ≫ tgt₁ ≅ src₁ ≫ f')
    (d : q ≫ l ≅ k ≫ p) (d' : aq ≫ l ≅ ak ≫ p)
    (hd : d' = whiskerRightIso sq l ≪≫ α_ a q l ≪≫ whiskerLeftIso a d ≪≫ (α_ a k p).symm ≪≫
      whiskerRightIso sk.symm p)
    (H : ((((whiskerRightIso sourceComm f).trans
            (((α_ src₁ g f).trans (whiskerLeftIso src₁ e)).trans (α_ src₁ f' h).symm)).trans
          (whiskerRightIso chartComm₁.symm h)).trans
          (((α_ q tgt₁ h).trans (whiskerLeftIso q baseComm).symm).trans (α_ q l tgt₀).symm)).trans
          (whiskerRightIso d tgt₀) =
        ((α_ k src₀ f).trans (whiskerLeftIso k chartComm₀).symm).trans (α_ k p tgt₀).symm) :
    ((((whiskerRightIso ((((whiskerRightIso sk src₀).trans (α_ a k src₀)).trans
            (whiskerLeftIso a sourceComm)).trans (α_ a src₁ g).symm) f).trans
            (((α_ (a ≫ src₁) g f).trans (whiskerLeftIso (a ≫ src₁) e)).trans
              (α_ (a ≫ src₁) f' h).symm)).trans
          (whiskerRightIso ((((whiskerRightIso sq tgt₁).trans (α_ a q tgt₁)).trans
            (whiskerLeftIso a chartComm₁)).trans (α_ a src₁ f').symm).symm h)).trans
          (((α_ aq tgt₁ h).trans (whiskerLeftIso aq baseComm).symm).trans (α_ aq l tgt₀).symm)).trans
          (whiskerRightIso d' tgt₀) =
        ((α_ ak src₀ f).trans (whiskerLeftIso ak chartComm₀).symm).trans (α_ ak p tgt₀).symm := by
  subst hd
  have H' : sourceComm.hom ▷ f ≫ (α_ src₁ g f).hom ≫ src₁ ◁ e.hom ≫ (α_ src₁ f' h).inv ≫
      chartComm₁.inv ▷ h ≫ (α_ q tgt₁ h).hom ≫ q ◁ baseComm.inv ≫ (α_ q l tgt₀).inv ≫
        d.hom ▷ tgt₀ =
      (α_ k src₀ f).hom ≫ k ◁ chartComm₀.inv ≫ (α_ k p tgt₀).inv := by
    simpa using congrArg Iso.hom H
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ sk.hom ▷ src₀ ▷ f ⊗≫ a ◁ (sourceComm.hom ▷ f ≫ (α_ src₁ g f).hom ≫
          src₁ ◁ e.hom ≫ (α_ src₁ f' h).inv ≫ chartComm₁.inv ▷ h) ⊗≫
          (sq.inv ▷ (tgt₁ ≫ h) ≫ aq ◁ baseComm.inv) ⊗≫ sq.hom ▷ l ▷ tgt₀ ⊗≫
          a ◁ d.hom ▷ tgt₀ ⊗≫ sk.inv ▷ p ▷ tgt₀ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ sk.hom ▷ src₀ ▷ f ⊗≫ a ◁ (sourceComm.hom ▷ f ≫ (α_ src₁ g f).hom ≫
          src₁ ◁ e.hom ≫ (α_ src₁ f' h).inv ≫ chartComm₁.inv ▷ h) ⊗≫
          (a ≫ q) ◁ baseComm.inv ⊗≫ (sq.inv ≫ sq.hom) ▷ (l ≫ tgt₀) ⊗≫
          a ◁ d.hom ▷ tgt₀ ⊗≫ sk.inv ▷ p ▷ tgt₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ sk.hom ▷ src₀ ▷ f ⊗≫ a ◁ (sourceComm.hom ▷ f ≫ (α_ src₁ g f).hom ≫
          src₁ ◁ e.hom ≫ (α_ src₁ f' h).inv ≫ chartComm₁.inv ▷ h ≫ (α_ q tgt₁ h).hom ≫
          q ◁ baseComm.inv ≫ (α_ q l tgt₀).inv ≫ d.hom ▷ tgt₀) ⊗≫
          sk.inv ▷ p ▷ tgt₀ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (sk.hom ▷ (src₀ ≫ f) ≫ (a ≫ k) ◁ chartComm₀.inv) ⊗≫
          sk.inv ▷ p ▷ tgt₀ ⊗≫ 𝟙 _ := by
      rw [H']; bicategory
    _ = 𝟙 _ ⊗≫ ak ◁ chartComm₀.inv ⊗≫ (sk.hom ≫ sk.inv) ▷ (p ≫ tgt₀) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- Pasting a 1-morphism `a` in front of the comparison of a chart with a 2-fibre product gives
the comparison for the composite chart. -/
theorem presentationCover_precomp
    {U₁ U₂ V₁ X₁ S₁ W : B}
    {f' : X₁ ⟶ S₁} {a : U₂ ⟶ U₁} {q : U₁ ⟶ V₁} {aq : U₂ ⟶ V₁}
    {src₁ : U₁ ⟶ X₁} {tgt₁ : V₁ ⟶ S₁} {r : U₁ ⟶ W} {fst : W ⟶ X₁} {snd : W ⟶ V₁}
    (θ : fst ≫ f' ≅ snd ≫ tgt₁) (sq : aq ≅ a ≫ q) (chartComm₁ : q ≫ tgt₁ ≅ src₁ ≫ f')
    (ex : r ≫ fst ≅ src₁) (es : r ≫ snd ≅ q)
    (H : whiskerRightIso ex f' ≪≫ chartComm₁.symm =
      α_ r fst f' ≪≫ whiskerLeftIso r θ ≪≫ (α_ r snd tgt₁).symm ≪≫ whiskerRightIso es tgt₁) :
    whiskerRightIso (α_ a r fst ≪≫ whiskerLeftIso a ex) f' ≪≫
        ((((whiskerRightIso sq tgt₁).trans (α_ a q tgt₁)).trans
          (whiskerLeftIso a chartComm₁)).trans (α_ a src₁ f').symm).symm =
      α_ (a ≫ r) fst f' ≪≫ whiskerLeftIso (a ≫ r) θ ≪≫ (α_ (a ≫ r) snd tgt₁).symm ≪≫
        whiskerRightIso (α_ a r snd ≪≫ whiskerLeftIso a es ≪≫ sq.symm) tgt₁ := by
  have H' : ex.hom ▷ f' ≫ chartComm₁.inv =
      (α_ r fst f').hom ≫ r ◁ θ.hom ≫ (α_ r snd tgt₁).inv ≫ es.hom ▷ tgt₁ := by
    simpa using congrArg Iso.hom H
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (ex.hom ▷ f' ≫ chartComm₁.inv) ⊗≫ sq.inv ▷ tgt₁ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [H']; bicategory

end HodgeAtoms.Stack
