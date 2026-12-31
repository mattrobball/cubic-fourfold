module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_comp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_id
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_hom_eq_lam_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_pull_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_hom
import Mathlib.Tactic.TypeStar
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

section Lam

variable {T : C} {g : T ⟶ S} {ι : Type*} {X : ι → C} {w : ∀ i, X i ⟶ S}
  (φ : ∀ i, Over.mk (w i) ⟶ Over.mk g)

/-- The descent datum of the slice extension given by a descent datum of `F` over `(T, g)`. -/
def lamObj (D : F.DescentData φ) :
    (sliceExtension F).DescentData (fun i => (φ i).left) where
  obj i := (SliceExtension.mk (w i) (D.obj i))
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := lamHom φ D q f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g' q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    have hq₁ : gf₁ ≫ (φ i₁).left = q' := by rw [← hgf₁, Category.assoc, hf₁, hq]
    have hq₂ : gf₂ ≫ (φ i₂).left = q' := by rw [← hgf₂, Category.assoc, hf₂, hq]
    change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
      (lamHom φ D q f₁ f₂ hf₁ hf₂) g' gf₁ gf₂ hgf₁ hgf₂ =
      lamHom φ D q' gf₁ gf₂ hq₁ hq₂
    rw [lamHom_eq_lamG, lamHom_eq_lamG]
    refine (lamG_pullHom (Y := Over.mk (q ≫ g)) (Y'' := Over.mk (q' ≫ g))
      (Over.homMk f₁ (fac_w φ hf₁)) (Over.homMk f₂ (fac_w φ hf₂)) _
      (Over.homMk (U := Over.mk (q' ≫ g)) (V := Over.mk (q ≫ g)) g'
        (by rw [← hq, Category.assoc]; rfl))
      (Over.homMk (U := Over.mk (q' ≫ g)) (V := Over.mk (w i₁)) gf₁ (fac_w φ hq₁))
      (Over.homMk (U := Over.mk (q' ≫ g)) (V := Over.mk (w i₂)) gf₂ (fac_w φ hq₂))
      (Over.OverMorphism.ext hgf₁) (Over.OverMorphism.ext hgf₂)).symm.trans ?_
    congr 1
    exact D.pullHom_hom _ _ _ (Over.OverMorphism.ext hq) _ _
      (Over.OverMorphism.ext hf₁) (Over.OverMorphism.ext hf₂) _ _
      (Over.OverMorphism.ext hgf₁) (Over.OverMorphism.ext hgf₂)
  hom_self Y q i f hf := by
    change lamHom φ D q f f hf hf = 𝟙 _
    unfold lamHom
    rw [D.hom_self _ _ (Over.OverMorphism.ext hf)]
    exact lamG_id _ _
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    change lamHom φ D q f₁ f₂ hf₁ hf₂ ≫ lamHom φ D q f₂ f₃ hf₂ hf₃ = lamHom φ D q f₁ f₃ hf₁ hf₃
    unfold lamHom
    refine (lamG_comp _ _ _ _ _).trans ?_
    rw [D.hom_comp]

end Lam

end Comparison

end HodgeAtoms.Stack
