module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_obj
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.induced_pull_incl_map_lam_g
import Mathlib.Tactic.TypeStar
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.incl_map_public.inclMap_comp
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.incl_map_public.inclMap_id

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

/-- Descent data of `F` over `(T, g)` give descent data of the slice extension over `T`. -/
def lamFunctor : F.DescentData φ ⥤ (sliceExtension F).DescentData (fun i => (φ i).left) where
  obj D := lamObj φ D
  map {D₁ D₂} ψ :=
    { hom i := (((inclFibre _ _).map (ψ.hom i)) : (SliceExtension.mk (w i) (D₁.obj i)) ⟶ SliceExtension.mk (w i) (D₂.obj i))
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        change (pull (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁
              (fac_w φ hf₁)).left).map
              (((inclFibre _ _).map (ψ.hom i₁)) : (SliceExtension.mk (w i₁) (D₁.obj i₁)) ⟶ _) ≫
            lamHom φ D₂ q f₁ f₂ hf₁ hf₂ =
          lamHom φ D₁ q f₁ f₂ hf₁ hf₂ ≫
            (pull (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂
              (fac_w φ hf₂)).left).map
              (((inclFibre _ _).map (ψ.hom i₂)) : (SliceExtension.mk (w i₂) (D₁.obj i₂)) ⟶ _)
        unfold lamHom
        refine (inducedPull_inclMap_lamG
          (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁ (fac_w φ hf₁))
          (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂ (fac_w φ hf₂))
          (ψ.hom i₁) _).trans (Eq.trans ?_ (lamG_inducedPull_inclMap
          (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁ (fac_w φ hf₁))
          (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂ (fac_w φ hf₂))
          (ψ.hom i₂) _).symm)
        congr 1
        exact ψ.comm _ _ _ (Over.OverMorphism.ext hf₁) (Over.OverMorphism.ext hf₂) }
  map_id D := Pseudofunctor.DescentData.hom_ext (fun i => inclMap_id)
  map_comp ψ ψ' := Pseudofunctor.DescentData.hom_ext (fun i => inclMap_comp _ _)

end Lam

end Comparison

end HodgeAtoms.Stack
