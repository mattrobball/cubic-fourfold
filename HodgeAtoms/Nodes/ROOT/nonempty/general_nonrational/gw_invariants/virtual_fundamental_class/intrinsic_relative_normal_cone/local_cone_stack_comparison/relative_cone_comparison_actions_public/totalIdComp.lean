module


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal










def totalIdComp {T : Scheme.{0}}
    {F₀ F₁ F₂ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {Z₀ Z₁ Z₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (f₀₁ : F₀ ⟶ F₁) (f₁₂ : F₁ ⟶ F₂)
    (φ₀₁ : Z₀ ⟶ Z₁) (φ₁₂ : Z₁ ⟶ Z₂)
    (c₀ : Z₀.CoGrothendieck ⥤ F₀.CoGrothendieck)
    (c₁ : Z₁.CoGrothendieck ⥤ F₁.CoGrothendieck)
    (c₂ : Z₂.CoGrothendieck ⥤ F₂.CoGrothendieck)
    (e₁ : c₀ ⋙ Pseudofunctor.CoGrothendieck.map f₀₁ ≅
      Pseudofunctor.CoGrothendieck.map φ₀₁ ⋙ c₁)
    (e₂ : c₁ ⋙ Pseudofunctor.CoGrothendieck.map f₁₂ ≅
      Pseudofunctor.CoGrothendieck.map φ₁₂ ⋙ c₂) :
    c₀ ⋙ Pseudofunctor.CoGrothendieck.map (f₀₁ ≫ f₁₂) ≅
      Pseudofunctor.CoGrothendieck.map (φ₀₁ ≫ φ₁₂) ⋙ c₂ :=
  Functor.isoWhiskerLeft c₀ (Pseudofunctor.CoGrothendieck.mapCompIso f₀₁ f₁₂) ≪≫
    Functor.isoWhiskerRight e₁ (Pseudofunctor.CoGrothendieck.map f₁₂) ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map φ₀₁) e₂ ≪≫
    Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso φ₀₁ φ₁₂).symm c₂








end HodgeAtoms.Stack
