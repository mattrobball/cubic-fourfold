module

import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Extensionality for strong transformations between `Cat`-valued pseudofunctors on
`LocallyDiscrete Schemeᵒᵖ`. -/
theorem cat_strongTrans_ext {K₁ K₂ : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {α β : K₁.StrongTrans K₂}
    (happ : ∀ V, α.app V = β.app V)
    (hnat : ∀ {a b} (u : a ⟶ b) (x : K₁.obj a),
      HEq ((α.naturality u).hom.toNatTrans.app x) ((β.naturality u).hom.toNatTrans.app x)) :
    α = β := by
  cases α with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
  cases β with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
  have happ' : app₁ = app₂ := funext happ
  subst happ'
  congr 1
  funext a b u
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  exact eq_of_heq (hnat u x)

section Pair






end Pair

end HodgeAtoms
