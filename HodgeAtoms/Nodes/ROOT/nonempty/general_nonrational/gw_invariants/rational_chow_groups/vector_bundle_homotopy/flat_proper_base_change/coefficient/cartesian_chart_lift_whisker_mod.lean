module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.Basic

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Whiskering a compatibility modification for a fibre-product projection
along a preceding strong transformation and reassociating: if
`c ≫ f₁` admits a modification to `k ≫ f₂` and `w ≫ k` admits a
modification to `m ≫ a`, then `(w ≫ c) ≫ f₁` admits a modification to
`m ≫ (a ≫ f₂)`. Step of `cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_whisker_mod"]
theorem cartesianChartLift_whiskerModComp
    {S₀ S₁ S₂ S₃ S₄ S₅ : SchPseudofunctor.{u}}
    (w : S₀ ⟶ S₁) (c : S₁ ⟶ S₂) (k : S₁ ⟶ S₃)
    (f₁ : S₂ ⟶ S₄) (f₂ : S₃ ⟶ S₄) (a : S₅ ⟶ S₃) (m : S₀ ⟶ S₅)
    (e : c ≫ f₁ ⟶ k ≫ f₂) (h : w ≫ k ⟶ m ≫ a) :
    Nonempty ((w ≫ c) ≫ f₁ ⟶ m ≫ (a ≫ f₂)) :=
  ⟨(α_ w c f₁).hom ≫ Bicategory.whiskerLeft w e ≫ (α_ w k f₂).inv ≫
    Bicategory.whiskerRight h f₂ ≫ (α_ m a f₂).hom⟩

end HodgeAtoms.Stack
