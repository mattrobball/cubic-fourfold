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

/-- Whiskering a fibre-product projection isomorphism along a preceding
strong transformation and reassociating: if `c ≫ f₁` is isomorphic to
`k ≫ f₂ ≫ a` and `(w ≫ k) ≫ f₂` is isomorphic to `m`, then
`(w ≫ c) ≫ f₁` is isomorphic to `m ≫ a`. Step of
`cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_whisker"]
theorem cartesianChartLift_whiskerComp
    {S₀ S₁ S₂ S₃ S₅ S₆ : SchPseudofunctor.{u}}
    (w : S₀ ⟶ S₁) (c : S₁ ⟶ S₂) (k : S₁ ⟶ S₃)
    (f₁ : S₂ ⟶ S₆) (f₂ : S₃ ⟶ S₅) (a : S₅ ⟶ S₆) (m : S₀ ⟶ S₅)
    (e : c ≫ f₁ ≅ k ≫ f₂ ≫ a) (h : (w ≫ k) ≫ f₂ ≅ m) :
    Nonempty ((w ≫ c) ≫ f₁ ≅ m ≫ a) :=
  ⟨(α_ w c f₁) ≪≫ Bicategory.whiskerLeftIso w e ≪≫
    (α_ w k (f₂ ≫ a)).symm ≪≫ (α_ (w ≫ k) f₂ a).symm ≪≫
    Bicategory.whiskerRightIso h a⟩

end HodgeAtoms.Stack
