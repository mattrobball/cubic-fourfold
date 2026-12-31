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

/-- Reassociate `((f ≫ a) ≫ b) ≫ c` to `f ≫ (a ≫ (b ≫ c))` as a modification.
Step of `cartesian_chart_lift_residue_lift`. -/
@[blueprint "cartesian_chart_lift_residue_lift_reassoc"]
theorem cartesianChartLift_residue_lift_reassoc
    {S₀ S₁ S₂ S₃ S₄ : SchPseudofunctor.{u}}
    (f : S₀ ⟶ S₁) (a : S₁ ⟶ S₂) (b : S₂ ⟶ S₃) (c : S₃ ⟶ S₄) :
    Nonempty ((((f ≫ a) ≫ b) ≫ c) ⟶ (f ≫ (a ≫ (b ≫ c)))) :=
  ⟨((α_ (f ≫ a) b c) ≪≫ (α_ f a (b ≫ c))).hom⟩

end HodgeAtoms.Stack
