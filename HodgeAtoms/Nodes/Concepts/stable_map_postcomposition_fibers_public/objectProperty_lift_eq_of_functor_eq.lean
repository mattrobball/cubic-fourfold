module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
























theorem objectProperty_lift_eq_of_functor_eq {C D : Type*} [Category C] [Category D]
    {P : ObjectProperty C} {Q : ObjectProperty D} {F₁ F₂ : C ⥤ D} (hF : F₁ = F₂)
    (h₁ : ∀ X : P.FullSubcategory, Q (F₁.obj X.obj))
    (h₂ : ∀ X : P.FullSubcategory, Q (F₂.obj X.obj)) :
    Q.lift (P.ι ⋙ F₁) h₁ = Q.lift (P.ι ⋙ F₂) h₂ := by
  subst hF; rfl






end ActionConstructions

end HodgeAtoms
