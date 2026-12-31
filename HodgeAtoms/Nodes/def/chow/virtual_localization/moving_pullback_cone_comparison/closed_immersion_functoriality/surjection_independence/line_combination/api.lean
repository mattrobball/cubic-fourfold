module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination

/-!
# Rules for the point with parameter `t` on the line joining two sections
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule X)

private theorem zero_aux {R : RingCat.{u}} (M : ModuleCat.{u} R) (a b : M) :
    ((1 : R) - 0) • a + (0 : R) • b = a := by simp

private theorem one_sub_aux {R : RingCat.{u}} (M : ModuleCat.{u} R) (t : R) (a b : M) :
    ((1 : R) - (1 - t)) • a + ((1 : R) - t) • b = ((1 : R) - t) • b + t • a := by
  rw [sub_sub_cancel, add_comm]

/-- The point with parameter `t` as a sum of multiples. -/
theorem lineCombination_eq (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : Γ(x.base, ⊤))
    (s₀ s₁ : N.carrier.val.obj (op x)) :
    lineCombination N x t s₀ s₁ =
      ((show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
          X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) from (1 - t : Γ(x.base, ⊤))) • s₀ +
        (show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
          X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) from t) • s₁ :
        N.carrier.val.obj (op x)) := by
  unfold lineCombination
  rfl

/-- The point with parameter `t` restricts to the point with the restricted parameter. -/
theorem map_lineCombination {x' x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x' ⟶ x)
    (t : Γ(x.base, ⊤))
    (s₀ s₁ : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f.op
        (lineCombination N x t s₀ s₁) =
      lineCombination N x' (Scheme.Hom.appTop f.base t)
        ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f.op s₀)
        ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f.op s₁) := by
  unfold lineCombination
  have h1 : Scheme.Hom.appTop f.base (1 - t) = 1 - Scheme.Hom.appTop f.base t := by
    rw [map_sub, map_one]
  have h := fun (r : Γ(x.base, ⊤)) (s : N.carrier.val.obj (op x)) =>
    PresheafOfModules.map_smul N.carrier.val f.op r s
  refine (map_add (N.carrier.val.map f.op).hom _ _).trans ?_
  refine (congrArg₂ (· + ·) (h (1 - t) s₀) (h t s₁)).trans ?_
  dsimp only
  rw [← h1]
  rfl

/-- The point with parameter `0` is the first section. -/
theorem lineCombination_zero (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (s₀ s₁ : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    lineCombination N x 0 s₀ s₁ = s₀ := by
  unfold lineCombination
  exact zero_aux (N.carrier.val.obj (op x)) s₀ s₁

/-- The point with parameter `1 - t` is the point with parameter `t` for the exchanged sections. -/
theorem lineCombination_one_sub (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (t : Γ(x.base, ⊤))
    (s₀ s₁ : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    lineCombination N x (1 - t) s₀ s₁ = lineCombination N x t s₁ s₀ := by
  unfold lineCombination
  exact one_sub_aux (N.carrier.val.obj (op x)) t s₀ s₁

end HodgeAtoms.Stack
